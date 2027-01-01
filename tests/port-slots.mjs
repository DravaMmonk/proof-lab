import {matchingPorts} from '../dist/board/port-state.js'
import assert from 'node:assert/strict'
import {parts} from '../dist/core/components.js'
import {assess} from '../dist/core/proof.js'
import {compact,notation} from '../dist/board/notation.js'
import {inputLabel,portSymbols,socketLabels,joinChoices,portDetail} from '../dist/board/port-display.js'
import {portTypes} from '../dist/board/port-pattern.js'
import {lessons,puzzle} from './helpers/course.mjs'

function faces(task,board,id='p0'){
  const report=assess(board,task),view=notation(task,report)
  const labels=socketLabels(report,view.full,view.visible)
  const args=report.ir.nodes.find(node=>node.id===id).args
  return [labels[id],...args.map((_,i)=>{
    const key=id+'.'+i
    return task.showTerms?inputLabel(report,key,labels[key],view.full):labels[key]
  })].map(compact)
}

// The function slot shares its domain with both equality operands. A term,
// a function on the wrong domain and a proof are not interchangeable.
function checkInputs(kind,first,second){
  const given=[{term:'f',type:first},{term:'h',type:second}]
  const task={context:'(A B : Type) (a b : A) (c : B)',given,goals:['P']}
  const board={nodes:[{id:'p0',kind}],links:{'p0.0':'s0','p0.1':'s1'}}
  return assess(board,task).values.p0
}
assert.equal(checkInputs('congr','A → B','a = b').msg,undefined)
for(const type of ['A','B → A','a = b'])assert.match(checkInputs('congr',type,'a = b').msg,/类型不匹配/)
assert.match(checkInputs('pair','A','B').msg,/类型不匹配/)
assert.match(checkInputs('trans','a = b','b = c').msg,/类型不匹配/)

// Supply every subset of each component's sockets, including output-only
// and each individual input. A settled type slot must vanish from every face.
// A result type like Nat does not supply the two operands of a calculation.
const instantiations={
  iffChain:['(P → R) ∧ (R → P)','(P → Q) ∧ (Q → P)','(Q → R) ∧ (R → Q)'],
  predSucc:['Nat.pred (Nat.succ h) = h','Nat'],
  succInjective:['h = k','Nat','Nat','Nat.succ h = Nat.succ k'],
  zeroRight:['h + 0 = h','Nat'],
  succRight:['h + Nat.succ k = Nat.succ (h + k)','Nat','Nat'],
  cancelNat:['h = k','Nat','Nat','Nat','z + h = z + k'],
  timesCommI:['h * k = k * h','Int','Int'],
  timesCommQ:['h * k = k * h','Rat','Rat'],
  timesAssocQ:['h * k * z = h * (k * z)','Rat','Rat','Rat'],
  productQ:['Q.frac h k * Q.frac z w = Q.frac (h * z) (k * w)','Int','Int','Int','Int'],
  unitRightQ:['h * 1 = h','Rat'],
  invFormQ:['Rat.inv h = Q.frac (Q.den h) (Rat.num h)','Rat'],
  cancelFrac:['Q.frac k h * Q.frac h k = 1','Int','Int','h ≠ 0','k ≠ 0'],
  halfLess:['h / 2 < h','Nat','0 < h'],
  halfRem:['2 * (h / 2) + h % 2 = h','Nat'],
  squareRem:['Q.mod2 (h * h) = h % 2','Nat'],
  squareBound:['0 < k ∧ k < h','Nat','Nat','0 < h','h * h = 2 * (k * k)'],
  zeroLeft:['0 + h = h','Nat'],
  succLeft:['Nat.succ h + k = Nat.succ (h + k)','Nat','Nat'],
  assocN:['h + k + z = h + (k + z)','Nat','Nat','Nat'],
  unitSides:['h * 1 = h ∧ 1 * h = h','Rat'],
  undoQ:['h ≠ 0 → Rat.inv h * h = 1','Rat'],
  uniqueQ:['k * h = 1 → h * z = 1 → k = z','Rat','Rat','Rat'],
  squareEven:['h * h = 2 * (k * k) → h % 2 = 0','Nat','Nat'],
  splitEven:['h % 2 = 0 → h = 2 * (h / 2)','Nat'],
  scaleDown:['h = 2 * z → h * h = 2 * (k * k) → k * k = 2 * (z * z)','Nat','Nat','Nat'],
  forkImp:['P → Q ∧ R','P → Q','P → R'],mapAnd:['P ∧ Q → R ∧ S','P → R','Q → S'],
  peelN:['h + k = h + z','Nat','Nat','Nat','Nat.succ h + k = Nat.succ h + z'],
  throughN:['h + (k + Nat.succ z) = Nat.succ (h + (k + z))','Nat','Nat','Nat'],
  suffixN:['h = k','Nat','Nat','Nat','h + z = k + z'],
  undoPair:['h * k * z = h','Rat','Rat','Rat','k * z = 1'],
  halfRoot:['k * k = 2 * (h / 2 * (h / 2))','Nat','Nat','h * h = 2 * (k * k)'],
  identity:['A → A'],constant:['A → B','B'],compose:['A → C','A → B','B → C'],
  flipTwice:['Bool.not (Bool.not h) = h','Bool'],addComm:['h + k = k + h','Nat','Nat'],
  iterate:['Nat → A','A','A → A'],
  addEq:['a + c = b + d','a = b','c = d'],mulEq:['a * c = b * d','a = b','c = d'],
  leChain:['a ≤ c','a ≤ b','b ≤ c'],leAnti:['a = b','a ≤ b','b ≤ a'],
  strong:['∀ n : Nat, P n','∀ n : Nat, (∀ m : Nat, m < n → P m) → P n'],
  either:['P ∨ Q → R','P → R','Q → R'],contra:['P → False','P → Q','Q → False'],
  unpack:['R','∃ x : Nat, P x','∀ x : Nat, P x → R'],
  choose:['Bool → A','A','A'],recur:['Nat → A','A','Nat → A → A'],
  induction:['∀ n : Nat, P n','P 0','∀ n : Nat, P n → P (Nat.succ n)'],
  em:['P ∨ (P → False)'],dne:['P','(P → False) → False'],
  split:['R','P ∧ Q','P → Q → R'],andSwap:['Q ∧ P','P ∧ Q'],
  subst:['P b','a = b','P a'],congr:['f a = f b','Nat → Nat','a = b'],app:['B','A → B','A'],bind:['A → B','B'],
  pair:['P ∧ Q','P','Q'],left:['P','P ∧ Q'],right:['Q','P ∧ Q'],
  inl:['P ∨ Q','P'],inr:['P ∨ Q','Q'],refl:['a = a','Nat'],
  symm:['b = a','a = b'],trans:['a = c','a = b','b = c'],
  witness:['∃ x : Nat, P x','Nat','P a']
}
const slots=text=>text.match(/[□○◇◎]\d+/gu)||[]
let count=0
for(const kind of Object.keys(parts)){
  const patterns=portTypes(kind),all=patterns.flatMap(slots)
  if(new Set(all).size===all.length)continue
  const [goal,...inputs]=instantiations[kind]
  assert.equal(inputs.length+1,patterns.length)
  const given=inputs.map((type,i)=>({type,term:i?'hkzw'[i]:kind==='congr'?'f':['witness','refl'].includes(kind)?'a':'h'}))
  const task={context:'(A B : Type) (a b c d : Nat)',given,goals:[goal]}
  for(let mask=1;mask<2**patterns.length;mask++){
    const links={},resolved=new Set()
    patterns.forEach((pattern,i)=>{
      if(!(mask&(1<<i)))return
      if(i)links['p0.'+(i-1)]='s'+(i-1)
      else links['t0.0']='p0'
      for(const slot of slots(pattern))resolved.add(slot)
    })
    const labels=faces(task,{nodes:[{id:'p0',kind}],links})
    for(const label of labels)for(const slot of slots(label))
      assert(!resolved.has(slot),kind+' '+JSON.stringify(links)+' '+labels.join(' | '))
    count++
  }
}

// The evidence comes from another component under the witness handler.
const carry=lessons.find(l=>l.id==='04-carry')
const board=structuredClone(carry.tasks[0].config.referenceAnswer)
delete board.links['p2.0']
delete board.links['p3.0']
assert.deepEqual(faces(carry.cases[0],board,'p3'),['∃○2 → Q ○2','a : A','Q a'])
board.links['p2.0']='p3'
assert.deepEqual(faces(carry.cases[0],board,'p3'),['∃x → Q x','a : A','Q a'])
delete board.links['p2.0']
delete board.links['p3.1']
assert.deepEqual(faces(carry.cases[0],board,'p3'),portSymbols('witness'))

const long='(A → B) → (C → D) → (E → F) → G'
const task={context:'',given:[{term:'h',type:long}],goals:['H']}
assert.deepEqual(faces(task,{nodes:[{id:'p0',kind:'app'}],links:{'p0.1':'s0'}}),
  ['□2','('+long+') → □2',long])

const handler={nodes:[{id:'p0',kind:'unpack'}],links:{'p0.1':'s0'}}
const fromRule=type=>faces({context:'(A : Type)',given:[{term:'h',type}],goals:['R']},handler)
assert.deepEqual(fromRule('∀ x : A, P x → (∃ x : A, Q x)'),
  ['∃x → Q x','∃x → P x','∀x → P x → (∃y → Q y)'])
assert.equal(fromRule('∀ x : A, P x → Q x')[0],'◇2')

const complex={context:'',given:[{term:'h',type:'P a → (∃ x : A, Q x)'}],goals:['R']}
assert.deepEqual(faces(complex,{nodes:[{id:'p0',kind:'either'}],links:{'p0.0':'s0'}}),
  ['P a ∨ ◇2 → (∃x → Q x)','P a → (∃x → Q x)','◇2 → (∃x → Q x)'])
console.log(count+' component wiring combinations checked')

const chainTask={showTerms:true,context:'(P : Nat → Prop) (a : Nat) (R : Prop)',given:[
  {term:'h',type:'P a'},{term:'g',type:'∀ x : Nat, P x → R'},
  {term:'b',type:'P 0'},{term:'a',type:'Nat'}
],goals:['R']}
function chain(kinds,links,task=chainTask){
  const nodes=kinds.map((kind,i)=>({kind,id:'p'+i}))
  const render=order=>nodes.map(({id})=>faces(task,{nodes:order,links},id))
  const labels=render(nodes)
  assert.deepEqual(render([...nodes].reverse()),labels)
  return labels
}
const bridge={'p1.0':'p0','t0.0':'p1'}
const forward=chain(['witness','unpack','bind','bind'],{...bridge,'p0.1':'s0','p1.1':'p2','p2.0':'p3'})
assert.equal(forward[0][0],forward[1][1])
assert.equal(forward[1][2],forward[2][0])
assert.equal(forward[2][1],forward[3][0])
assert.equal(forward[3][1],'R')
const backward=chain(['witness','unpack'],{...bridge,'p1.1':'s1'})
assert.equal(backward[0][2],'P ○1')
assert.equal(backward[0][0],backward[1][1])
assert.deepEqual(chain(['witness','unpack'],bridge)[0],portSymbols('witness'))
assert.equal(chain(['induction','app'],{'p0.0':'s2','p1.0':'p0','p1.1':'s3'})[1][0],'P a')
assert.equal(chain(['witness','succ'],{'p0.0':'p1','p1.0':'s3','t0.0':'p0'},
  {...chainTask,goals:['∃ x : Nat, P x']})[0][2],'P (Nat.succ a)')

const rewriteTask={showTerms:true,context:'(a b : Nat) (P : Nat → Prop)',given:[
  {term:'e',type:'a = b'},{term:'h',type:'P a'}
],goals:['P b']}
const subst=links=>chain(['subst'],links,rewriteTask)[0]
assert.deepEqual(subst({}),['◎3 ○2','○1 = ○2','◎3 ○1'])
assert.deepEqual(subst({'p0.0':'s0'}),['◎3 b','a = b','◎3 a'])
assert.deepEqual(subst({'p0.1':'s1'}),['P ○2','a = ○2','P a'])
assert.deepEqual(subst({'t0.0':'p0'}),['P b','○1 = b','P ○1'])
assert.deepEqual(subst({'p0.1':'s1','t0.0':'p0'}),['P b','a = b','P a'])
const reversed=chain(['subst','symm'],{'p0.0':'p1','p0.1':'s1','t0.0':'p0'},rewriteTask)
assert.deepEqual(reversed[1],['a = b','b = a'])
const transported=chain(['subst','witness'],{'p0.0':'s0','p0.1':'s1','p1.1':'p0'},rewriteTask)
assert.deepEqual(transported[1],['∃○2 → P ○2','b : Nat','P b'])

// Only the premise depends on the witness. The conclusion remains a proposition.
const openRule={nodes:['unpack','bind','bind'].map((kind,i)=>({id:'p'+i,kind})),
  links:{'p0.1':'p1','p1.0':'p2','t0.0':'p0'}}
const openFaces=faces(carry.cases[0],openRule)
assert.deepEqual(openFaces,['∃x → Q x','∃x → ◎3 x','∀x → ◎3 x → (∃y → Q y)'])
assert.equal(faces(carry.cases[0],openRule,'p1')[0],openFaces[2])
assert.equal(faces(carry.cases[0],openRule,'p2')[0],'◎3 a → (∃x → Q x)')
openRule.links['p0.0']='s0'
assert.equal(faces(carry.cases[0],openRule,'p2')[0],'P a → (∃x → Q x)')
delete openRule.links['t0.0']
assert.equal(faces(carry.cases[0],openRule)[2],'∀x → P x → ◇2')

const counter=lessons.find(l=>l.id==='05-counter')
const partialCounter=structuredClone(counter.tasks[0].config.referenceAnswer)
delete partialCounter.links['p1.0']
assert.deepEqual(faces(counter.cases[0],partialCounter,'p1'),['⊥','∃x → ◎3 x','∀x → ¬◎3 x'])
assert.deepEqual(portSymbols('strong'),['∀○1 → ◎3 ○1','∀○1 → (∀○2 → ○2 < ○1 → ◎3 ○2) → ◎3 ○1'])

const symmetry=lessons.find(l=>l.number==='5-3').cases[0]
const backwardEq=links=>chain(['subst'],{'t0.0':'p0',...links},symmetry)[0]
assert.deepEqual(backwardEq({}),['b = a','○1 = b / ○1 = a','○1 = a / b = ○1'])
assert.deepEqual(backwardEq({'p0.0':'s2'}),['b = a','a = b','a = a'])
for(const [source,expected] of [['s0','a = b'],['s1','b = a']]){
  const labels=chain(['subst','refl'],{'t0.0':'p0','p0.1':'p1','p1.0':source},symmetry)
  assert.equal(labels[0][1],expected)
}

// Previewing the left argument must not exclude the other legal direction.
const choices={...symmetry,given:[...symmetry.given,{term:'rev',type:'y = x'}]}
const previewBoard={nodes:[{id:'p0',kind:'subst'}],links:{'t0.0':'p0'}}
const preview=assess(previewBoard,choices)
assert(!preview.pass)
assert.deepEqual(preview.ports['p0.0'].suggestions,['?x₁ = y','?x₁ = x'])
assert.deepEqual(preview.ports['p0.1'].suggestions,['?x₁ = x','y = ?x₁'])
assert.equal(preview.ports['p0.0'].type,'?x₁ = ?x₂')
assert.deepEqual(matchingPorts(previewBoard,choices,'p0.0',['s2','s3']),['s2','s3'])
for(const [eq,term,original] of [['s2','s0','a = a'],['s3','s1','b = b']]){
  const links={'t0.0':'p0','p0.0':eq}
  assert.equal(chain(['subst'],links,choices)[0][2],original)
  const complete={nodes:[...previewBoard.nodes,{id:'p1',kind:'refl'}],links:{...links,'p0.1':'p1','p1.0':term}}
  assert(assess(complete,choices).pass)
}
const underFunction=lessons.find(l=>l.number==='5-6').cases[0]
assert.deepEqual(faces(underFunction,previewBoard),['f a = f b','○1 = a / ○1 = b','f ○1 = f b / f a = f ○1'])

const forwardBoard={...previewBoard,links:{'p0.1':'s2'}}
assert.deepEqual(faces(symmetry,forwardBoard),['○2 = b / a = ○2','a = ○2 / b = ○2','a = b'])
assert.deepEqual(faces({...symmetry,goals:['x = x']},previewBoard),['a = a','○1 = a','○1 = a'])

// Division can appear several times within each alternative. Preserve the
// grouping for wrapping, and use the same punctuation in the plain label.
{
  const task={context:'(a b : Rat)',given:[],goals:['a / 2 = b / 2']}
  const r=assess(previewBoard,task),v=notation(task,r),choices={}
  const labels=socketLabels(r,v.full,v.visible,{},choices)
  assert.deepEqual(choices['p0.1'],['○1 / 2 = b / 2','a / 2 = ○1 / 2'])
  assert.equal(labels['p0.1'],'○1 / 2 = b / 2 / a / 2 = ○1 / 2')
  assert.equal(joinChoices(choices['p0.1'],t=>'['+t+']'),'[○1 / 2 = b / 2 /] [a / 2 = ○1 / 2]')
  assert.equal(joinChoices([labels.p0]),'a / 2 = b / 2')
  assert.equal(choices.p0,undefined)
  const data={...task,given:[{term:'h',type:task.goals[0]}]}
  const forward=assess(puzzle(['subst'],{'p0.1':'s0'}),data)
  const value=forward.values.p0,face=socketLabels(forward).p0
  assert.equal(face,'○2 / 2 = b / 2 / a / 2 = ○2 / 2')
  assert.equal(portDetail(value,value.type,null,v.full,t=>t,face).text,face)
}

// An open reflexivity input should retain the entire term, including applications.
const backwardRefl={'t0.0':'p0','p0.0':'s2','p0.1':'p1'}
assert.deepEqual(chain(['subst','refl'],backwardRefl,underFunction),[
  ['f a = f b','a = b','f a = f a'],['f a = f a','f a : B']
])
assert.deepEqual(chain(['subst','refl'],backwardRefl,symmetry)[1],['a = a','a : A'])
const openApp={...backwardRefl,'p1.0':'p2','p2.0':'s0'}
assert.deepEqual(chain(['subst','refl','app'],openApp,underFunction)[1],['f a = f a','f a : B'])
const build={nodes:['subst','refl','app'].map((kind,i)=>({kind,id:'p'+i})),links:openApp}
assert(!assess(build,underFunction).pass)
assert(assess({...build,links:{...openApp,'p2.1':'s1'}},underFunction).pass)
const predicateTask={showTerms:true,context:'(A : Type) (P : A → Prop) (a : A)',given:[],goals:['P a = P a']}
assert.deepEqual(chain(['refl'],{'t0.0':'p0'},predicateTask)[0],['P a = P a','P a : Prop'])

// Both ends of an unfinished reflexivity wire preview the same alternatives.
const openReflLinks={'t0.0':'p0','p0.1':'p1'}
assert.deepEqual(chain(['subst','refl'],openReflLinks,underFunction),[
  ['f a = f b','b = a / a = b','f b = f b / f a = f a'],
  ['f b = f b / f a = f a','f b : B / f a : B']
])
assert.deepEqual(chain(['subst','refl'],openReflLinks,symmetry),[
  ['b = a','a = b / b = a','a = a / b = b'],
  ['a = a / b = b','a : A / b : A']
])

// A type alone cannot distinguish two applications in an equality.
const anyItem=lessons.find(l=>l.id==='05-refl').tasks[2].cases[0]
assert.deepEqual(chain(['app'],{'p0.0':'s1','p0.1':'s0'},anyItem)[0],['f a : B','f : A → B','a : A'])
assert.deepEqual(chain(['app'],{'p0.0':'s1'},anyItem)[0],['f ○1 : B','f : A → B','○1 : A'])
assert.deepEqual(chain(['app'],{'p0.0':'s0','p0.1':'s1'},underFunction)[0],['f a : B','f : A → B','a : A'])

// The authored policy stays fixed when the same calculation is rewired.
const objectTask={context:'(A B : Type) (P : B → Prop)',given:[
  {term:'f',type:'A → B'},{term:'a',type:'A'}
],goals:['∃ x : B, P x']}
const calculation={'p0.0':'s0','p0.1':'s1'}
assert.deepEqual(chain(['app'],calculation,objectTask)[0],['B','A → B','A'])
const wired={...calculation,'p1.0':'p0','t0.0':'p1'}
assert.deepEqual(chain(['app','witness'],wired,objectTask)[0],['B','A → B','A'])
const linked=chain(['app','witness'],wired,{...objectTask,showTerms:true})
assert.deepEqual(linked[0],['f a : B','f : A → B','a : A'])
assert.equal(linked[1][1],linked[0][0])
const arithmetic=chain(['succ','predNat','refl'],{'p0.0':'s3','p1.0':'p0','p2.0':'p1'})
assert.deepEqual(arithmetic[0],['Nat.succ a : Nat','a : Nat'])
assert.deepEqual(arithmetic[1],['Nat.pred (Nat.succ a) : Nat',arithmetic[0][0]])
assert.equal(arithmetic[2][1],arithmetic[1][0])

for(const [op,sign] of [['powNat','^'],['mulNat','×'],['addNat','+'],['boolAnd','&&'],['boolOr','||']]){
  const bool=op.startsWith('bool'),type=bool?'Bool':'Nat',symbol=bool?'Bool':'ℕ'
  const terms=bool?['true','false']:['2','3']
  const task={showTerms:true,context:'',given:terms.map(term=>({term,type,constant:true})),goals:[type]}
  const expected=(a,b,t)=>[a+' '+sign+' '+b+' : '+t,a+' : '+t,b+' : '+t]
  assert.deepEqual(portSymbols(op),expected('○1','○2',symbol))
  for(const target of [{},{'t0.0':'p0'}]){
    for(const links of [{},{'p0.0':'s0'},{'p0.1':'s1'}]){
      const graph=puzzle([op],{...links,...target})
      const a=links['p0.0']?terms[0]:'○1',b=links['p0.1']?terms[1]:'○2'
      assert.deepEqual(faces(task,graph),expected(a,b,type))
      assert(!assess(graph,task).pass)
    }
  }
}
const nested=chain(['powNat','mulNat','addNat'],{'p2.0':'p0','p2.1':'p1','p0.0':'s3'})
assert.equal(nested[2][0],'(a ^ ○2) + (○3 × ○4) : Nat')
assert.deepEqual(nested[2].slice(1),[nested[0][0],nested[1][0]])
const law=chain(['powNat','addComm'],{'p0.0':'s3','p1.0':'p0'})
assert.deepEqual(law[1],['(a ^ ○2) + ○3 = ○3 + (a ^ ○2)',law[0][0],'○3 : Nat'])
const twice=chain(['boolOr','flipTwice'],{'p1.0':'p0'})
assert.deepEqual(twice[1],['!(!(○1 || ○2)) = ○1 || ○2',twice[0][0]])
for(const [op,term] of [['succ','S(○1)'],['predNat','max(○1−1,0)'],['flip','!(○1)']]){
  const type=op==='flip'?'Bool':'Nat'
  assert.deepEqual(chain([op],{})[0],[term+' : '+type,'○1 : '+type])
}
for(const op of ['choose','iterate','recur']){
  assert.deepEqual(chain([op],{})[0],portSymbols(op))
  assert(chain([op],{'p0.0':'s3'})[0][0].includes(op==='choose'?'false ↦ a, true ↦ ○2':'(a, ◎2)'))
}
const logic={context:'(P Q : Prop)',given:[{term:'h',type:'P → Q'},{term:'hp',type:'P'}],goals:['Q']}
assert.deepEqual(chain(['app'],calculation,logic)[0],['Q','P ⇒ Q','P'])

// Exactly the same application has type-only or named faces before and after wiring.
const typeOnly={...anyItem,showTerms:false}
assert.deepEqual(chain(['app'],{'p0.0':'s1'},typeOnly)[0],['B','A → B','A'])
assert.deepEqual(chain(['app'],{'p0.0':'s1','p0.1':'s0'},typeOnly)[0],['B','A → B','A'])
const selfMap={...anyItem,given:[{term:'f',type:'A → A'}]}
assert.deepEqual(chain(['app'],{'p0.0':'s0'},selfMap)[0],['f ○1 : A','f : A → A','○1 : A'])
const partialChain=chain(['app','app'],{'p0.0':'s0','p1.0':'s0','p1.1':'p0'},selfMap)
assert.equal(partialChain[0][0],partialChain[1][2])
assert.equal(partialChain[1][0],'f (f ○1) : A')
const waiting=chain(['app','refl'],{'p0.0':'s1','p1.0':'p0'},anyItem)
assert.deepEqual(waiting[1],['f ○1 = f ○1','f ○1 : B'])

// Two partially applied inputs should have independent slots.
const practice={
  cases:[{context:'',given:[{term:'And',type:'Prop → Prop → Prop',constant:true}],goals:['Prop'],showTerms:true}],
  start:puzzle(['app','app'],{'p1.0':'s0','p0.0':'p1'})
}
assert.deepEqual(faces(practice.cases[0],practice.start),['And ○1 ○2 : Prop','And ○1 : Prop → Prop','○2 : Prop'])
assert.equal(faces(practice.cases[0],practice.start,'p1')[2],'○1 : Prop')

// Numeric arguments must agree even when an operation is overloaded.
for(const type of ['Nat','Int','Rat','Real','Complex']){
  for(const [op,start,end,out] of [
    ['leChain','x ≤ y','y ≤ z','x ≤ z'],['leAnti','x ≤ y','y ≤ x','x = y'],
    ['addEq','x = y','y = z','x + y = y + z'],['mulEq','x = y','y = z','x * y = y * z']
  ]){
    const board=puzzle([op],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})
    const task={context:'(x y z : '+type+')',given:[{term:'a',type:start},{term:'b',type:end}],goals:[out]}
    const ordered=op.startsWith('le')
    const report=assess(board,task)
    assert.equal(report.pass,!(ordered&&type==='Complex'),op+' '+type)
    if(report.pass&&ordered)assert(!report.code.includes('Nat.le_'))
    assert(!assess(board,{...task,context:'(x : Bool) (y z : '+type+')'}).pass)
  }
}
