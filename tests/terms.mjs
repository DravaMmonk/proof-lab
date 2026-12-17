import {notation,compact} from '../dist/board/notation.js'
import {lessons} from './helpers/course.mjs'
import {parts} from '../dist/core/components.js'
import {portSymbols,inputLabel,portDetail,socketLabels} from '../dist/board/port-display.js'
import assert from 'node:assert/strict'
import {assess,displayType} from '../dist/core/proof.js'
import {termIndex,slotIndex} from '../dist/board/term-index.js'
import {portRun} from '../dist/board/port-glyphs.js'
import {slotFormula} from '../dist/ui/dom.js'

for(const [type,expected] of [
  ['True','⊤'],['False → P','⊥ → P'],['P → False','¬P'],['(P → False) → False','¬¬P'],
  ['P ∨ Q → False','¬(P ∨ Q)'],['(P → Q) → False','¬(P → Q)'],['P → Q → False','P → ¬Q'],
  ['∀ x : A, P x → False','∀ x : A, ¬P x'],['(∃ x : A, P x) → False','¬(∃ x : A, P x)'],
  ['true = false → False','¬(true = false)'],['True.intro','True.intro'],['False.elim h','False.elim h']
])assert.equal(displayType(type),expected)
assert.equal(parts.absurd[0],'爆炸定理')

const run=portRun('∀x → P x → R')
assert.equal(run.match(/<svg /g).length,1)
assert.equal(run.match(/<path /g).length,7)
assert.match(run,/∀x → P x → R<svg aria-hidden="true"/)
assert.match(portRun('x < y'),/x &lt; y/)
assert.equal(portRun('自然数'),'自然数')

const slots=slotIndex()
assert.equal(slots('?h₁ : ?A₂ → A₂'),'x : □1 → A₂')
assert.equal(slots('?₁ : ?B₂ → ?A₂'),'y : □2 → □1')
assert.equal(slots('?x₁ = ?f₁ ?h₁'),'z = f x')
assert.equal(slots('?f₂ ?x₁ = ?f₁ ?x₂'),'g z = f w')
assert.equal(slotIndex(['f','x'])('?f₁ ?x₁'),'g y')
assert.equal(slotIndex()('?f₁ ?x₁ = ?f₂ ?x₂'),'f x = g y')
assert.equal(slots('?P₁ ∨ ?P₁'),'◇1 ∨ ◇1')
assert.equal(slotFormula(slots('?₁ : ?A₂'),true),'y : 待定类型 1')
assert.equal(slotFormula(slots('P < Q?')),'P &lt; Q?')
assert.match(slotFormula('□12'),/data-compact/)

for(const [kind,def] of Object.entries(parts)){
  const symbols=portSymbols(kind)
  assert.equal(symbols.length,def[3].length+1,kind)
  for(const symbol of symbols){
    assert(!/[?一-龥]|\b[APQh]\b/u.test(symbol),symbol)
  }
}
assert.deepEqual(portSymbols('bind'),['□1 → □2','□2'])
assert.deepEqual(portSymbols('app'),['□2','□1 → □2','□1'])
assert.deepEqual(portSymbols('pair'),['◇1 ∧ ◇2','◇1','◇2'])
assert.deepEqual(portSymbols('trans'),['○1 = ○3','○1 = ○2','○2 = ○3'])
assert.deepEqual(portSymbols('congr'),['f ○1 = f ○2','f','○1 = ○2'])
assert.deepEqual(portSymbols('refl'),['○1 = ○1','○1'])
function reflexivityLabels(links){
  const task=lessons.find(l=>l.id==='04-03').cases[0]
  const report=assess({nodes:[{id:'p0',kind:'bind'},{id:'p1',kind:'refl'}],links:{'t0.0':'p0',...links}},task)
  const labels=socketLabels(report)
  return [inputLabel(report,'p1.0',labels['p1.0']),labels.p1]
}
assert.deepEqual(reflexivityLabels({}),['○1','○1 = ○1'])
assert.deepEqual(reflexivityLabels({'p1.0':'l0'}),['x : Nat','x = x'])
assert.deepEqual(reflexivityLabels({'p0.0':'p1'}),['x : Nat','x = x'])
assert.equal(slotFormula('A₁ → A₂'),'A₁ → A₂')
assert.equal(slotFormula('□1 → □2').match(/<svg /g).length,2)
for(const [shape,role] of [['□','类型'],['◇','命题'],['○','项']]){
  const html=slotFormula(shape+'2')
  assert(html.includes('aria-label="'+role+' 2"')&&html.includes('>2</text>'))
}
const identity=lessons.find(l=>l.id==='02-01').tasks[0]
function labelsFor(links){
  const task=identity.cases[0],board={...identity.start,links},r=assess(board,task)
  const labels=socketLabels(r)
  return [labels['p0.0'],labels.p0]
}
assert.deepEqual(labelsFor({}),['□2','□1 → □2'])
assert.deepEqual(labelsFor({'t0.0':'p0'}),['A','A → A'])
assert.deepEqual(labelsFor({'t0.0':'p0','p0.0':'l0'}),['A','A → A'])

function partial(number,kinds,links){
  const task=lessons.find(l=>l.number===number).tasks[0].cases[0]
  const board={nodes:kinds.map((kind,i)=>({id:'p'+i,kind})),links}
  const report=assess(board,task)
  return socketLabels(report)
}
const applied=partial('2-1',['app'],{'p0.0':'s0','p0.1':'s1'})
assert.deepEqual([applied['p0.0'],applied['p0.1'],applied.p0],['A → B','A','B'])
assert.equal(partial('2-1',['app'],{'p0.1':'s1'})['p0.0'],'A → □2')
assert.equal(partial('2-1',['app'],{'p0.0':'s0'}).p0,'B')
const wrong={nodes:[{id:'p0',kind:'app'}],links:{'p0.0':'s0','p0.1':'s0'}}
const example=lessons.find(l=>l.number==='2-1').tasks[0].cases[0]
const expected=assess({...wrong,links:{'p0.0':'s0'}},example)
assert.equal(socketLabels(assess(wrong,example),expected.ports)['p0.1'],'A')
const chain=partial('2-14',['app','app'],{'p1.1':'p0'})
assert.deepEqual([chain.p0,chain['p1.1'],chain.p1],['□2','□1','□2'])
assert.equal(partial('3-1',['pair'],{'p0.0':'s0'}).p0,'Q ∧ ◇2')
const trans=partial('5-5',['trans'],{'p0.0':'s0'})
assert.deepEqual([trans['p0.1'],trans.p0],['y = ○3','x = ○3'])

const apps={nodes:[{id:'p0',kind:'app'},{id:'p1',kind:'app'}],links:{}}
const task=identity.cases[0]
const index=termIndex(task,apps,assess(apps,task))
assert.deepEqual(['p0.0','p1.0','t0.0'].map(id=>index.slots(index.names[id])),['f','g','f₁'])

const assumptionTask=lessons.find(l=>l.id==='04-none').tasks[0]
const assumption=assess(assumptionTask.config.referenceAnswer,assumptionTask.cases[0])
assert.equal(inputLabel(assumption,'p3.1',socketLabels(assumption)['p3.1']),'h₂ : P x')
assert.equal(inputLabel(assumption,'p3.1','P y'),'P y')

const carry=lessons.find(l=>l.id==='04-carry').cases[0]
for(const links of [{},{'t0.0':'p0'},{'p0.0':'s0'},{'p0.0':'s0','t0.0':'p0'}]){
  const report=assess({nodes:[{id:'p0',kind:'unpack'}],links},carry)
  const view=notation(carry,report)
  const labels=socketLabels(report,report.ports,view.full)
  const predicate=links['p0.0']?'P y':'[□1 y]'
  assert.equal(compact(labels['p0.0']),'∃y → '+predicate)
  assert.ok(compact(labels['p0.1']).startsWith('∀y → '+predicate+' → '))
  if(links['t0.0'])assert.equal(compact(labels.p0),'∃x → Q x')
  if(links['t0.0']&&links['p0.0'])
    assert.equal(compact(labels['p0.1']),'∀y → P y → (∃x → Q x)')
}

const order=lessons.find(l=>l.id==='04-order').tasks[0]
const proof=assess(order.config.referenceAnswer,order.cases[0])
const notationForOrder=notation(order.cases[0],proof)
assert.equal(compact(notationForOrder.full(proof.values.s0.type)),'∀x → ∀y → P x')
assert.equal(compact(notationForOrder.full(proof.values.p0.type)),'∀y → ∀x → P x')
assert.equal(notationForOrder.full(proof.locals.l0.name),'y')
assert.equal(notationForOrder.full(proof.locals.l1.name),'x')
assert.equal(notationForOrder.full('∀ y : A, P x'),'∀ x : A, P y')
assert.equal(notationForOrder.full('P x₂'),'P x')
assert.match(proof.code,/fun \(x : A\) => fun \(x₂ : A\) => h x₂ x$/)
const detail=(v,type,port)=>portDetail(v,type,port,notationForOrder.full,slotIndex()).text
assert.equal(detail(proof.values.l1,'A'),'x : A')
assert.equal(detail(proof.values.s0,proof.values.s0.type),'h : ∀ x : A, ∀ y : A, P x')
assert.equal(detail(null,'Nat'),'? : Nat')
assert.equal(portDetail(null,'Nat',{name:'?x₁'},w=>w,slotIndex(),'○1 : Nat').text,'○1 : Nat')
assert.equal(detail(null,'A',{name:'x₂',connected:false}),'x : A')
assert.equal(detail({term:'hn'},'P → False'),'hn : ¬P ≡ P → ⊥')
const witnesses=notation(lessons.find(l=>l.id==='04-02').cases[0])
assert.equal(witnesses.full('P m ∧ P n'),'P a ∧ P b')
assert.equal(compact(witnesses.full('∃ n : Nat, P n')),'∃x → P x')
assert.equal(compact('¬(∃ x : A, P x)'),'¬(∃x → P x)')
assert.deepEqual(portSymbols('witness'),['∃x → [□1 x]','○1','[□1 ○1]'])
assert.match(slotFormula('[□1 x]'),/predicate-application.*<path.*<\/svg> x<\/span>/)
assert.equal(slotFormula('[□1 x]',true),'待定谓词 1 作用于 x')
assert.equal(slotFormula('P x ∧ R x y'),'P x ∧ R x y')
assert.equal(slotFormula('P ?'),'P ?')
assert.match(slotFormula(portSymbols('induction')[2]),/ x<\/span> → .*\(x\+1\)<\/span>$/)
const existential=lessons.find(l=>l.id==='04-02').cases[0]
function witnessInputs(links){
  const report=assess({nodes:[{id:'p0',kind:'witness'}],links},existential)
  const labels=socketLabels(report,report.ports,witnesses.full)
  return ['p0.0','p0.1'].map(key=>inputLabel(report,key,labels[key],witnesses.full))
}
assert.deepEqual(witnessInputs({}),['○1','[□1 ○1]'])
const joined=slotFormula('[□1 ○1]')
assert.equal(joined.match(/<svg /g).length,1)
assert.match(joined,/<path .*<circle /s)
assert.equal(joined.match(/<path d="([^"]+)/)[1]+' Z',slotFormula('□1').match(/<path d="([^"]+)/)[1])
assert.equal(slotFormula('[□1 ○1]',true),'待定谓词 1 作用于 待定项 1')
assert.doesNotMatch(slotFormula('[□1 a]'),/<circle/)
assert.deepEqual(witnessInputs({'p0.0':'s0'}),['a : Nat','[□1 a]'])
assert.deepEqual(witnessInputs({'t0.0':'p0'}),['○1 : Nat','P ○1'])
assert.deepEqual(witnessInputs({'t0.0':'p0','p0.0':'s0'}),['a : Nat','P a'])
assert.deepEqual(witnessInputs({'t0.0':'p0','p0.1':'s2'}),['b : Nat','P b'])
const objects=notation(lessons.find(l=>l.id==='05-congr').cases[0])
const universal=lessons.find(l=>l.id==='04-01').cases[0]
const applyAll=assess({...wrong,links:{'p0.0':'s0'}},universal)
assert.equal(inputLabel(applyAll,'p0.1',applyAll.ports['p0.1'].type),'○1 : Nat')
assert.equal(inputLabel(expected,'p0.1','A'),'A')
assert.equal(inputLabel(expected,'t0.0','B'),'B')
assert.equal(inputLabel(proof,'p2.1','A',notationForOrder.full),'y : A')
assert.equal(inputLabel(proof,'p3.1','A',notationForOrder.full),'x : A')
// The argument can be wired first, before application becomes specialization.
const pending=structuredClone(order.config.referenceAnswer)
delete pending.links['p2.0']
for(const [source,label] of [['l0','y : A'],['l1','x : A']]){
  pending.links['p2.1']=source
  const r=assess(pending,order.cases[0]),view=notation(order.cases[0],r)
  assert.notEqual(r.values.p2.rule,'代入特例')
  const face=socketLabels(r,r.ports,view.full)['p2.1']
  assert.equal(inputLabel(r,'p2.1',face,view.full),label)
  assert.equal(inputLabel(r,'p2.1','B',view.full),'B')
}
assert.equal(notation(example).givenLabel(1,'A'),'A')
const special=notation(universal)
assert.equal(special.givenLabel(1,'Nat'),'a : Nat')
assert.equal(special.givenLabel(2,'Nat'),'b : Nat')
for(const [src,name] of [['s1','a'],['s2','b']]){
  const result=assess({...wrong,links:{'p0.0':'s0','p0.1':src}},universal)
  assert.equal(inputLabel(result,'p0.1','Nat',special.full),name+' : Nat')
  assert.equal(special.full(result.values.p0.type),'P '+name)
}
assert.equal(objects.full('f x = f y'),'f a = f b')
assert.equal(objects.full('(∀ x : A, P x) → P x'),'(∀ x : A, P x) → P a')

const levels=lessons.filter(l=>l.features.named)
assert.equal(levels[0].id,'01-04')
let count=0
for(const level of levels)for(const lesson of level.tasks)for(const task of lesson.cases){
  const ref=lesson.config.referenceAnswer
  for(const board of [lesson.start,ref,...Object.keys(ref.links).map(key=>{
    const links={...ref.links};delete links[key];return {...ref,links}
  })]){
    const r=assess(board,task),{rows,names,slots}=termIndex(task,board,r)
    assert.equal(new Set(rows.map(row=>row.term+' : '+row.type)).size,rows.length)
    if(lesson===identity&&task===identity.cases[0]&&board===lesson.start)assert(rows.some(row=>row.term==='A'&&row.type==='Type'&&row.ports.has('t0.0')))
    if(lesson===identity&&task===identity.cases[0]&&board===ref)assert(rows.some(row=>row.term==='x'&&row.local&&row.ports.has('p0.0')))
    assert(rows.length)
    for(const row of rows)assert(!slots(row.term+row.type).includes("?"))
    for(const row of rows)assert(row.term&&row.type&&!row.term.includes('undefined'))
    for(const id of Object.keys(r.ports))assert(names[id])
    for(const [key,source] of Object.entries(board.links))if(!key.startsWith('t'))assert.equal(names[key],names[source])
    const view=notation(task,r)
    const rendered=socketLabels(r,r.ports,view.full)
    for(const label of Object.values(rendered))assert.doesNotMatch(compact(label),/[∀∃] \S+ :/)
    const labels=socketLabels(r)
    for(const [key,v] of Object.entries({...r.values,...r.ports})){
      assert(labels[key],level.id+' '+key)
      assert(!labels[key].includes('?'),level.id+' '+key+' '+labels[key])
      if(board===ref&&!v.type.includes('?'))assert.equal(labels[key],displayType(v.type),level.id+' '+key)
    }
    if(level.number==='3-3'&&lesson===level.tasks[0]&&task===lesson.cases[0]&&board===lesson.start){
      assert.deepEqual([labels.s0,labels.s1,labels['p0.0'],labels['p0.1'],labels.p0],['Q','P','P','Q','P ∧ Q'])
      assert.equal(names['p0.0'],'?h₁')
    }
    count++
  }
}
console.log(count,'type lookup checks')
