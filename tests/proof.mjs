import {compareTerms} from '../dist/ui/proof-summary.js'
import {lessons,atNumber,targetCase,reference,puzzle,player} from './helpers/course.mjs'
import assert from 'node:assert/strict'
import {course,inventory} from '../dist/course/lessons.js'
import {validate,assess,infer,checkGraph,escapesScope,negationArrow} from '../dist/core/proof.js'
import {canEnter,recordTask,migrateCircuit,restoreBoard,resumeTasks,taskKey,taskStatus} from '../dist/course/progress.js'
import {flowLayout} from '../dist/board/flow.js'

const foundationsTask=id=>lessons.flatMap(l=>l.tasks).find(t=>(t.config.formerLevel??t.id)===id)

// The two-step challenge must construct the invariant and project its result.
{
  const l=atNumber('9-8'),c=targetCase('9-8'),answer=reference('9-8')
  assert.deepEqual(l.start.nodes,[])
  assert.deepEqual(l.start.links,{})
  assert.deepEqual(c.given.map(g=>g.type),['P 0','P (Nat.succ 0)','∀ n : Nat, P n → P (Nat.succ (Nat.succ n))'])
  assert.deepEqual(c.goals,['∀ n : Nat, P n'])
  const proof=assess(answer,c)
  assert(proof.pass&&checkGraph(proof.ir).pass)
  assert.match(proof.code,/Nat\.rec \(motive := \(fun n : Nat => P n ∧ P \(Nat\.succ n\)\)\)/)
  // The jump rule cannot serve as a one-step induction hypothesis.
  assert(!assess(puzzle(['induction'],{'p0.0':'s0','p0.1':'s2','t0.0':'p0'}),c).pass)
  const swapped=structuredClone(answer)
  for(const [pin,source] of Object.entries(swapped.links))
    if(['s0','s1'].includes(source))swapped.links[pin]=source==='s0'?'s1':'s0'
  assert(!assess(swapped,c).pass)
}

// Generalising a starting pair must leave the fixed parameter of F intact.
{
  const c=targetCase('9-8')
  const base='F 0 0 ∧ G (Nat.succ 0)'
  const step='∀ n : Nat, F 0 n ∧ G (Nat.succ n) → F 0 (Nat.succ n) ∧ G (Nat.succ (Nat.succ n))'
  const task={...c,context:'(F : Nat → Nat → Prop) (G : Nat → Prop)',
    given:c.given.slice(0,2).map((g,i)=>({...g,type:i?step:base})),goals:['∀ i : Nat, F 0 i ∧ G (Nat.succ i)']}
  const answer=puzzle(['induction'],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})
  assert(assess(answer,task).pass)
  for(const links of [{'p0.0':'s0'},{'p0.1':'s1'}]){
    const inferred=infer(puzzle(['induction'],links),task)
    assert.equal(inferred.values.p0.type,'∀ n : Nat, F 0 n ∧ G (Nat.succ n)')
    assert(!inferred.pass)
  }
  for(const goal of ['∀ i : Nat, F i i ∧ G (Nat.succ i)','∀ i : Nat, F 0 i ∧ G i','∀ i : Nat, F 0 i ∨ G (Nat.succ i)'])
    assert(!assess(answer,{...task,goals:[goal]}).pass)
}

// The index may be outside another universal quantifier. Its witness has
// to work for every inner variable, including after renaming a binder.
{
  const c=targetCase('9-8')
  const proof=puzzle(['induction'],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})
  const base='∀ x : Nat, F 0 x'
  const step='∀ n : Nat, (∀ x : Nat, F n x) → (∀ y : Nat, F (Nat.succ n) y)'
  const task={...c,context:'(F : Nat → Nat → Prop)',
    given:c.given.slice(0,2).map((g,i)=>({...g,type:i?step:base})),goals:['∀ i : Nat, ∀ x : Nat, F i x']}
  const result=assess(proof,task)
  assert(result.pass&&checkGraph(result.ir).pass)
  for(const goal of ['∀ i : Nat, ∀ x : Nat, F x i','∀ i : Nat, ∀ x : Nat, F (Nat.succ i) x',
    '∀ i : Nat, ∀ i : Nat, F i i'])assert(!assess(proof,{...task,goals:[goal]}).pass,goal)
  const captured={...task.given[1],type:step.replace('F (Nat.succ n) y','F (Nat.succ y) y')}
  assert(!assess(proof,{...task,given:[task.given[0],captured]}).pass)
}

// Finish all three reflexivity tasks before moving on to substitution.
{
  const level=atNumber('5-1'),next=atNumber('5-2')
  assert.equal(level.id,'05-refl')
  assert.deepEqual(level.tasks.map(t=>t.cases[0].goals),[['a = a'],['P = P'],['f a = f a']])
  assert.deepEqual(level.tasks.map(t=>t.cases[1].goals),[['b = b'],['Q = Q'],['g b = g b']])
  assert.equal(next.id,'05-subst')
  assert.equal(atNumber('5-9').id,'05-places')
  const state={done:[...level.ancestors],taskDone:level.ancestors.flatMap(i=>lessons[i].tasks.map(t=>taskKey(lessons[i],t)))}
  resumeTasks(state,lessons)
  assert(canEnter(state,lessons,lessons.indexOf(level)))
  for(const [i,task] of level.tasks.entries()){
    assert(!canEnter(state,lessons,lessons.indexOf(next)))
    assert.equal(taskStatus(state,level,i,true),'ready')
    if(i<2)assert.equal(taskStatus(state,level,i+1,true),'locked')
    recordTask(state,level,lessons.indexOf(level),task,reference('5-1',i))
  }
  assert(canEnter(state,lessons,lessons.indexOf(next)))
}

assert.deepEqual(atNumber('1-4').features,{})
const early={abstraction:true,named:true}
assert.deepEqual(atNumber('2-4').features,early)
assert.deepEqual(atNumber('3-2').features,early)
assert.deepEqual(atNumber('3-7').features,{...early,backward:true,metas:true})
assert.deepEqual(atNumber('3-3').features,{...early,backward:true})
assert.deepEqual(atNumber('4-3').features,{...early,metas:true,backward:true,scope:true})
assert(!validate(puzzle(['pair']),atNumber('2-1')))
assert(validate(puzzle(['bind']),atNumber('2-4')))
assert(!validate(puzzle(['bind0']),atNumber('2-4')))
assert(!validate(puzzle(['refl']),atNumber('3-3')))
assert(!validate(puzzle(['trans']),atNumber('4-4')))
assert.throws(()=>course([{...lessons[0].config,requires:['no-such-level']}]))
const branch=course([lessons[0].config,{...atNumber('2-1').config,requires:['01-01']},{...atNumber('3-1').config,requires:['01-01']}])
assert.deepEqual(branch.lessons[2].known,['pair'])
for(const l of lessons){
  for(const t of l.tasks){
    const ref=t.config.referenceAnswer
    const selected=inventory(lessons,t,()=>true).filter(x=>!x.reason).map(x=>x.kind)
    for(const n of ref.nodes)assert(selected.includes(n.kind),l.number+' '+n.kind)
    for(const c of t.cases){
      const reordered={...ref,nodes:[...ref.nodes].reverse(),links:Object.fromEntries(Object.entries(ref.links).reverse())}
      assert(assess(reordered,c).pass,l.number+' order')
      for(const key of Object.keys(ref.links)){
        const partial=structuredClone(ref)
        delete partial.links[key]
        assert(!assess(partial,c).pass,l.number+' missing '+key)
      }
    }
  }
}
const back=atNumber('3-3')
const deep=puzzle(['pair','pair'],{'t0.0':'p0','p0.1':'p1'})
let r=infer(deep,back.tasks[0].cases[0])
assert(!r.pass)
assert.deepEqual(Object.values(r.ports).map(p=>p.type),['P','Q ∧ R','Q','R'])
assert.equal(infer(deep,back.tasks[0].cases[1]).ports['p1.1'].type,'C')
delete deep.links['t0.0']
assert(infer(deep,back.tasks[0].cases[0]).ports['p1.1'].type.startsWith('?'))
const backwardApp=puzzle(['app'],{'t0.0':'p0','p0.1':'s1'})
r=infer(backwardApp,atNumber('2-1').cases[0])
assert.equal(r.ports['p0.0'].type,'A → B')
assert(!r.pass)
const trans=puzzle(['trans'],{'t0.0':'p0'})
r=infer(trans,atNumber('5-5').tasks[0].cases[0])
assert.equal(r.ports['p0.0'].type.split(' = ')[1],r.ports['p0.1'].type.split(' = ')[0])
trans.links['p0.0']='s0'
assert.equal(infer(trans,atNumber('5-5').tasks[0].cases[0]).ports['p0.1'].type,'y = z')
assert.deepEqual(atNumber('4-3').tasks.map(t=>t.taskId),['1','2'])
const [scoped]=atNumber('4-3').tasks,sc=scoped.cases[0]
assert.equal(sc.given.length,0)
const openScope=puzzle(['bind','refl'],{'t0.0':'p0','p0.0':'p1'})
r=infer(openScope,sc)
assert.equal(r.locals.l0.type,'Nat')
assert.equal(r.ports['p0.0'].type,'x = x')
assert.equal(r.ports['p1.0'].type,'Nat')
assert(!r.pass)
openScope.links['p1.0']='l0'
assert(!escapesScope(openScope))
assert(infer(openScope,sc).pass)
const leak=structuredClone(openScope)
leak.links['t1.0']='l0'
assert(escapesScope(leak))
assert(!infer(leak,{...sc,goals:[...sc.goals,'Nat']}).pass)
const nested=puzzle(['bind','bind'],{'t0.0':'p0','p0.0':'p1','p1.0':'l0'})
assert(infer(nested,{...sc,goals:['Nat → Bool → Nat']}).pass)
nested.links['p1.0']='l1'
assert(!infer(nested,{...sc,goals:['Nat → Bool → Nat']}).pass)
const oldBoard=puzzle(['refl','bind0'],{'t0.0':'p1','p1.0':'p0','p0.0':'s0'})
const upgraded=migrateCircuit(oldBoard,scoped)
assert(validate(upgraded,scoped)&&infer(upgraded,sc).pass)
const legacy={board:puzzle(['app','trans'],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})}
restoreBoard(legacy,atNumber('2-1'))
assert.equal(legacy.board.nodes.length,1)
assert.equal(legacy.legacyBoard.nodes.length,2)
console.log('Dependency isolation, missing proofs, reverse inference, nesting, scope escape and legacy circuits passed.')
const uni=atNumber('4-1').cases[0]
const instance=infer(puzzle(['app'],{'p0.0':'s0','t0.0':'p0'}),uni)
assert.equal(instance.ports['p0.1'].name,'n')
assert(!instance.pass)
const existence=atNumber('4-2').cases[0]
const missing=infer(puzzle(['witness'],{'p0.1':'s2','t0.0':'p0'}),existence)
assert.equal(missing.ports['p0.0'].name,'n')
assert(!missing.pass)
const inferred=infer(puzzle(['witness'],{'p0.0':'s1','p0.1':'s2','t1.0':'p0'}),{...existence,goals:['Nat',...existence.goals]})
assert(inferred.results[1].pass)
assert(!validate(leak,{...scoped,cases:[{...sc,goals:[...sc.goals,'Nat']}]}))
for(const c of scoped.cases){
  assert(!assess(scoped.start,c).pass)
  assert(assess(scoped.config.referenceAnswer,c).pass)
}
const previousProof={done:[lessons.indexOf(atNumber('4-3'))]}
resumeTasks(previousProof,lessons)
assert.equal(previousProof.done.length,0)
assert.deepEqual(previousProof.taskDone,['04-03'])
const partialProof={done:[],taskDone:['04-03@scope']}
resumeTasks(partialProof,lessons)
assert(!partialProof.taskDone.includes('04-03'))

for(const [num,invalid] of [['5-2','S y'],['5-3','y = z'],['5-4','z = x'],['5-6','g x = f y'],['5-7','f z = f x']]){
  const c=targetCase(num)
  assert(!infer(reference(num),{...c,goals:[invalid]}).pass,num)
}
const before=structuredClone(reference('5-3'))
delete before.links['p1.1']
assert.equal(infer(before,targetCase('5-3')).ports['p1.1'].type,'x = x')
assert(!infer(puzzle(['subst'],{'p0.0':'s1','p0.1':'s0','t0.0':'p0'}),targetCase('5-2')).pass)
const direct=structuredClone(reference('3-4'))
direct.links['t0.0']='l1'
assert(!infer(direct,targetCase('3-4')).pass)
assert(infer(puzzle(['andSwap'],{'p0.0':'s0','t0.0':'p0'}),{...targetCase('3-5'),goals:['Q ∧ P']}).pass)
console.log('Proof rewards, prior saves, rule provenance, projection scope and substitution direction passed.')
const primitive=structuredClone(reference('5-2'))
delete primitive.links['t0.0']
assert.equal(infer(primitive,targetCase('5-2')).values.p0.type,'P y')
const wrongDomain=structuredClone(targetCase('5-7'))
wrongDomain.given[0].type='Bool → B'
assert(!infer(reference('5-7'),wrongDomain).pass)

for(const l of lessons)for(const t of l.tasks){
  assert(!t.tools.some(k=>/^bind\d+$/.test(k)))
  assert(t.cases.every(c=>c.given.every(v=>!v.local)))
}
const identity=atNumber('2-4'),blank=infer(identity.start,identity.cases[0])
assert.equal(blank.values.p0.type,'?A₁ → ?B₁')
assert.equal(blank.ports['p0.0'].type,'?B₁')
for(const [i,c] of identity.cases.entries()){
  const connected=infer(puzzle(['bind'],{'t0.0':'p0'}),c)
  assert(!connected.pass)
  assert.equal(connected.locals.l0.type,i?'Nat':'A')
  assert.equal(connected.ports['p0.0'].type,connected.locals.l0.type)
}
const oldConstant=puzzle(['bind0'],{'p0.0':'s1','t0.0':'p0'})
oldConstant.pos.phone={s0:[17,0],s1:[26,2]}
const migratedConstant=migrateCircuit(oldConstant,atNumber('2-4').tasks[1])
assert.deepEqual(migratedConstant.pos.phone,{l0:[17,0],s0:[26,2]})
assert.deepEqual(migrateCircuit(migratedConstant,atNumber('2-4').tasks[1]),migratedConstant)
assert(atNumber('2-4').tasks[1].cases.every(c=>infer(migratedConstant,c).pass))
const oldProjection=puzzle(['bind2','bind1','split'],{'p0.0':'s1','p1.0':'p0','p2.0':'s0','p2.1':'p1','t0.0':'p2'})
assert.deepEqual(migrateCircuit(oldProjection,atNumber('3-4')),reference('3-4'))
console.log('Early abstraction, typed locals, constant inputs and nested projections passed.')

assert.equal(targetCase('1-3').goals[2],'Type 1')
assert.equal(infer(reference('2-4'),targetCase('2-4')).locals.l0.role,'parameter')
assert.equal(infer(reference('2-7'),targetCase('2-7')).locals.l2.role,'assumption')
assert.equal(infer(reference('2-7'),targetCase('2-7')).locals.l2.name,'h')
assert.equal(infer(reference('2-1',1),targetCase('2-1',1)).values.p0.rule,'应用条件')
assert.equal(infer(reference('4-1'),targetCase('4-1')).values.p0.rule,'代入特例')
assert.equal(infer(reference('4-3'),targetCase('4-3')).locals.l1.role,'arbitrary')
for(const [num,correct] of [['5-3',0],['5-6',1]]){
  const level=atNumber(num),ref=reference(num)
  for(const c of level.cases){
    const id=ref.links['t0.0'],v=infer(ref,c).values[id]
    assert.equal(v.sites.count,2)
    for(const pos of [[0],[1],[0,1],[2]]){
      const b=structuredClone(ref)
      b.nodes.find(n=>n.id===id).positions=pos
      assert(validate(b,level))
      assert.equal(infer(b,c).pass,pos.length===1&&pos[0]===correct,num+' '+pos)
      delete b.links['t0.0']
      if(pos[0]===correct&&pos.length===1)assert.equal(infer(b,c).values[id].type,c.goals[0])
    }
  }
}
for(const positions of [[],[1,1],[-1],['0'],0]){
  const b=structuredClone(reference('5-3'))
  b.nodes[1].positions=positions
  assert(!validate(b,atNumber('5-3')))
}
console.log('Contextual reasoning labels, Type 1 and explicit substitution sites passed.')

for(const [id,b] of [
  ['07-select',puzzle(['bind'],{'p0.0':'l0','t0.0':'p0'})],
  ['07-rec',puzzle(['bind'],{'p0.0':'s0','t0.0':'p0'})],
  ['07-iterate',puzzle(['bind'],{'p0.0':'s0','t0.0':'p0'})]
]){
 const t=foundationsTask(id)
 assert(validate(b,t))
 for(const c of t.cases){
   assert(assess(b,{...c,behavior:null}).pass,id)
   assert(!assess(b,c).pass,id)
 }
}
assert(!foundationsTask('08-equivalence').tools.includes('em'))
assert(!foundationsTask('08-equivalence').tools.includes('dne'))
for(const l of lessons)for(const t of l.tasks){
 if(l.config.series.id===1&&l.chapter.id<6)assert(!t.tools.includes('em')&&!t.tools.includes('dne'))
 assert(!assess(t.start,t.cases[0]).pass,l.id+' task '+t.taskId+' starts solved')
}
console.log('Behavior checks, classical boundaries and starter states passed.')

{
 const t=lessons.find(l=>l.id==='s2-2-pow').tasks[1]
 const old=puzzle(['trans','trans'],{'p0.0':'s0','p1.0':'s1','p1.1':'s2','p0.1':'p1','t0.0':'p0'})
 const save={reference:true,board:{nodes:old.nodes,links:old.links,uid:2,pos:{}}}
 restoreBoard(save,t)
 assert.deepEqual(save.board,t.config.referenceAnswer)
 assert.deepEqual(save.legacyBoard,old)
}

// The first case alone suffices to determine all three connections.
for(const number of ['1-3','1-4']){
  const l=atNumber(number)
  assert.equal(l.presentation.mode,'match')
  for(const c of l.cases){
    assert.equal(c.given.length,3)
    assert.equal(c.goals.length,3)
    const valid=[]
    for(let i=0;i<27;i++){
      const links=Object.fromEntries(c.goals.map((_,j)=>['t'+j+'.0','s'+(Math.floor(i/3**j)%3)]))
      if(assess(puzzle([],links),c).pass)valid.push(links)
    }
    assert.deepEqual(valid,[reference(number).links])
  }
}
console.log('Type annotations and independent matching cases passed.')

{
  const bool=foundationsTask('07-bool')
  for(const c of bool.cases){
    for(const input of ['s0','s1']){
      const fixed=puzzle(['bind'],{'p0.0':input,'t0.0':'p0'})
      assert(!assess(fixed,c).pass)
    }
    assert(!assess(puzzle(['choose'],{'p0.0':'s1','p0.1':'s0','t0.0':'p0'}),c).pass)
  }
  for(const l of lessons.filter(l=>l.tasks[0].config.preparation)){
    const i=lessons.indexOf(l)
    const old={done:[i],taskDone:l.tasks.slice(1).map(t=>taskKey(l,t))}
    resumeTasks(old,lessons)
    assert(old.done.includes(i))
    assert(old.taskDone.includes(l.id+'@warmup'))
    assert.equal(taskStatus({...player(),developer:false,taskDone:[]},l,1,true),'locked')
  }
  let checks=0
  for(const l of lessons)for(const t of l.tasks)for(const c of t.cases){
    const ref=t.config.referenceAnswer,proof=assess(ref,c)
    for(const [phone,width] of [[true,390],[true,744],[false,1280]]){
      const ids=[...Object.keys(proof.values),...c.goals.map((_,i)=>'t'+i)]
      const cards=ids.map((id,i)=>({id,w:phone?140+i%3*33:235,h:90+i%4*24}))
      const pos=flowLayout(cards,ref.links,phone,width,-292,phone?460:width-84)
      assert(pos,l.id)
      for(const a of cards){
        const [x,y]=pos[a.id]
        if(phone)assert(Math.abs(x)+a.w/2<width/2)
        for(const b of cards)if(a!==b){
          const [u,v]=pos[b.id]
          assert(Math.abs(x-u)>=(a.w+b.w)/2||Math.abs(y-v)>=(a.h+b.h)/2,l.id)
        }
      }
      for(const [to,src] of Object.entries(ref.links))assert(pos[src][+phone]<pos[to.split('.')[0]][+phone])
      assert(validate({...ref,pos:{[phone?'phone':'desk']:pos}},t))
      checks++
    }
  }
  console.log('Boolean branches, older saves and '+checks+' measured-card layout simulations passed.')
}

const negation=lessons.find(l=>l.id==='03-neg')
const [applyNegation,explode,combined]=negation.tasks
assert.deepEqual(applyNegation.tray,['app'])
assert.match(applyNegation.task,/仅需使用函数应用/)
for(const task of [applyNegation,explode]){
  assert.equal(task.restriction,'')
  assert.deepEqual(task.tools,combined.tools)
}
assert.equal(combined.taskId,'1')
assert.deepEqual(explode.start.links,{'p0.0':'s1','p0.1':'s0'})
const half=assess({...applyNegation.config.referenceAnswer,links:{'p0.0':'s1'}},applyNegation.cases[0])
assert.equal(half.values.p0.rule,'导出矛盾')
assert.equal(half.ports['p0.1'].type,'P')
assert.equal(half.values.p0.type,'False')
assert.equal(negationArrow('P → False'),'P → ⊥')
assert.equal(negationArrow('(P → False) → False'),'¬P → ⊥')
assert.equal(negationArrow('(P → Q) → False'),'(P → Q) → ⊥')
assert.equal(negationArrow('P → Q → False'),'')
assert.equal(negationArrow('∀ x : A, P x → False'),'')
const oldNegation={done:[lessons.indexOf(negation)],taskDone:[negation.id]}
resumeTasks(oldNegation,lessons)
assert.equal(oldNegation.done.length,1)
assert(negation.tasks.every(t=>oldNegation.taskDone.includes(taskKey(negation,t))))

// A reflexive equality can replace one or more occurrences without altering the result.
{
  const t=targetCase('5-3')
  const task={...t,given:[...t.given,{term:'k',type:'y = y'}],goals:['y = y']}
  const board=puzzle(['refl','subst'],{'p0.0':'s1','p1.0':'p0','p1.1':'s3','t0.0':'p1'})
  for(const [positions,body] of [[[0],'w = y'],[[1],'y = w'],[[0,1],'w = w']]){
    board.nodes[1].positions=positions
    const r=infer(board,task)
    assert(r.pass)
    assert(r.code.includes('fun w _ => '+body+')'))
  }
  board.nodes[1].positions=[2]
  assert(!infer(board,task).pass)
  const constant=puzzle(['subst'],{'p0.0':'s2','p0.1':'s3','t0.0':'p0'})
  assert(infer(constant,task).pass)
}

// Membership in the intersection entails membership in the first set.
{
  const c=targetCase('7-2'),board=reference('7-2')
  assert.equal(c.goals[0],'∀ x : A, S x ∧ T x → S x')
  assert(assess(board,c).pass)
  const wrong=structuredClone(board)
  wrong.nodes.find(node=>node.kind==='left').kind='right'
  assert(!assess(wrong,c).pass)
}

// Keep the intermediate function as a second output in the curried application exercise.
{
  const t=atNumber('2-2').tasks[1],board=reference('2-2',1)
  assert.deepEqual(targetCase('2-2').goals,['C'])
  assert.deepEqual(targetCase('2-2',1).goals,['C','B → C'])
  assert.equal(board.links['t1.0'],board.links['p1.0'])
  const old=structuredClone(board)
  delete old.links['t1.0']
  for(const c of t.cases)assert(!assess(old,c).pass)
  const slot={reference:true,board:old}
  restoreBoard(slot,t)
  assert.deepEqual(slot.board,board)
  const mine={board:old}
  restoreBoard(mine,t)
  assert.deepEqual(mine.board,old)
}

// Independent choices, both inference paths, and a proof passed as an argument.
for(const c of atNumber('1-4').tasks[1].cases){
  for(const n of ['s1','s4'])for(const h of ['s0','s3']){
    const report=assess(puzzle([],{'t0.0':n,'t1.0':h}),c)
    assert(report.pass)
    const rows=compareTerms(atNumber('1-4').tasks[1].config,c,report)
    assert(rows.every(r=>r.other&&r.term!==r.other))
  }
  assert(!assess(puzzle([],{'t0.0':'s1','t1.0':'s2'}),c).pass)
}
const routes=atNumber('2-1').tasks[2]
for(const c of routes.cases){
  for(const board of [routes.config.referenceAnswer,routes.config.alternativeAnswer]){
    const report=assess(board,c)
    assert(report.pass)
    const [row]=compareTerms(routes.config,c,report)
    assert.deepEqual(new Set([row.term,row.other]),new Set(['f a','g b']))
    const crossed=structuredClone(board)
    crossed.links['p0.1']=board.links['p0.1']==='s2'?'s1':'s2'
    assert(!assess(crossed,c).pass)
  }
}
// The same projection can be swapped freely in a proof. For data the
// signature still matches but the specified result changes.
const [,projections,selectSecond]=atNumber('2-5').tasks
for(const board of [projections.config.referenceAnswer,projections.config.alternativeAnswer]){
  const c=projections.cases[0],report=assess(board,c)
  assert(report.pass)
  const [row]=compareTerms(projections.config,c,report)
  assert.notEqual(row.term,row.other)
}
for(const c of selectSecond.cases){
  const wrong=assess(selectSecond.start,c)
  assert(!wrong.pass)
  assert.match(wrong.first.msg,/类型正确.*2、5.*应得到 5.*实际得到 2/)
  assert(assess(projections.config.alternativeAnswer,c).pass)
}
for(const [id,a,b] of [['s3-2-factor',3,7],['s7-2-basel',0,1]]){
  const t=lessons.find(l=>l.id===id).tasks[0],c=t.cases[0]
  const [row]=compareTerms(t.config,c,assess(t.config.referenceAnswer,c))
  assert.deepEqual([row.term,row.other],[a,b].map(x=>'⟨'+x+'，检验('+x+')⟩'))
}
const consume=atNumber('2-7').tasks[1]
for(const c of consume.cases){
  assert(!assess(consume.start,c).pass)
  const leaked=structuredClone(consume.config.referenceAnswer)
  leaked.links['p3.1']='p1'
  assert(!assess(leaked,c).pass)
}

// A supplied x must not be captured by the remaining binder in ∀ y, ∀ x, R x y.
{
  const c=atNumber('4-3').tasks[1].cases[0],t=reference('4-3',1)
  const crossed=structuredClone(t)
  crossed.links['p3.1']='l0'
  crossed.links['p2.1']='l1'
  assert(assess(t,c).pass)
  assert(!assess(crossed,c).pass)
  const instance=puzzle(['app'],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})
  const ctx={context:'(A : Type) (R : A → A → Prop)',given:[
    {term:'h',type:'∀ y : A, ∀ x : A, R x y'},{term:'x',type:'A'}
  ]}
  assert(assess(instance,{...ctx,goals:['∀ z : A, R z x']}).pass)
  assert(!assess(instance,{...ctx,goals:['∀ z : A, R z z']}).pass)
}

// In a partially applied ∀ b, H b → ∃ x, R x b, another wire can later force
// b to a local named x. The inner existential must not capture that local.
{
  const t=lessons.find(l=>l.id==='s4-8-radicals').tasks[3]
  const partial=structuredClone(t.config.referenceAnswer)
  delete partial.links['p5.1']
  const result=assess(partial,t.cases[0])
  assert(!result.pass)
  assert.deepEqual(result.conflicts,{})
  const outer=result.values.l1.term,inner=result.values.l7.term
  assert.notEqual(outer,inner)
  assert(result.values.l8.type.includes('Polynomial.aeval '+inner+' (Q.quintic '+outer+')'))
}
