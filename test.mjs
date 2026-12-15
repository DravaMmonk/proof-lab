import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {playableTask,course,findEntries,parts,componentLabels,inventory,compile} from './dist/lessons.js'
import {validate,infer,assess} from './dist/proof.js'
import {proofPath,formatLean} from './dist/proof-summary.js'
import {layoutFor} from './dist/viewport.js'
import {picture,partArt} from './dist/art.js'

for(const [width,height,layout,short] of [
  [390,844,'phone'], [390,640,'phone'], [390,639,'larger'], [389,844,'larger'],
  [375,812,'larger'], [812,375,'larger'], [844,390,'rotate'], [844,320,'rotate',390],
  [744,1133,'phone'], [1024,768,'rotate'], [1132,744,'rotate'], [1133,744,'desk'],
  [1133,600,'desk'], [1133,599,'rotate'], [1280,720,'desk'], [1920,1080,'desk']
])assert.equal(layoutFor(width,height,short),layout,width+' × '+height)

const read=f=>JSON.parse(readFileSync(new URL('./dist/levels/'+f,import.meta.url)))
const {lessons,chapters}=course(read('index.json').map(read))
let pages=0,cases=0
for(const level of lessons)for(const lesson of level.tasks){
  assert(validate(lesson.start,lesson),lesson.id)
  for(const task of lesson.cases){
    assert.equal(infer(lesson.start,task).results.length,task.goals.length)
    cases++
  }
  const {introPages=[],introFigure,encyclopedia}=lesson.config
  pages+=introPages.length+1
  for(const page of introPages)assert(page.title&&page.formula&&page.body&&page.caption)
  for(const {icon} of [...introPages,...introFigure.items]){
    const svg=Object.hasOwn(parts,icon)?partArt(parts[icon]):picture(icon)
    assert(!svg.includes('undefined'),lesson.id+' '+icon)
  }
  assert(findEntries(lessons,encyclopedia.title).total)
}
const all=findEntries(lessons,' ')
assert.equal(all.total,lessons.length)
assert.equal(all.groups.flatMap(s=>s.chapters).length,chapters.length)
assert.equal(findEntries(lessons,'eQ. syMm').groups[0].chapters[0].entries[0].id,'04-04')
assert.equal(findEntries(lessons,'A -> B').total,findEntries(lessons,'A → B').total)
assert(findEntries(lessons,'见证').total)
assert.equal(findEntries(lessons,'无匹配的词条').total,0)
const extra=structuredClone(lessons[0])
extra.config.series={id:3,title:'Another series'}
assert.equal(findEntries([...lessons,extra],'').groups.length,all.groups.length+1)
console.log('Checked 16 viewport cases, '+lessons.length+' levels, '+cases+' examples, '+pages+' introduction pages and glossary search.')

// The exported circuit must solve every case without changing the wiring.
for(const level of lessons)for(const lesson of level.tasks){
  const board=lesson.config.referenceAnswer
  assert(validate(board,lesson),lesson.id)
  for(const [i,task] of lesson.cases.entries()){
    assert(assess(board,task).pass,lesson.id+' case '+(i+1))
  }
}
const repeated=['app','left','app','app'].map((kind,i)=>({id:'p'+i,kind}))
const names=nodes=>nodes.map(n=>componentLabels(nodes,lessons[0].cases[0]).get(n.id))
assert.deepEqual(names(repeated),['函数应用 1','取左','函数应用 2','函数应用 3'])
assert.deepEqual(names(repeated.slice(1)),['取左','函数应用 1','函数应用 2'])
assert.deepEqual(names(repeated.slice(0,2)),['函数应用','取左'])
console.log('Shared circuits passed every case. Duplicate naming and deletion passed.')

const knownAt=(level,last)=>inventory(lessons,lessons[level],i=>i<=last)
assert.deepEqual(knownAt(0,0),[])
assert.deepEqual(knownAt(3,3),[{kind:'app',reason:''}])
assert.deepEqual(knownAt(0,3),[])
assert.equal(knownAt(9,24).find(e=>e.kind==='bind').reason,'')
assert(knownAt(8,8).some(e=>e.kind==='bind'&&!e.reason))
assert.equal(inventory(lessons,playableTask(lessons.at(-1),lessons.map((_,i)=>i))).length,Object.keys(parts).length)
for(const [i,l] of lessons.entries()){
  const available=knownAt(i,i).filter(e=>!e.reason).map(e=>e.kind)
  assert(l.tray.every(k=>available.includes(k)),l.id)
  if(l.id!=='08-equivalence')assert.equal(l.restriction,'')
  for(const {kind,reason} of knownAt(i,23)){
    if(reason)continue
    const count=componentLabels([{kind,id:'p0'}],l.cases[0]).size
    assert.equal(count,1)
    const b={nodes:[{kind,id:'p0'}],links:{'p0.0':'s0','p0.1':'s0'},uid:1,pos:{}}
    if(!parts[kind][3].length)b.links={}
    if(parts[kind]?.[3].length!==2)delete b.links['p0.1']
    if(!l.cases[0].given.length)b.links={}
    assert(validate(b,l),l.id+' '+kind)
    for(const task of l.cases)assert.doesNotThrow(()=>infer(b,task))
  }
}
const limited=compile({...lessons[4].tasks[0].config,version:1,components:{recommended:['app','left'],only:['app','left'],disabled:['left']}})
assert.deepEqual(limited.tools,['app'])
assert(limited.restriction.includes('仅可使用')&&limited.restriction.includes('禁用取左'))
assert(inventory(lessons,limited,()=>true).find(e=>e.kind==='left').reason)
assert(!validate({nodes:[{kind:'left',id:'p0'}],links:{},uid:1,pos:{}},limited))
console.log('Catalog progression, earlier levels, local bindings, restrictions and cross-level placement passed.')

import {taskKey,taskStatus,resumeTasks,recordTask,applyProgress,targets,actions} from './dist/progress.js'
const current=lessons[7]
const player=()=>({developer:true,open:false,done:[],grants:[],sets:{[current.id]:{index:0,saves:[{name:'方案 1',board:structuredClone(current.start)}]}}})
assert.throws(()=>applyProgress({...player(),developer:false},lessons,current,'unlockAll'))
const other=structuredClone(lessons[0])
other.config.series={id:2,title:'另一系列'}
other.id='05-01'
const expanded=[...lessons,other]
for(const [choice] of actions){
  const state=player(),batch=targets(expanded,current,choice)
  assert.equal(batch.length,choice.endsWith('Chapter')?7:choice==='unlockAll'?expanded.length:lessons.filter(l=>l.config.series.id===1).length)
  applyProgress(state,expanded,current,choice)
  applyProgress(state,expanded,current,choice)
  assert.equal(state.open,choice==='unlockAll')
  assert.deepEqual(state.sets[current.id].saves[0].board,current.start)
  if(choice.startsWith('finish')){
    assert.equal(state.done.length,batch.length)
    assert.equal(state.sets[current.id].saves.length,2)
    for(const level of batch)for(const l of level.tasks){
      const group=state.sets[taskKey(level,l)],answer=group.saves[group.index].board
      assert.deepEqual(answer,l.config.referenceAnswer)
      assert.notEqual(answer,l.config.referenceAnswer)
      assert(l.cases.every(t=>assess(answer,t).pass))
    }
  }else{
    assert.equal(state.done.length,0)
    assert.equal(state.sets[current.id].saves.length,1)
    if(!state.open)assert.deepEqual(state.grants,batch.map(l=>l.id))
  }
}
const broken=structuredClone(lessons),state=player()
broken.find(l=>l.id==="03-04").tasks[1].config.referenceAnswer.links={}
assert.throws(()=>applyProgress(state,broken,current,'finishSeries'))
assert.deepEqual(state,player())
console.log('All five developer actions, gating, saved answers and failure handling passed.')

import {aboutGesture} from './dist/progress.js'
for(const count of [0,1,4,5,6,7,10]){
  const seq=aboutGesture()
  for(let i=1;i<=count;i++)seq.tap(i*100)
  assert.equal(seq.close(count*100+100),count===5)
}
for(const delay of [0,2999,3000,3001,5000]){
  const seq=aboutGesture()
  for(let i=1;i<=5;i++)seq.tap(i*200)
  assert.equal(seq.close(1000+delay),delay<=3000)
}
const interrupted=aboutGesture()
for(let i=0;i<5;i++)interrupted.tap(i*100)
interrupted.interrupt()
assert(!interrupted.close(500))
const paused=aboutGesture()
for(const time of [0,100,200,1800,1900])paused.tap(time)
assert(!paused.close(2000))
console.log('About gesture count, timeout boundary and interrupted runs passed.')

const level=lessons.find(l=>l.id==='03-04'),idx=lessons.indexOf(level)
const [right,left]=level.tasks
const wiring=structuredClone(right.config.referenceAnswer)
const q=right.cases[0]
delete wiring.links['t0.0']
assert.equal(infer(wiring,q).values.p0.type,'?P₁ ∨ Q')
wiring.links['t0.0']='p0'
assert.equal(infer(wiring,q).values.p0.type,'P ∨ Q')
assert.equal(infer(wiring,{...q,goals:['False ∨ Q']}).values.p0.type,'False ∨ Q')
assert(!infer(wiring,{...q,goals:['P ∨ R']}).pass)
wiring.links['t1.0']='p0'
assert(!infer(wiring,{...q,goals:['P ∨ Q','R ∨ Q']}).pass)
assert(infer(wiring,{...q,goals:['P ∨ Q','P ∨ Q']}).pass)
wiring.nodes.push({kind:'inr',id:'p1'})
Object.assign(wiring.links,{'p1.0':'s0','t1.0':'p1'})
assert(infer(wiring,{...q,goals:['P ∨ Q','R ∨ Q']}).pass)
wiring.nodes.push({kind:'pair',id:'p2'})
wiring.links={'p1.0':'s0','p0.0':'s0','p2.0':'p0','p2.1':'p1','t0.0':'p2'}
const compound=infer(wiring,{...q,goals:['(P ∨ Q) ∧ (R ∨ Q)']})
assert(compound.pass)
assert.equal(compound.values.p2.type,'(P ∨ Q) ∧ (R ∨ Q)')
assert.equal(infer(wiring,{...q,goals:['(P ∨ Q) ∧ (R ∨ B)']}).values.p0.type,'?P₁ ∨ Q')
const app=structuredClone(left.config.referenceAnswer)
delete app.links['t0.0']
assert.equal(infer(app,left.cases[0]).values.p0.type,'P ∨ Q')
delete app.links['p1.1']
assert.equal(infer(app,left.cases[0]).values.p0.type,'P ∨ ?P₂')
const old={done:[idx]}
resumeTasks(old,lessons)
assert.deepEqual(old.done,[])
assert(old.retained.includes(lessons[idx+1].id))
assert.equal(taskStatus(old,level,0,true),'done')
assert.equal(taskStatus(old,level,1,true),'ready')
const fresh={done:[]}
resumeTasks(fresh,lessons)
assert.equal(taskStatus(fresh,level,1,true),'locked')
recordTask(fresh,level,idx,right)
assert.deepEqual(fresh.done,[])
recordTask(fresh,level,idx,left)
assert.deepEqual(fresh.done,[idx])
console.log('Metavariable inference, rollback, fan-out, task progress and save migration passed.')
for(const choice of ['unlockChapter','unlockSeries','unlockAll']){
  const s=player()
  resumeTasks(s,lessons)
  applyProgress(s,lessons,level,choice)
  assert.equal(taskStatus(s,level,1,true),'ready')
  assert.equal(s.taskDone.length,0)
  s.developer=false
  assert.equal(taskStatus(s,level,1,true),'locked')
}

import {resetProgress} from './dist/progress.js'
const optional=structuredClone(level.config)
delete optional.tasks[0].outro
assert.equal(compile(optional).tasks[0].outro,'')
for(const choice of ['unlockChapter','unlockSeries','unlockAll']){
  const state=player()
  resumeTasks(state,lessons)
  state.sets[level.id]={saves:[{name:'草稿',board:structuredClone(right.start)},{name:'我的拼装',board:structuredClone(wiring)}],index:1}
  const before=structuredClone(state.sets)
  applyProgress(state,lessons,level,choice)
  assert.deepEqual(state.sets,before)
  assert.deepEqual(state.taskDone,[])
  applyProgress(state,lessons,level,'finishChapter')
  for(const t of level.tasks){
    const g=state.sets[taskKey(level,t)]
    assert(g.saves[g.index].reference)
  }
  resetProgress(state,lessons)
  assert.equal(state.sets[level.id].index,1)
  const clean=structuredClone(state.sets)
  applyProgress(state,lessons,level,choice)
  assert.deepEqual(state.sets,clean)
  for(const t of level.tasks){
    const g=state.sets[taskKey(level,t)]
    assert(!g.saves[g.index].reference)
    assert(g.saves.some(s=>s.reference))
  }
}
console.log('Optional conclusions and unlock-only preservation before and after reset passed.')

import {escapesScope} from './dist/proof.js'
import {migrateCircuit,restoreBoard} from './dist/progress.js'
const atNumber=n=>lessons.find(l=>l.number===n)
const puzzle=(kinds,links={})=>({nodes:kinds.map((kind,i)=>({id:'p'+i,kind})),uid:kinds.length,links,pos:{}})
assert.deepEqual(atNumber('1-6').features,{})
const early={abstraction:true,named:true}
assert.deepEqual(atNumber('2-1').features,early)
assert.deepEqual(atNumber('3-2').features,early)
assert.deepEqual(atNumber('3-7').features,{...early,backward:true,metas:true})
assert.deepEqual(atNumber('3-3').features,{...early,backward:true})
assert.deepEqual(atNumber('4-3').features,{...early,metas:true,backward:true,scope:true})
assert(!validate(puzzle(['pair']),atNumber('1-4')))
assert(validate(puzzle(['bind']),atNumber('2-1')))
assert(!validate(puzzle(['bind0']),atNumber('2-1')))
assert(!validate(puzzle(['refl']),atNumber('3-3')))
assert(!validate(puzzle(['trans']),atNumber('4-4')))
assert.throws(()=>course([{...lessons[0].config,requires:['no-such-level']}]))
const branch=course([lessons[0].config,{...atNumber('1-4').config,requires:['01-01']},{...atNumber('3-1').config,requires:['01-01']}])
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
let r=infer(deep,back.tasks[1].cases[0])
assert(!r.pass)
assert.deepEqual(Object.values(r.ports).map(p=>p.type),['P','Q ∧ R','Q','R'])
assert.equal(infer(deep,back.tasks[1].cases[1]).ports['p1.1'].type,'C')
delete deep.links['t0.0']
assert(infer(deep,back.tasks[1].cases[0]).ports['p1.1'].type.startsWith('?'))
const backwardApp=puzzle(['app'],{'t0.0':'p0','p0.1':'s1'})
r=infer(backwardApp,atNumber('1-4').cases[0])
assert.equal(r.ports['p0.0'].type,'A → B')
assert(!r.pass)
const trans=puzzle(['trans'],{'t0.0':'p0'})
r=infer(trans,atNumber('5-5').cases[0])
assert.equal(r.ports['p0.0'].type.split(' = ')[1],r.ports['p0.1'].type.split(' = ')[0])
trans.links['p0.0']='s0'
assert.equal(infer(trans,atNumber('5-5').cases[0]).ports['p0.1'].type,'y = z')
const [explore,scoped]=atNumber('4-3').tasks,sc=scoped.cases[0]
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
restoreBoard(legacy,atNumber('1-4'))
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
for(const [i,c] of explore.cases.entries()){
  const partial=explore.config.referenceAnswer
  const result=assess(partial,c)
  assert(result.pass)
  assert.deepEqual(result.judgments,[i?'x : Bool ⊢ x = x':'x : Nat ⊢ x = x'])
  assert(!infer(partial,c).pass)
  assert(!assess(explore.start,c).pass)
  assert(!assess(puzzle(['bind']),c).pass)
  assert(!assess(puzzle(['app'],{'t0.0':'p0'}),c).pass)
  assert(!assess(scoped.start,scoped.cases[i]).pass)
  assert(assess(scoped.config.referenceAnswer,scoped.cases[i]).pass)
}
const previousProof={done:[lessons.indexOf(atNumber('4-3'))]}
resumeTasks(previousProof,lessons)
assert.equal(previousProof.done.length,1)
assert(previousProof.taskDone.includes('04-03@scope'))
assert(previousProof.taskDone.includes('04-03'))
console.log('Subgoal exercises and full proof checks remain independent.')

import {canEnter} from './dist/progress.js'
import {derived} from './dist/lessons.js'
const pathState=player()
pathState.developer=false
resumeTasks(pathState,lessons)
const library=new Set()
for(const [i,l] of lessons.entries()){
  assert(canEnter(pathState,lessons,i))
  for(const t of l.tasks){
    assert.deepEqual(new Set(playableTask(t,pathState.done).tools.filter(k=>derived.includes(k))),new Set([...library].filter(k=>!t.config.components.disabled?.includes(k))),l.number)
    for(const k of l.rewards)assert(!validate(puzzle([k]),t))
    if(lessons[i+1]?.requires.includes(i))assert(!canEnter(pathState,lessons,i+1))
    recordTask(pathState,l,i,t,t.config.referenceAnswer)
  }
  l.rewards.forEach(k=>library.add(k))
}
assert.deepEqual(library,new Set(derived))
assert(!atNumber('4-3').tasks[0].known.includes('refl'))
assert(!atNumber('4-3').tasks[0].tools.includes('refl'))
const oldSave=structuredClone(pathState)
oldSave.done=oldSave.done.filter(i=>lessons[i].id!=='03-project')
assert(!canEnter(oldSave,lessons,lessons.length-1))
assert(canEnter(oldSave,lessons,lessons.indexOf(atNumber('3-4'))))
assert.throws(()=>course([{...lessons[0].config,tasks:[{...lessons[0].config.tasks[0],components:{unlock:['symm']}}]}]))
const targetCase=n=>atNumber(n).cases[0],reference=n=>atNumber(n).tasks[0].config.referenceAnswer
for(const [num,invalid] of [['5-1','S y'],['5-2','y = z'],['5-4','z = x'],['5-6','g x = f y'],['5-7','f z = f x']]){
  const c=targetCase(num)
  assert(!infer(reference(num),{...c,goals:[invalid]}).pass,num)
}
const before=structuredClone(reference('5-2'))
delete before.links['p1.1']
assert.equal(infer(before,targetCase('5-2')).ports['p1.1'].type,'x = x')
assert(!infer(puzzle(['subst'],{'p0.0':'s1','p0.1':'s0','t0.0':'p0'}),targetCase('5-1')).pass)
const direct=structuredClone(reference('3-4'))
direct.links['t0.0']='l1'
assert(!infer(direct,targetCase('3-4')).pass)
assert(infer(puzzle(['andSwap'],{'p0.0':'s0','t0.0':'p0'}),{...targetCase('3-5'),goals:['Q ∧ P']}).pass)
assert.equal(Object.keys(pathState.proofs).length,derived.length)
resetProgress(pathState,lessons)
assert.deepEqual(pathState.proofs,{})
console.log('Proof rewards, prior saves, rule provenance, projection scope and substitution direction passed.')
const primitive=structuredClone(reference('5-1'))
delete primitive.links['t0.0']
assert.equal(infer(primitive,targetCase('5-1')).values.p0.type,'P y')
const wrongDomain=structuredClone(targetCase('5-7'))
wrongDomain.given[0].type='Bool → B'
assert(!infer(reference('5-7'),wrongDomain).pass)

for(const l of lessons)for(const t of l.tasks){
  assert(!t.tools.some(k=>/^bind\d+$/.test(k)))
  assert(t.cases.every(c=>c.given.every(v=>!v.local)))
}
const identity=atNumber('2-1'),blank=infer(identity.start,identity.cases[0])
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
const migratedConstant=migrateCircuit(oldConstant,atNumber('2-2'))
assert.deepEqual(migratedConstant.pos.phone,{l0:[17,0],s0:[26,2]})
assert.deepEqual(migrateCircuit(migratedConstant,atNumber('2-2')),migratedConstant)
assert(atNumber('2-2').cases.every(c=>infer(migratedConstant,c).pass))
const oldProjection=puzzle(['bind2','bind1','split'],{'p0.0':'s1','p1.0':'p0','p2.0':'s0','p2.1':'p1','t0.0':'p2'})
assert.deepEqual(migrateCircuit(oldProjection,atNumber('3-4')),reference('3-4'))
console.log('Early abstraction, typed locals, constant inputs and nested projections passed.')

assert.equal(targetCase('1-2').goals[2],'Type 1')
assert.equal(infer(reference('2-1'),targetCase('2-1')).locals.l0.role,'parameter')
assert.equal(infer(reference('2-5'),targetCase('2-5')).locals.l2.role,'assumption')
assert.equal(infer(reference('2-5'),targetCase('2-5')).locals.l2.name,'h')
assert.equal(infer(reference('2-3'),targetCase('2-3')).values.p0.rule,'应用条件')
assert.equal(infer(reference('4-1'),targetCase('4-1')).values.p0.rule,'代入特例')
assert.equal(infer(reference('4-3'),targetCase('4-3')).locals.l0.role,'arbitrary')
for(const [num,correct] of [['5-2',0],['5-6',1]]){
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
  const b=structuredClone(reference('5-2'))
  b.nodes[1].positions=positions
  assert(!validate(b,atNumber('5-2')))
}
console.log('Contextual reasoning labels, Type 1 and explicit substitution sites passed.')

import {nextMain} from './dist/progress.js'
const mainPlayer={...player(),developer:false,taskDone:[]}
const challenges=lessons.filter(l=>l.optional)
assert.deepEqual(challenges.map(l=>l.id),['02-06','03-03','03-06','03-morgan','03-mirror','04-06','04-dependent','04-carry','05-chain','05-counter','05-places','06-embed','07-invariant','08-equivalence','08-morgan','09-chain','s2-1-gap','s2-2-addEq','s2-2-mulEq','s2-2-frame','s2-2-div','s2-3-strict','s2-4-square','s2-5-unique'])
const swap=lessons.indexOf(atNumber('3-6'))
const route=atNumber('3-8')
const alternate=puzzle(['andSwap','left','inl'],{'p0.0':'s0','p1.0':'p0','p2.0':'p1','t0.0':'p2'})
const granted=player()
applyProgress(granted,lessons,current,'unlockAll')
assert(!validate(alternate,playableTask(route,granted.done)))
const bonusKinds=challenges.flatMap(l=>l.rewards)
let previous=-1
for(const [i,l] of lessons.entries()){
  if(l.optional)continue
  assert.equal(nextMain(mainPlayer,lessons,previous),i)
  for(const t of l.tasks){
    const active=playableTask(t,mainPlayer.done)
    assert(!active.tools.some(k=>bonusKinds.includes(k)))
    assert(validate(t.config.referenceAnswer,active))
    assert(t.cases.every(c=>assess(t.config.referenceAnswer,c).pass))
    recordTask(mainPlayer,l,i,t,t.config.referenceAnswer)
  }
  if(l.id==='03-02'){
    assert(canEnter(mainPlayer,lessons,swap))
    assert(canEnter(mainPlayer,lessons,lessons.indexOf(atNumber('3-9'))))
    assert.equal(nextMain(mainPlayer,lessons,swap),lessons.indexOf(atNumber('3-7')))
  }
  previous=i
}
assert.equal(mainPlayer.done.length,lessons.length-challenges.length)
assert.equal(nextMain(mainPlayer,lessons),-1)
assert(!validate(alternate,playableTask(route,mainPlayer.done)))
const reward=lessons[swap]
recordTask(mainPlayer,reward,swap,reward.tasks[0],reward.tasks[0].config.referenceAnswer)
assert(!playableTask(reward,mainPlayer.done).tools.includes('andSwap'))
assert(!playableTask(atNumber('3-5'),mainPlayer.done).tools.includes('andSwap'))
const active=playableTask(route,mainPlayer.done)
assert(inventory(lessons,active).some(e=>e.kind==='andSwap'&&!e.reason))
for(const b of [alternate,route.tasks[0].config.referenceAnswer]){
  assert(validate(b,active))
  assert(active.cases.every(c=>assess(b,c).pass))
}
const invalidCourse=lessons.map(l=>l.config)
invalidCourse[swap+1]={...invalidCourse[swap+1],requires:[reward.id]}
assert.throws(()=>course(invalidCourse),/主线不能依赖挑战关/)
console.log('All main levels cleared without challenges. Both proofs passed all 3-8 cases. Grant and reward boundaries passed.')

import {readArchive,loadPlayer,writePlayer,archiveKey} from './dist/profiles.js'
const memory=new Map()
const storage={getItem:k=>memory.get(k)??null,setItem:(k,v)=>memory.set(k,v),removeItem:k=>memory.delete(k)}
const legacyPlayer={...granted,mathFont:'mono',theme:'night',at:route.id,done:[reward.id],taskDone:[reward.id],taskAt:{[route.id]:'1'},proofs:{[reward.id]:reward.tasks[0].config.referenceAnswer}}
legacyPlayer.sets[route.id]={index:0,saves:[{name:'另一种解法',board:alternate}]}
memory.set('qed.terms.v2',JSON.stringify(legacyPlayer))
const beforeMigration=loadPlayer(readArchive(storage))
assert.throws(()=>writePlayer({...storage,setItem(){throw Error('quota')}},1,beforeMigration))
assert(memory.has('qed.terms.v2'))
let profiles=writePlayer(storage,1,beforeMigration,['create',null,'第二轮'])
assert(!memory.has('qed.terms.v2')&&memory.has(archiveKey))
const newPlayer=loadPlayer(readArchive(storage))
assert.equal(profiles.active,2)
assert.equal(newPlayer.mathFont,'mono')
assert(newPlayer.developer&&newPlayer.theme==='night'&&!newPlayer.open)
assert.deepEqual(newPlayer.done,[])
assert.deepEqual(newPlayer.sets,{})
assert(!newPlayer.proofs&&!newPlayer.taskAt&&!newPlayer.taskDone)
newPlayer.sets[route.id]={index:0,saves:[{name:'独立方案',board:route.start}]}
assert.throws(()=>writePlayer(storage,2,newPlayer,['rename',2,'档案 1']))
assert.throws(()=>writePlayer(storage,2,newPlayer,['delete',2]))
profiles=writePlayer(storage,2,newPlayer,['rename',2,'重玩'])
assert.equal(profiles.profiles[1].name,'重玩')
profiles=writePlayer(storage,2,newPlayer,['switch',1])
assert.deepEqual(loadPlayer(profiles),beforeMigration)
assert.deepEqual(loadPlayer(profiles,2),newPlayer)
profiles=writePlayer(storage,1,beforeMigration,['delete',2])
assert.throws(()=>writePlayer(storage,2,newPlayer))
assert.deepEqual(loadPlayer(readArchive(storage)),beforeMigration)
console.log('Profile migration, failed saves, independent boards, preferences, switching, rename and deletion passed.')

import {series as syllabus,pages as planPages,directory} from './dist/curriculum.js'
const sections=planPages(lessons)
assert.deepEqual(syllabus.map(s=>s.chapters.length),[9,6,7,8,8,7,5,9,5])
assert(syllabus.every(s=>s.chapters.every(c=>c.en&&c.title&&c.topics.length>=3)))
assert.equal(sections.length,27)
assert.equal(sections[10][1].match(/class="plan-step"/g).length,19)
assert.equal(sections[13][1].match(/<small>/g).length,11)
assert.equal(sections[1][1].match(/class="live"/g).length,9)
assert(sections[0][1].includes('64 个章节'))
assert(sections[9][1].includes('开放研究目标'))
assert(lessons.every(l=>sections[l.config.series.id][1].includes(l.number+' '+l.name)))
console.log('Curriculum: 9 series, 64 chapters, 19 milestones, 11 extensions and live lesson counts passed.')

assert.deepEqual(sections.slice(14,18).map(([name])=>name),['语言与教学','元件来源','自动化路线','00　证明工坊'])
assert.equal(sections[10][1].match(/<small>/g).length,19)
assert.equal(sections[16][1].match(/查看系列/g).length,9)
assert(sections[12][1].includes('跳过所有挑战'))
assert(sections[1][1].includes('存在消去')&&sections[1][1].includes('定义与定理'))
assert(sections[17][1].includes('不计入九个数学系列'))
const links=sections.flatMap(([,html])=>Array.from(html.matchAll(/data-page="(.*?)"/g),m=>m[1]))
assert(links.every(id=>id==='series'||sections[+id]||+id===sections.length))
assert(links.includes(String(sections.length)))

import {guideKeys,projection,reviewCount,syncReview} from './dist/design-guide.js'
const toc=directory(),ids=toc.flatMap(([,items])=>items)
assert.deepEqual([...ids].sort((a,b)=>a-b),sections.map((_,i)=>i).concat(sections.length))
assert.equal(sections[18][0],"证明结构与 Lean 接入")
assert(sections[18][1].includes("离线核对"))
const guides=sections.slice(19).map(([,body])=>body)
assert.equal(sections[ids[0]][0],'设计宣言')
assert.equal(toc[0][1].length,guides.length)
assert.equal(guideKeys.length,guides.length)
for(const body of guides)for(const [,key] of body.matchAll(/data-guide="(.*?)"/g))assert(guideKeys.includes(key))
assert(!guides.join('').includes('历史关卡'))
for(let rank=0;rank<4;rank++)assert(guides[1].includes('P'+rank))
assert.equal(guides.at(-1).match(/class="gd-field"/g).length,9)
assert(projection(false).includes('结论　P')&&projection(true).includes('结论　Q'))
const checklistInputs=Array.from(guides.at(-1).matchAll(/data-check="(.*?)"/g),m=>({dataset:{check:m[1]}}))
const reviewOutput={},reviewRoot={querySelector:()=>reviewOutput,querySelectorAll:()=>checklistInputs}
const checkedItems=new Set(checklistInputs.map(i=>i.dataset.check))
assert.equal(checkedItems.size,reviewCount)
syncReview(reviewRoot,checkedItems)
assert(checklistInputs.every(x=>x.checked)&&reviewOutput.textContent.includes('试玩'))
checkedItems.delete('P0-2')
syncReview(reviewRoot,checkedItems)
assert(reviewOutput.textContent.includes('P0'))
console.log('Design guide, navigation, example, checklist and review priorities passed.')

const foundationsTask=id=>lessons.find(l=>l.id===id).tasks[0]
for(const [id,b] of [
  ['06-twice',puzzle([],{'t0.0':'s0'})],
  ['06-four',puzzle(['twice'],{'p0.0':'s0','t0.0':'p0'})],
  ['06-define',puzzle([],{'t0.0':'s0'})],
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
const fourth=puzzle(['bind','app','app','app','app'],{'t0.0':'p0','p0.0':'p4','p1.0':'s0','p2.0':'s0','p3.0':'s0','p4.0':'s0','p1.1':'l0','p2.1':'p1','p3.1':'p2','p4.1':'p3'})
assert(foundationsTask('06-four').cases.every(c=>assess(fourth,c).pass))
assert(!foundationsTask('08-equivalence').tools.includes('em'))
assert(!foundationsTask('08-equivalence').tools.includes('dne'))
for(const l of lessons)for(const t of l.tasks){
 if(l.config.series.id===1&&l.chapter.id<8)assert(!t.tools.includes('em')&&!t.tools.includes('dne'))
 assert(!assess(t.start,t.cases[0]).pass,l.id+' task '+t.taskId+' starts solved')
}
console.log('Behavior checks, alternative iteration, classical boundaries and starter states passed.')

import {checkGraph} from './dist/proof.js'
import {preview} from './dist/lean-preview.js'
import {proofPackage} from './dist/proof-package.js'
let replays=0,openExercises=0
for(const level of lessons)for(const t of level.tasks){
  const b=t.config.referenceAnswer
  const packet=JSON.parse(JSON.stringify(proofPackage(lessons,t,b)))
  assert(packet.policy.boardValid)
  assert.equal(packet.task,t.taskId)
  for(const {proof:ir,index,exercisePassed,judgments} of packet.cases){
    const c=t.cases[index],original=assess(b,c)
    assert(exercisePassed)
    assert.equal(ir.version,1)
    assert.equal(ir.verification.lean,'unchecked')
    assert.deepEqual(ir,original.ir)
    assert.deepEqual(infer({...b,pos:{},uid:9999},c).ir,ir)
    assert.equal(preview(ir).code,original.code)
    const {steps,given}=proofPath(original)
    assert(steps.length&&ir.goals.every(g=>steps.some(s=>s.id===g.root)))
    assert(given.every(g=>!g.local))
    steps.forEach(({title,text,refs},i)=>{
      assert(title&&text.length&&text.every(part=>typeof part==='string'||typeof part.math==='string'))
      assert(refs.every(n=>n>0&&n<=i))
    })
    const formatted=formatLean(original.code)
    assert(formatted.includes(':=\n  '))
    assert.equal(formatted.replace(/\s+/g,' '),original.code.replace(/\s+/g,' '))
    assert(!original.code.includes('undefined'))
    assert.deepEqual(checkGraph(ir).ir,ir)
    for(const n of ir.nodes){
      assert(n.args.every(k=>k===null||ir.facts[k]))
      if(n.binds)assert(!ir.facts[n.id].free.includes(n.binds))
    }
    for(const goal of ir.goals)assert(ir.types[goal.type])
    if(c.assessment==='subgoals'){
      assert(!ir.verification.local&&judgments.length&&ir.goals.every(g=>g.status==='open'))
      openExercises++
    }else assert(ir.verification.local)
    replays++
  }
}
assert.equal(replays,cases)
const unused={...reference('2-1'),nodes:[...reference('2-1').nodes,{id:'p99',kind:'em'}]}
const detached=infer(unused,targetCase('2-1')).ir
assert(!detached.rules.includes('em'))
assert(!proofPath(infer(unused,targetCase('2-1'))).steps.some(s=>s.id==='p99'))
const reversal=proofPath(assess(reference('3-6'),targetCase('3-6')))
assert.deepEqual(reversal.steps.map(s=>s.title),['引入假设','取右','取左','合取引入','引入蕴含'])
assert.deepEqual(reversal.steps.map(s=>s.refs),[[],[1],[1],[2,3],[1,4]])
assert.equal(proofPath(assess(reference('4-3'),targetCase('4-3'))).steps.at(-1).title,'写出子目标')
const forged=structuredClone(detached)
forged.goals[0].root=null
forged.verification.lean='verified'
const checkedAgain=checkGraph(forged)
assert(!checkedAgain.pass&&checkedAgain.ir.verification.lean==='unchecked')
assert.throws(()=>checkGraph({...detached,version:2}))
console.log('Proof graph round trips:',replays,'cases including',openExercises,'open exercises.')
let cuts=0
for(const l of lessons)for(const t of l.tasks)for(const c of t.cases){
  const b=t.config.referenceAnswer
  for(const key of Object.keys(b.links)){
    const partial=structuredClone(b)
    delete partial.links[key]
    const {ir,code}=infer(partial,c)
    assert.equal(preview(JSON.parse(JSON.stringify(ir))).code,code)
    assert.equal(formatLean(code).replace(/\s+/g,' '),code.replace(/\s+/g,' '))
    cuts++
  }
}
console.log('Partially disconnected graphs rendered:',cuts)

import {checkRelease} from './verification-inputs.mjs'
checkRelease()
const verified=JSON.parse(readFileSync('dist/verification.json'))
assert.equal(verified.levels,lessons.length)
assert.equal(verified.cases,cases)
assert.equal(verified.tasks,lessons.reduce((n,l)=>n+l.tasks.length,0))
assert.equal(verified.subgoals,openExercises)
assert.equal(verified.rows.length,cases)
assert.deepEqual(verified.rows.map(r=>[r.level,r.task,r.case]),lessons.flatMap(l=>l.tasks.flatMap(t=>t.cases.map((c,i)=>[l.id,t.taskId,i+1]))))
assert(verified.rows.every(r=>r.checks.length&&r.checks.every(k=>Array.isArray(verified.axioms[k]))))
assert.equal(verified.declarations,Object.keys(verified.axioms).length)
const arithmetic=lessons.filter(l=>l.config.series.id===2)
assert.equal(arithmetic.length,48)
assert.equal(arithmetic.filter(l=>l.optional).length,8)
assert.equal(chapters.length,15)
assert.equal(new Set(lessons.map(l=>l.number)).size,lessons.length)
assert(!lessons.filter(l=>l.config.series.id===1).some(l=>l.tools.some(k=>['succ','predNat','leChain','leAnti','strong'].includes(k))))
const dev2=player()
applyProgress(dev2,lessons,arithmetic[0],'unlockSeries')
assert.deepEqual(dev2.grants,arithmetic.map(l=>l.id))
assert.deepEqual(dev2.done,[])
assert.equal(Object.keys(dev2.sets).length,1)
applyProgress(dev2,lessons,arithmetic[0],'finishSeries')
assert.deepEqual(dev2.done.map(i=>lessons[i].id),arithmetic.map(l=>l.id))
for(const id of ['s2-2-count','s2-6-fix']){
  const c=lessons.find(l=>l.id===id).cases[0]
  const identity=puzzle(['bind'],{'p0.0':'l0','t0.0':'p0'})
  assert(assess(identity,{...c,behavior:null}).pass)
  assert(!assess(identity,c).pass)
}
const gate=lessons.find(l=>l.id==='s2-6-parity')
assert.deepEqual(gate.requires.map(i=>lessons[i].id),['s2-5-dense','s2-6-fix'])
console.log('Arithmetic paths, isolated progress, calculation laws and offline verification manifest passed.')

import {entries as personalEntries,insertSketch,obligations} from './dist/notebook.js'
{
 const journal={...player(),developer:false,taskDone:[],sets:{}}
 const src=atNumber('2-1'),n=lessons.indexOf(src),t=src.tasks[0],a=t.config.referenceAnswer
 recordTask(journal,src,n,t,a)
 journal.sets[taskKey(src,t)]={saves:[{name:'参考答案',reference:true,board:a}]}
 assert.equal(personalEntries(journal,lessons,n+1).length,0)
 recordTask(journal,src,n,t,a,'我的方案')
 assert.equal(personalEntries(journal,lessons,n-1).length,0)
 const e=personalEntries(journal,lessons,n+1)[0]
 assert.equal(e.check.code,assess(a,t.cases[0]).code)
 // Extra examples are for reference verification, not the player's saved proof.
 const other={...t.cases[0],goals:['False']}
 assert(!assess(a,other).pass)
 const proofCount=cases=>personalEntries(journal,[{...src,tasks:[{...t,cases}]}],0).length
 assert.equal(proofCount([t.cases[0],other]),1)
 assert.equal(proofCount([other,t.cases[0]]),0)
 const work={...puzzle([]),uid:10},dest=atNumber('2-2').tasks[0]
 assert(insertSketch(work,dest,e,n).reason)
 const copy=insertSketch(work,dest,e,n+1)
 assert(copy.next,copy.reason)
 assert.deepEqual(copy.next.links,{'p10.0':'l10'})
 assert.equal(work.nodes.length,0)
 const holes=(board,goal)=>obligations(infer(board,{given:[],context:'(P Q R : Prop)',goals:[goal]}))
 assert.deepEqual(holes(puzzle(['bind','bind'],{'t0.0':'p0','p0.0':'p1'}),'P → Q → P')[0].locals,['l0','l1'])
 const shared=puzzle(['pair','bind','bind','app'],{'t0.0':'p0','p0.0':'p1','p0.1':'p2','p1.0':'p3','p2.0':'p3'})
 assert.deepEqual(holes(shared,'(P → R) ∧ (Q → R)').map(h=>h.locals),[[],[]])
 for(const l of lessons)for(const t of l.tasks)for(const c of t.cases){
   const r=infer(t.start,c)
   for(const h of obligations(r)){
     assert(h.type,l.id)
     for(const k of h.locals)assert(r.values[k],l.id)
   }
 }
 const ix=id=>lessons.findIndex(l=>l.id==='s2-2-'+id)
 const frame=lessons[ix('frame')].tasks[0],alt=frame.config.alternativeAnswer
 assert(!validate(alt,playableTask(frame,[])))
 assert(validate(alt,playableTask(frame,[ix('addEq'),ix('mulEq')])))
 assert(frame.cases.every(c=>assess(alt,c).pass))
 console.log('Personal proof reuse, local scope, open goals and optional arithmetic routes passed.')
}
{
 const t=lessons.find(l=>l.id==='s2-2-pow').tasks[1]
 const old=puzzle(['trans','trans'],{'p0.0':'s0','p1.0':'s1','p1.1':'s2','p0.1':'p1','t0.0':'p0'})
 const save={reference:true,board:{nodes:old.nodes,links:old.links,uid:2,pos:{}}}
 restoreBoard(save,t)
 assert.deepEqual(save.board,t.config.referenceAnswer)
 assert.deepEqual(save.legacyBoard,old)
}

// The first case alone suffices to determine all three connections.
for(const [number,mode] of [['1-2','judgment'],['1-3','match']]){
  const l=atNumber(number)
  assert.equal(l.presentation.mode,mode)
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

import {flowLayout} from './dist/flow.js'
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
      const pos=flowLayout(cards,ref.links,phone,width,-292)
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
