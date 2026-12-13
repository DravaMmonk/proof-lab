import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {course,findEntries,parts,componentLabels,inventory,compile} from './dist/lessons.js'
import {validate,infer} from './dist/proof.js'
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
extra.config.series={id:2,title:'Another series'}
assert.equal(findEntries([...lessons,extra],'').groups.length,all.groups.length+1)
console.log('Checked 16 viewport cases, '+lessons.length+' levels, '+cases+' examples, '+pages+' introduction pages and glossary search.')

// The exported circuit must solve every case without changing the wiring.
for(const level of lessons)for(const lesson of level.tasks){
  const board=lesson.config.referenceAnswer
  assert(validate(board,lesson),lesson.id)
  for(const [i,task] of lesson.cases.entries()){
    assert(infer(board,task).pass,lesson.id+' case '+(i+1))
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
assert.deepEqual(knownAt(0,3),knownAt(3,3))
assert(knownAt(0,6).find(e=>e.kind==='bind').reason)
assert(knownAt(8,8).some(e=>e.kind==='bind2'&&!e.reason))
assert.equal(knownAt(0,23).length,Object.keys(parts).length)
for(const [i,l] of lessons.entries()){
  const available=knownAt(i,i).filter(e=>!e.reason).map(e=>e.kind)
  assert(l.tray.every(k=>available.includes(k)),l.id)
  assert.equal(l.restriction,'')
  for(const {kind,reason} of knownAt(i,23)){
    if(reason)continue
    const count=componentLabels([{kind,id:'p0'}],l.cases[0]).size
    assert.equal(count,1)
    const b={nodes:[{kind,id:'p0'}],links:{'p0.0':'s0','p0.1':'s0'},uid:1,pos:{}}
    if(parts[kind]?.[3].length!==2)delete b.links['p0.1']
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
  assert.equal(batch.length,choice.endsWith('Chapter')?6:choice==='unlockAll'?25:24)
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
      assert(l.cases.every(t=>infer(answer,t).pass))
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
assert.equal(infer(wiring,q).values.p0.type,'?P ∨ Q')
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
assert.equal(infer(wiring,{...q,goals:['(P ∨ Q) ∧ (R ∨ B)']}).values.p0.type,'?P ∨ Q')
const app=structuredClone(left.config.referenceAnswer)
delete app.links['t0.0']
assert.equal(infer(app,left.cases[0]).values.p0.type,'P ∨ Q')
delete app.links['p1.1']
assert.equal(infer(app,left.cases[0]).values.p0.type,'P ∨ ?Q')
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
