import {lessons,atNumber,puzzle,current,player} from './helpers/course.mjs'
import assert from 'node:assert/strict'
import {applyProgress,actions,targets,restoreLevelIds,taskKey,aboutGesture,resumeTasks,taskStatus,recordTask,resetProgress,canEnter,nextUnfinished} from '../dist/course/progress.js'
import {course,compile,playableTask,inventory} from '../dist/course/lessons.js'
import {assess,infer,validate} from '../dist/core/proof.js'
import {derived as allDerived} from '../dist/core/components.js'
import {ops} from '../dist/core/workshop/operators.js'
const derived=allDerived.filter(k=>!ops[k])
import {loadPlayer,readArchive,writePlayer,archiveKey} from '../dist/course/profiles.js'
import {entries as personalEntries,insertSketch} from '../dist/ui/notebook.js'

assert.throws(()=>applyProgress({...player(),developer:false},lessons,current,'unlockAll'))
const other=structuredClone(lessons[0])
other.config.series={id:2,title:'另一系列'}
other.id='05-01'
const expanded=[...lessons,other]
for(const [choice] of actions){
  const state=player(),batch=targets(expanded,current,choice)
  if(choice==='finishLevel')assert.deepEqual(batch,[current])
  else assert.equal(batch.length,choice.endsWith('Chapter')?9:choice==='unlockAll'?expanded.length:lessons.filter(l=>l.config.series.id===1).length)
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
console.log('All developer actions, gating, saved answers and failure handling passed.')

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
{
  const state=player(),previous=structuredClone(state.sets)
  assert.equal(applyProgress(state,lessons,level,'finishLevel'),1)
  assert.deepEqual(state.done,[idx])
  assert.deepEqual(state.taskDone,level.tasks.map(t=>taskKey(level,t)))
  assert.deepEqual(state.grants,[])
  assert.deepEqual(state.sets[current.id],previous[current.id])
  assert.throws(()=>applyProgress({...state,developer:false},lessons,level,'finishLevel'))
}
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
assert.deepEqual(fresh.done,[])
recordTask(fresh,level,idx,level.tasks[2])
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

const pathState=player()
pathState.developer=false
resumeTasks(pathState,lessons)
const library=new Set()
for(const [i,l] of lessons.entries()){
  assert(canEnter(pathState,lessons,i))
  for(const t of l.tasks){
    const {only,disabled=[]}=t.config.components
    const reachable=new Set([...l.ancestors.map(j=>lessons[j]),...lessons.slice(0,i).filter(x=>x.optional)].flatMap(x=>x.rewards))
    const allowed=[...library].filter(k=>reachable.has(k)&&(!only||only.includes(k))&&!disabled.includes(k))
    assert.deepEqual(new Set(playableTask(t,pathState.done).tools.filter(k=>derived.includes(k))),new Set(allowed),l.number)
    for(const k of l.rewards)assert(!validate(puzzle([k]),t))
    if(lessons[i+1]?.requires.includes(i))assert(!canEnter(pathState,lessons,i+1))
    recordTask(pathState,l,i,t,t.config.referenceAnswer,'通关线路')
  }
  l.rewards.forEach(k=>library.add(k))
}
assert.deepEqual(library,new Set(derived))
assert(atNumber('4-3').tasks[0].known.includes('refl'))
assert(atNumber('4-3').tasks[0].tools.includes('refl'))
const oldSave=structuredClone(pathState)
oldSave.done=oldSave.done.filter(i=>lessons[i].id!=='03-project')
assert(!canEnter(oldSave,lessons,lessons.length-1))
assert(canEnter(oldSave,lessons,lessons.indexOf(atNumber('3-4'))))
assert.throws(()=>course([{...lessons[0].config,tasks:[{...lessons[0].config.tasks[0],components:{unlock:['symm']}}]}]))
assert.equal(Object.keys(pathState.notebook).length,lessons.flatMap(l=>l.tasks).length)
assert.equal(lessons.flatMap(l=>l.rewards).length,derived.length)
resetProgress(pathState,lessons)
assert.deepEqual(pathState.notebook,{})
const mainPlayer={...player(),developer:false,taskDone:[]}
const optionalLevels=lessons.filter(l=>l.optional)
assert.deepEqual(lessons.filter(l=>!l.optional).map(l=>l.number),[
  '1-1','1-2','1-3','1-4','2-1','2-2','2-4','2-5','2-6','2-7',
  '3-1','3-2','3-3','3-4','3-7','3-9','3-10','3-11','4-1','4-2','4-3','4-5',
  '5-1','5-2','5-3','5-4','5-6','5-8','6-1','6-3','8-2','8-3','8-8','8-9','9-1','9-2','15-1'
])
const swap=lessons.indexOf(atNumber('3-6'))
const route=atNumber('3-7').tasks[2]
const alternate=puzzle(['andSwap','left','inl'],{'p0.0':'s0','p1.0':'p0','p2.0':'p1','t0.0':'p2'})
const granted=player()
applyProgress(granted,lessons,current,'unlockAll')
assert(!validate(alternate,playableTask(route,granted.done)))
const bonusKinds=optionalLevels.flatMap(l=>l.rewards)
let previous=-1
for(const [i,l] of lessons.entries()){
  if(l.optional){
    if(canEnter(mainPlayer,lessons,i)){
      assert.equal(nextUnfinished(mainPlayer,lessons,previous),i,l.number)
      previous=i // Explicitly skip this optional level without granting its rewards.
    }
    continue
  }
  assert.equal(nextUnfinished(mainPlayer,lessons,previous),i)
  for(const t of l.tasks){
    const active=playableTask(t,mainPlayer.done)
    assert(!active.tools.some(k=>bonusKinds.includes(k)))
    assert(validate(t.config.referenceAnswer,active))
    assert(t.cases.every(c=>assess(t.config.referenceAnswer,c).pass))
    recordTask(mainPlayer,l,i,t,t.config.referenceAnswer)
  }
  if(l.id==='03-project'){
    assert(canEnter(mainPlayer,lessons,swap))
    assert(canEnter(mainPlayer,lessons,lessons.indexOf(atNumber('3-5'))))
    assert.equal(nextUnfinished(mainPlayer,lessons,swap),lessons.indexOf(atNumber('3-7')))
  }
  previous=i
}
assert.equal(mainPlayer.done.length,lessons.length-optionalLevels.length)
assert.equal(nextUnfinished(mainPlayer,lessons,previous),-1)
assert(!validate(alternate,playableTask(route,mainPlayer.done)))
const reward=lessons[swap]
recordTask(mainPlayer,reward,swap,reward.tasks[0],reward.tasks[0].config.referenceAnswer)
assert(!playableTask(reward,mainPlayer.done).tools.includes('andSwap'))
assert(!playableTask(atNumber('3-5'),mainPlayer.done).tools.includes('andSwap'))
const active=playableTask(route,mainPlayer.done)
assert(inventory(lessons,active).some(e=>e.kind==='andSwap'&&!e.reason))
for(const b of [alternate,route.config.referenceAnswer]){
  assert(validate(b,active))
  assert(active.cases.every(c=>assess(b,c).pass))
}
const invalidCourse=lessons.map(l=>l.config)
invalidCourse[swap+1]={...invalidCourse[swap+1],requires:[reward.id]}
assert.throws(()=>course(invalidCourse),/基础教学关不能依赖选做关/)
const implicit=lessons.slice(0,swap+2).map(l=>({...l.config}))
delete implicit[swap+1].requires
const following=course(implicit).lessons[swap+1]
assert.deepEqual(following.requires,[lessons.indexOf(atNumber('3-4'))])
assert(!following.ancestors.includes(swap))
console.log('All main levels cleared without optional levels. Both proofs passed all 3-7 task 3 cases. Grant and reward boundaries passed.')

const memory=new Map()
const storage={getItem:k=>memory.get(k)??null,setItem:(k,v)=>memory.set(k,v),removeItem:k=>memory.delete(k)}
const legacyPlayer={...granted,mathFont:'mono',theme:'night',at:route.id,done:[reward.id],taskDone:[reward.id],taskAt:{[route.id]:'1'},proofs:{[reward.id]:reward.tasks[0].config.referenceAnswer}}
legacyPlayer.sets[route.id]={index:0,saves:[{name:'另一种解法',board:alternate}]}
memory.set('qed.terms.v2',JSON.stringify(legacyPlayer))
memory.set('qed.profiles.v1',JSON.stringify({active:1,profiles:[{id:1,play:legacyPlayer}]}))
const beforeMigration=loadPlayer(readArchive(storage))
assert.deepEqual(beforeMigration.done,[])
assert.deepEqual(beforeMigration.sets,{})
Object.assign(beforeMigration,{theme:'night',at:route.id,sets:structuredClone(legacyPlayer.sets)})
assert(!('mathFont' in beforeMigration))
assert.throws(()=>writePlayer({...storage,setItem(){throw Error('quota')}},1,beforeMigration))
assert(memory.has('qed.terms.v2'))
let profiles=writePlayer(storage,1,beforeMigration,['create',null,'第二轮'])
assert(memory.has('qed.terms.v2')&&memory.has('qed.profiles.v1')&&memory.has(archiveKey))
const newPlayer=loadPlayer(readArchive(storage))
assert.equal(profiles.active,2)
assert(!('mathFont' in newPlayer))
assert(!('mathFont' in profiles.preferences))
for(const mathFont of ['mono','qed']){
  memory.set(archiveKey,JSON.stringify({...profiles,preferences:{...profiles.preferences,mathFont}}))
  assert.deepEqual(loadPlayer(readArchive(storage)),newPlayer)
  assert.deepEqual(loadPlayer(readArchive(storage),1),beforeMigration)
}
assert(!newPlayer.developer&&newPlayer.theme==='night'&&!newPlayer.open)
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
const sandbox=loadPlayer(writePlayer(storage,1,beforeMigration,['developer',true]))
assert(sandbox.developer)
assert.deepEqual(sandbox.sets,{})
sandbox.open=true
sandbox.done=[reward.id]
assert.deepEqual(loadPlayer(writePlayer(storage,1,sandbox,['developer',false])),beforeMigration)
console.log('Profile isolation, failed saves, independent boards, preferences, switching, rename and deletion passed.')

{
 const journal={...player(),developer:false,taskDone:[],sets:{}}
 const src=atNumber('2-4'),n=lessons.indexOf(src),t=src.tasks[0],a=t.config.referenceAnswer
 recordTask(journal,src,n,t,a)
 journal.sets[taskKey(src,t)]={saves:[{name:'参考答案',reference:true,board:a}]}
 assert.equal(personalEntries(journal,lessons,n+1).length,0)
 recordTask(journal,src,n,t,a,'我的方案')
 assert.equal(personalEntries(journal,lessons,n-1).length,0)
 const e=personalEntries(journal,lessons,n+1)[0]
 assert.equal(e.check.code,assess(a,t.cases[0]).code)
 // Reusable definitions must pass every configured case.
 const other={...t.cases[0],goals:['False']}
 assert(!assess(a,other).pass)
 const proofCount=cases=>personalEntries(journal,[{...src,tasks:[{...t,cases}]}],0).length
 assert.equal(proofCount([t.cases[0],other]),0)
 assert.equal(proofCount([other,t.cases[0]]),0)
 const work={...puzzle([]),uid:10},dest=atNumber('2-5').tasks[0]
 assert(insertSketch(work,dest,e,n).reason)
 const copy=insertSketch(work,dest,e,n+1)
 assert(copy.next,copy.reason)
 assert.deepEqual(copy.next.links,{'p10.0':'l10'})
 assert.equal(work.nodes.length,0)
 const ix=id=>lessons.findIndex(l=>l.id==='s2-2-'+id)
 const frame=lessons[ix('frame')].tasks[0],alt=frame.config.alternativeAnswer
 assert(!validate(alt,playableTask(frame,[])))
 assert(validate(alt,playableTask(frame,[ix('addEq'),ix('mulEq')])))
 assert(frame.cases.every(c=>assess(alt,c).pass))
 console.log('Personal proof reuse and optional arithmetic routes passed.')
}

// Moved lessons keep stable IDs. Earlier proofs cover their new warmups.
{
  const done=[...atNumber('8-1').ancestors,lessons.indexOf(atNumber('7-2'))]
  const old={done,taskDone:done.flatMap(i=>lessons[i].tasks.filter(t=>!t.config.preparation).map(t=>taskKey(lessons[i],t)))}
  resumeTasks(old,lessons)
  assert(canEnter(old,lessons,lessons.indexOf(atNumber('8-1'))))
  for(const n of ['3-1','7-2'])assert(old.taskDone.includes(taskKey(atNumber(n),atNumber(n).tasks[0])))
  assert.deepEqual(['6-1','7-1','8-1'].map(n=>atNumber(n).id),['08-conflict','09-member','07-option'])
  assert.deepEqual(atNumber('9-1').config.requires,['07-induct'])
  assert.equal(atNumber('7-3').id,'06-inj')
  assert.equal(atNumber('7-4').id,'06-embed')
  assert(atNumber('7-4').optional)
  assert.deepEqual(atNumber('5-1').config.requires,['04-open'])
  assert.deepEqual(atNumber('3-1').tasks.map(t=>t.taskId),['1'])
  assert(!atNumber('4-10')&&!atNumber('2-17'))
}

// Each merged task retains its own work and the old level's completion key.
for(const [i,level] of lessons.entries())for(const [j,t] of level.tasks.entries()){
  const old=t.config.formerLevel
  if(!old)continue
  const previous=level.tasks.slice(0,j).map(u=>taskKey(level,u))
  const group={index:0,saves:[{board:t.config.referenceAnswer}]}
  const state={at:old,done:[level.id],grants:[],taskDone:previous,sets:{[old]:group}}
  restoreLevelIds(state,lessons)
  resumeTasks(state,lessons)
  assert(!state.done.includes(i))
  assert.equal(state.at,level.id)
  assert.equal(state.taskAt[level.id],t.taskId)
  assert.equal(taskStatus(state,level,j,true),'ready')
  assert.equal(state.sets[taskKey(level,t)],group)
  recordTask(state,level,i,t)
  for(const rest of level.tasks.slice(j+1)){
    assert(!state.done.includes(i))
    recordTask(state,level,i,rest)
  }
  assert(state.done.includes(i))
  const complete={done:[level.id,old],taskDone:[...level.tasks.map(u=>taskKey(level,u))],grants:[]}
  restoreLevelIds(complete,lessons)
  resumeTasks(complete,lessons)
  assert.deepEqual(complete.done,[i])
}

{
  const chapter=lessons.filter(l=>l.number.startsWith('6-'))
  assert.deepEqual(chapter.map(l=>l.id),['08-conflict','08-branch','08-em','08-dne','08-refute','08-deny','08-equivalence','08-morgan'])
  const first=lessons.indexOf(atNumber('7-1'))
  const state={...player(),developer:false,done:[...lessons.slice(0,lessons.indexOf(chapter[0])).map(l=>l.id),'08-em','08-dne','08-refute','09-member']}
  state.taskDone=lessons.filter(l=>state.done.includes(l.id)).flatMap(l=>l.tasks.map(t=>taskKey(l,t)))
  restoreLevelIds(state,lessons)
  resumeTasks(state,lessons)
  assert(canEnter(state,lessons,first+1))
  assert(!state.taskDone.includes('08-deny'))
  resetProgress(state,lessons)
  assert.deepEqual(state.waived,[])
}

{
  const challenge=lessons.indexOf(atNumber('6-4'))
  const refute=atNumber('6-5')
  assert.equal(nextUnfinished({done:atNumber('6-4').ancestors},lessons,challenge-1),challenge)
  const star=lessons.indexOf(atNumber('2-3')),state={done:atNumber('2-3').ancestors}
  assert.equal(nextUnfinished(state,lessons,star-1),star)
  assert.equal(nextUnfinished(state,lessons,star),star+1)
  assert(!playableTask(refute,[]).tools.includes('dne'))
  assert(playableTask(refute,[challenge]).tools.includes('dne'))
  for(const n of ['6-6','6-7'])assert(!playableTask(atNumber(n),[challenge]).tools.includes('dne'))
}

// A returning player keeps access across reloads without solving the new tasks.
{
  const next=lessons.indexOf(atNumber('2-8'))
  const earlier=lessons.slice(0,next).filter(l=>!l.optional)
  const state={done:earlier.map(l=>l.id),grants:[],taskDone:earlier.flatMap(l=>
    l.tasks.filter(t=>!['choice','routes','consume'].includes(t.taskId)).map(t=>taskKey(l,t)))}
  for(let load=0;load<2;load++){
    restoreLevelIds(state,lessons)
    resumeTasks(state,lessons)
    assert(canEnter(state,lessons,next))
    for(const n of ['1-4','2-1','2-7']){
      const l=atNumber(n)
      assert.equal(taskStatus(state,l,l.tasks.length-1,true),'ready')
    }
    state.done=state.done.map(i=>lessons[i].id)
  }
}

// Both projections used to follow the first task. Preserve later access without
// awarding the new middle task or moving an existing solution to a new key.
{
  const l=atNumber('2-5'),next=lessons.indexOf(l)+1
  const done=lessons.slice(0,next)
  const state={done:done.map(x=>x.id),grants:[],taskDone:done.flatMap(x=>
    x.tasks.filter(t=>t.taskId!=='choose').map(t=>taskKey(x,t)))}
  restoreLevelIds(state,lessons)
  resumeTasks(state,lessons)
  assert(canEnter(state,lessons,next))
  assert.equal(taskStatus(state,l,1,true),'ready')
  assert.equal(taskStatus(state,l,2,true),'done')
  assert(!state.done.includes(next-1))
  recordTask(state,l,next-1,l.tasks[1])
  assert(state.done.includes(next-1))
}
