import assert from 'node:assert/strict'
import test from 'node:test'
import {route} from '../tools/course/route.mjs'
import {boardFor} from './helpers/board.mjs'
import {observe} from '../dist/core/workshop/experiment.js'
import {lessons,puzzle} from './helpers/course.mjs'
import {derived as allDerived,primitives} from '../dist/core/components.js'
import {ops} from '../dist/core/workshop/operators.js'
import {assess,assessTask,choiceSource,validate} from '../dist/core/proof.js'
import {proofPackage} from '../dist/core/proof-package.js'
import {course,inventory} from '../dist/course/lessons.js'
import {buildLibrary,findResult,savedSubmission,withLibrary,submitSolution,resumeCourse} from '../dist/course/library.js'
import {applyProgress,canEnter,recordTask,resetProgress,restoreLevelIds,resumeTasks,taskKey,taskStatus} from '../dist/course/progress.js'
import {entries} from '../dist/ui/notebook.js'
import {circuitDiagram} from '../dist/ui/circuit.js'
import {solutionShape,keepOtherSolution} from '../dist/course/solutions.js'

// Check the preserved proof bank separately from the playable route below.
const derived=allDerived.filter(k=>!ops[k])
const index=id=>lessons.findIndex(l=>l.id===id)
const level=id=>lessons[index(id)]
const task=(id,i=0)=>level(id).tasks[i]
const key=(id,i=0)=>taskKey(level(id),task(id,i))
const blank=()=>({done:[],taskDone:[],grants:[],sets:{},notebook:{},developer:false})
function submit(state,id,i=0,board=task(id,i).config.referenceAnswer){
  recordTask(state,level(id),index(id),task(id,i),board,'personal')
}
function run(optional=true){
  const state=blank()
  for(const [j,l] of lessons.entries()){
    if(!optional&&l.optional)continue
    assert(canEnter(state,lessons,j),l.id)
    const library=buildLibrary(lessons,state,j)
    for(const [i,t] of l.tasks.entries()){
      const active=withLibrary(t,state,i?buildLibrary(lessons,state,j):library)
      assert(!active.tools.includes(t.config.creates),t.id)
      assert(validate(t.config.referenceAnswer,active),t.id)
      const check=assessTask(t.config.referenceAnswer,active)
      assert(check.pass,t.id+' '+check.first?.msg)
      submit(state,t.id,i)
    }
  }
  return state
}
const complete=run()
const all=buildLibrary(lessons,complete)

test('every nonprimitive has one producer and an actual later use',()=>{
  const tasks=lessons.flatMap(l=>l.tasks)
  assert.deepEqual([...all.parts.keys()].sort(),[...derived].sort())
  assert.equal(all.results.size,tasks.filter(t=>t.config.creates||t.citedBy).length)
  for(const {check} of all.results.values()){
    const diagram=circuitDiagram(check)
    const wires=check.ir.nodes.filter(n=>check.ir.used.includes(n.id)).flatMap(n=>n.args)
    assert.equal(diagram.match(/<path /g).length,wires.length+check.ir.goals.length)
    assert(!/undefined|NaN|Infinity/.test(diagram))
  }
  assert(lessons.every(l=>l.unlock.every(k=>Object.hasOwn(primitives,k))))
  for(const [k,e] of all.parts){
    assert(!e.reference)
    assert.equal(e.check.ir.goals[0].statement,e.task.cases[e.task.creationCase].goals[0])
    assert(tasks.some(t=>[t.config.referenceAnswer,t.config.alternativeAnswer].some(b=>b?.nodes.some(n=>n.kind===k))),k)
  }
  assert.equal(all.parts.get('compose').check.ir.context,'(A B C : Type)')
  const main=buildLibrary(lessons,run(false))
  for(const [k,e] of all.parts)assert.equal(main.parts.has(k),!e.level.optional,k)
  for(const [id,i,k] of [['03-04',2,'andSwap'],['08-refute',0,'dne'],['s2-2-frame',0,'mulEq']]){
    const t=task(id,i)
    assert(!t.tray.includes(k))
    const active=withLibrary(t,complete,all)
    assert(active.tray.includes(k))
    assert(assessTask(t.config.alternativeAnswer,active).pass)
  }
})

test('malformed producers and future declarations fail during compilation',()=>{
  function change(id,edit){
    const configs=lessons.map(l=>l.config)
    const item=structuredClone(configs[index(id)])
    edit(item.tasks[0])
    configs[index(id)]=item
    return ()=>course(configs)
  }
  assert.throws(change('02-01',t=>t.components.unlock.push('identity')),/基础元件/)
  assert.throws(change('03-project',t=>t.creates='identity'),/来源无效/)
  assert.throws(change('02-01',t=>t.creates='compose'),/产出任务/)
  assert.throws(change('07-twice',t=>t.scope='reduction'),/产出任务/)
  assert.throws(change('07-twice',t=>t.inputs[0].term='q_07_toggle_1_0_0'),/未完成的前置成果/)
  assert.throws(change('07-twice',t=>t.inputs[0].term='q_03_project_1_1_0'),/辅助证明案例/)
})

test('full-level rewards and same-level evidence have different timing',()=>{
  const state=blank(),id='03-project'
  submit(state,id)
  let library=buildLibrary(lessons,state)
  assert(findResult(library,{level:id,task:'1'}))
  assert(!library.parts.has('left')&&!library.parts.has('right'))
  submit(state,id,1)
  library=buildLibrary(lessons,state)
  assert(library.parts.has('left')&&library.parts.has('right'))
  assert.equal(library.parts.get('right').task.taskId,'right')
  const t=task('03-02'),packet=proofPackage(lessons,t,t.config.referenceAnswer)
  assert.deepEqual(packet.origins.right,{level:id,task:'right'})
  const first=task('s2-6-prefix'),second=task('s2-6-prefix',1)
  submit(state,first.id)
  const active=withLibrary(second,state,buildLibrary(lessons,state))
  assert.equal(active.cases[0].given[2].origins[0].task,first.taskId)
  assert(assessTask(second.config.referenceAnswer,active).pass)
  assert(!assessTask(second.config.referenceAnswer,withLibrary(second,state,library)).pass)
})

test('a different implementation is retained, executed and isolated from the draft',()=>{
  const state=structuredClone(complete),id='07-or',t=task('07-toggle')
  const board=structuredClone(task(id).config.alternativeAnswer)
  submit(state,id,0,board)
  board.links={}
  const library=buildLibrary(lessons,state),active=withLibrary(t,state,library)
  const body=library.parts.get('boolOr').program
  assert.deepEqual(body.nodes.map(n=>n.op),['bind','choose'])
  const check=assessTask(t.config.referenceAnswer,active)
  assert(check.pass)
  assert.deepEqual(Object.keys(check.ir.programs),['boolOr'])
  assert.deepEqual(check.ir.programs.boolOr,body)
  assert.deepEqual(check.examples.map(row=>row[0].output),['2','7','7','7'])
  // A changed branch in the loaded program must change the measured output.
  const broken=structuredClone(active)
  broken.cases[0].programs.boolOr.nodes[1].args.reverse()
  assert(!assessTask(t.config.referenceAnswer,broken).pass)
  state.notebook[key(id)].pinned=true
  submit(state,id)
  assert(state.notebook[key(id)].pinned)
  assert.deepEqual([...new Set(buildLibrary(lessons,state).parts.get('boolOr').program.nodes.map(n=>n.op))],['bind','flip','boolAnd'])
})

test('symbolic recurrence and transitive dependencies guard the arithmetic chain',()=>{
  const t=task('s2-2-machine'),active=withLibrary(t,complete,all)
  const check=assessTask(t.config.referenceAnswer,active)
  assert(check.pass)
  assert.deepEqual(Object.keys(check.ir.programs).sort(),['addNat','mulNat','one','powNat'])
  const iteration=structuredClone(complete)
  for(const id of ['s2-2-count','s2-2-mul','s2-2-power'])submit(iteration,id,0,task(id).config.alternativeAnswer)
  const alternate=assessTask(t.config.referenceAnswer,withLibrary(t,iteration,buildLibrary(lessons,iteration)))
  assert(alternate.pass&&alternate.ir.programs.iterate)
  for(const k of ['addNat','mulNat','powNat'])assert(alternate.ir.programs[k].nodes.some(n=>n.op==='iterate'))
  assert.deepEqual(alternate.examples.map(([r])=>r.output),check.examples.map(([r])=>r.output))
  const mul=task('s2-2-mul'),reversed=structuredClone(mul.config.referenceAnswer)
  // All numeric examples match, but the exercise specifies adding a on the right.
  Object.assign(reversed.links,{'p3.0':'s0','p3.1':'l2'})
  const result=assessTask(reversed,withLibrary(mul,complete,all))
  assert(!result.pass&&result.first.msg.includes('n + 1'))
  assert(!result.first.msg.includes('rec['))
  const state=structuredClone(complete)
  state.notebook[key('s2-2-count')].board=puzzle([])
  const library=buildLibrary(lessons,state),limited=withLibrary(t,state,library)
  for(const k of ['addNat','mulNat','powNat'])assert(!library.parts.has(k))
  assert(inventory(lessons,limited).find(x=>x.kind==='powNat').reason)
  assert(!assessTask(t.config.referenceAnswer,limited).pass)
  const proof=task(t.id,1)
  assert(!assessTask(proof.config.referenceAnswer,withLibrary(proof,state,library)).pass)
})

test('completion flags, editable drafts and developer previews grant no personal part',()=>{
  const state=blank(),id='02-01',answer=task(id).config.referenceAnswer
  state.developer=true
  applyProgress(state,lessons,level(id),'finishLevel')
  state.sets[id].saves.push({name:'draft',board:answer})
  submit(state,'02-pass-id',0,task('02-pass-id').config.alternativeAnswer)
  const preview=buildLibrary(lessons,state,index('02-pass-id'))
  assert(preview.parts.get('identity').reference)
  assert.equal(entries(state,lessons,index('02-pass-id'),preview).length,0)
  state.developer=false
  assert.equal(buildLibrary(lessons,state).parts.size,0)
  assert.equal(entries(state,lessons,index('02-pass-id')).length,0)
  submit(state,id)
  assert(buildLibrary(lessons,state).parts.has('identity'))
  resetProgress(state,lessons)
  assert.equal(buildLibrary(lessons,state).parts.size,0)
})

test('a renamed submission stays in sync and an unreadable one cannot count as a checked circuit',()=>{
  const state=blank(),id='02-01'
  submit(state,id)
  const entry=findResult(buildLibrary(lessons,state),{level:id,task:task(id).taskId})
  savedSubmission(state,level(id),task(id)).name='new title'
  assert.equal(entry.slot.name,'new title')
  state.notebook[key(id)].board={}
  assert.equal(savedSubmission(state,level(id),task(id)),undefined)
  assert(!buildLibrary(lessons,state).results.size)
})

test('old profiles keep their route without silently receiving a missing part',()=>{
  const state=structuredClone(complete),id='s2-3-minimum',dest='s2-3-chain'
  state.at=dest
  state.done=state.done.map(i=>lessons[i].id).filter(n=>n!==id)
  state.taskDone=state.taskDone.filter(n=>!n.startsWith(id))
  state.proofs={'03-project':state.notebook['03-project'].board}
  delete state.notebook['03-project']
  restoreLevelIds(state,lessons)
  resumeTasks(state,lessons)
  const library=buildLibrary(lessons,state)
  assert(canEnter(state,lessons,index(dest)))
  assert(!state.done.includes(index(id))&&state.waived.includes(id))
  assert(!library.parts.has('leChain')&&library.parts.has('left'))
  const t=task(dest)
  assert(!assessTask(t.config.referenceAnswer,withLibrary(t,state,library)).pass)
  submit(state,id)
  submit(state,id,1)
  assert(assessTask(t.config.referenceAnswer,withLibrary(t,state,buildLibrary(lessons,state))).pass)
})

test('classical evidence follows only used wires through parts and cited declarations',()=>{
  const t=task('08-refute'),active=withLibrary(t,complete,all)
  const proof=assessTask(t.config.alternativeAnswer,active)
  assert(proof.pass&&choiceSource(proof.ir).op==='dne')
  assert(!assess(t.config.alternativeAnswer,{...active.cases[0],assessment:'noChoice'}).pass)
  const g={term:'h',type:'P',constant:true,origins:[{level:'08-dne',task:'1'}]}
  const c={given:[g,{term:'k',type:'P'}],goals:['P'],assessment:'noChoice'}
  const [guarded]=withLibrary({...t,cases:[c]},complete,all).cases
  assert(!assess(puzzle([],{'t0.0':'s0'}),guarded).pass)
  assert(assess(puzzle([],{'t0.0':'s1'}),guarded).pass)
})

test('later practice keeps earned results without completing the added tasks',()=>{
  for(const [id,consumer,part] of [
    ['03-contra','08-refute','contra'],
    ['07-and','07-or','boolAnd'],['s2-2-mulEq','s2-2-frame','mulEq'],
    ['s2-2-add','s2-2-comm'],['s2-6-half','s2-6-fix'],['s8-6-dual','s8-6-equation']
  ]){
    const i=index(id),j=index(consumer)
    const state=structuredClone(complete)
    // The player also finished any intervening tutorials before the update.
    const cleared=lessons.slice(0,j).filter((l,k)=>k<=i||!l.optional)
    state.done=cleared.map(l=>l.id)
    state.taskDone=cleared.flatMap(l=>(l.id===id?l.tasks.slice(0,1):l.tasks).map(t=>taskKey(l,t)))
    state.notebook=Object.fromEntries(Object.entries(state.notebook).filter(([key])=>state.taskDone.includes(key)))
    for(let load=0;load<2;load++){
      restoreLevelIds(state,lessons)
      resumeTasks(state,lessons)
      assert(!state.done.includes(i),id)
      assert(!state.taskDone.includes(key(id,1)),id)
      assert.equal(state.taskAt[id],task(id,load?0:1).taskId,id)
      state.taskAt[id]=task(id).taskId
      assert(canEnter(state,lessons,j),id)
      const library=buildLibrary(lessons,state,j)
      assert(findResult(library,{level:id,task:'1'}),id)
      if(part){
        assert(library.parts.has(part),id)
        const usable=withLibrary(task(consumer),state,library)
        assert(usable.tools.includes(part),id)
        assert(!usable.blocked[part],id)
      }
      if(!load)state.done=state.done.map(k=>lessons[k].id)
    }
    delete state.notebook[id]
    const empty=buildLibrary(lessons,state,j)
    assert(!findResult(empty,{level:id,task:'1'}),id)
    if(part)assert(!empty.parts.has(part),id)
    resetProgress(state,lessons)
    assert.deepEqual(state.previousWorkshops,[])
  }
})

test('skipping a follow-up in a fresh game keeps the first submission but withholds the part',()=>{
  for(const [id,part] of [['03-contra','contra'],['07-and','boolAnd'],['s2-2-mulEq','mulEq']]){
    const state=structuredClone(complete)
    state.done=state.done.filter(i=>lessons[i].id!==id).map(k=>lessons[k].id)
    state.taskDone=state.taskDone.filter(k=>k!==key(id,1))
    restoreLevelIds(state,lessons)
    resumeTasks(state,lessons)
    const partial=buildLibrary(lessons,state,index(id))
    assert(findResult(partial,{level:id,task:'1'}))
    assert(!partial.parts.has(part))
    submit(state,id,1)
    assert(buildLibrary(lessons,state,index(id)).parts.has(part))
  }
})

test('composition shortens the first contraposition exercise but does not finish 3-12',()=>{
  const [first,second]=level('03-contra').tasks.map(t=>withLibrary(t,complete,all))
  const shortcut=puzzle(['compose'],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})
  assert(validate(shortcut,first)&&assessTask(shortcut,first).pass)
  assert(!assessTask(shortcut,second).pass)
  const board=structuredClone(second.config.referenceAnswer)
  assert(assessTask(board,second).pass)
  for(const source of ['s0','s1','s2']){
    const partial=structuredClone(board)
    for(const [pin,value] of Object.entries(partial.links))if(value===source)delete partial.links[pin]
    assert(!assessTask(partial,second).pass)
  }
})

test('a second route needs distinct checked work and survives a profile reload',()=>{
  const {lessons}=course(route()),state=blank()
  const index=lessons.findIndex(l=>l.id==='02-pass-id'),level=lessons[index]
  for(const i of level.ancestors)for(const t of lessons[i].tasks)
    recordTask(state,lessons[i],i,t,t.config.referenceAnswer,'Earlier')
  const task=level.tasks[0],key=taskKey(level,task)
  for(const t of level.tasks)recordTask(state,level,index,t,t.config.referenceAnswer,'First')
  const moved={nodes:[{id:'p8',kind:'app'},{id:'p3',kind:'identity'}],
    links:{'t0.0':'p8','p8.0':'s0','p8.1':'p3'},pos:{desk:{p8:[3,5]}},uid:9}
  assert.equal(solutionShape(moved),solutionShape(task.config.referenceAnswer))
  submitSolution(state,lessons,index,task,moved,'Moved')
  assert(!state.notebook[key].other)
  submitSolution(state,lessons,index,task,task.config.alternativeAnswer,'Other')
  assert.equal(state.notebook[key].other.name,'Moved')
  submitSolution(state,lessons,index,task,task.config.alternativeAnswer,'Other again')
  assert.equal(state.notebook[key].other.name,'Moved')
  resumeCourse(state,lessons)
  assert(state.done.includes(index))
  assert.equal(state.notebook[key].other.name,'Moved')
  state.notebook[key].other.board.links={}
  resumeCourse(state,lessons)
  assert(!state.notebook[key].other)
  assert(state.done.includes(index))
})

test('all authored alternatives are reachable and make different diagrams',()=>{
  const {lessons}=course(route()),state=blank()
  for(const [i,l] of lessons.entries())for(const t of l.tasks)recordTask(state,l,i,t,t.config.referenceAnswer,'First')
  const library=buildLibrary(lessons,state)
  let count=0
  for(const l of lessons)for(const t of l.tasks){
    if(!t.config.alternativeAnswer)continue
    const entry={name:'Other',board:t.config.alternativeAnswer}
    const task=withLibrary(t,state,library)
    keepOtherSolution(task,entry,state.notebook[taskKey(l,t)])
    assert(entry.other,l.id)
    for(const board of [entry.board,entry.other.board]){
      const report=assessTask(board,task)
      assert(report.pass,l.id)
      assert(!/undefined|NaN|Infinity/.test(circuitDiagram(report)),l.id)
    }
    count++
  }
  assert.equal(count,75)
})

test('all parts are made, earned and used, including on the main route without optional rewards',()=>{
  const {lessons,sources}=course(route())
  const level=id=>lessons.find(l=>l.id===id)
  const task=(id,i=0)=>level(id).tasks[i]
  const ref=t=>t.config.referenceAnswer
  function play(optional){
    const state=blank()
    let library=buildLibrary(lessons,state)
    for(const [j,l] of lessons.entries()){
      if(!optional&&l.optional)continue
      assert(canEnter(state,lessons,j),l.id)
      for(const [i,t] of l.tasks.entries()){
        assert.equal(taskStatus(state,l,i,true),'ready',l.id)
        if(i+1<l.tasks.length)assert.equal(taskStatus(state,l,i+1,true),'locked')
        const live=withLibrary(t,state,library)
        assert(!live.tools.includes(t.config.creates),l.id)
        const board=optional&&l.config.proofWorkspace==='workshop'&&t.config.alternativeAnswer||ref(t)
        const result=assessTask(board,live)
        assert(result.pass&&validate(board,live),l.id+' '+result.first?.msg)
        assert(!result.ir.given.some(g=>g.blocked||g.reference),l.id)
        recordTask(state,l,j,live,board,'个人线路')
        if(t.config.creates||t.citedBy||l.rewards.length&&i+1===l.tasks.length)library=buildLibrary(lessons,state,j)
      }
    }
    return {state,library}
  }
  function reload(state){
    const copy=structuredClone(state)
    copy.done=copy.done.map(i=>lessons[i].id)
    resumeCourse(copy,lessons)
    return copy
  }

  const {state,library}=play(true)
  const main=play(false)
  assert.deepEqual(reload(state).done,state.done)
  assert.deepEqual(reload(main.state).done,main.state.done)
  assert.equal(state.done.length,lessons.length)
  assert.equal(main.state.done.length,lessons.filter(l=>!l.optional).length)
  assert.deepEqual([...library.parts.keys()].sort(),[...allDerived].sort())
  for(const l of lessons)for(const k of l.unlock)assert(Object.hasOwn(primitives,k),k)
  for(const [k,entry] of library.parts){
    assert(!entry.reference&&entry.slot)
    const diagram=circuitDiagram(entry.check)
    const ir=entry.check.ir
    const inputs=ir.nodes.filter(n=>ir.used.includes(n.id)).flatMap(n=>n.args)
    assert.equal(diagram.match(/<path /g).length,inputs.length+ir.goals.length,k)
    assert(!/undefined|NaN|Infinity/.test(diagram),k)
    assert.equal(entry.index,sources.get(k).index)
    assert.equal(main.library.parts.has(k),!entry.level.optional,k)
    assert(lessons.slice(entry.index+1).some(l=>l.tasks.some(t=>
      [ref(t),t.config.alternativeAnswer].some(b=>b?.nodes.some(n=>n.kind===k)))),k)
  }
  for(const {key,primitive} of Object.values(ops))assert(primitive?Object.hasOwn(primitives,key):library.parts.has(key),key)
  const t=task('lab-refine')
  const outputs=(state,library)=>observe(assessTask(ref(t),withLibrary(t,state,library)).ir)[0]
  assert.deepEqual(outputs(state,library),['a = 0，b = 1','1/3','5/9'])
  // The main path needs neither division nor a choice of interior point.
  // Follow just this branch with a different valid implementation.
  const branch=structuredClone(main.state)
  const refine=lessons.indexOf(level('lab-refine'))
  assert(!canEnter(branch,lessons,refine))
  assert(!main.library.parts.has('betweenQ'))
  for(const id of ['lab-divide','lab-inside','lab-affine','lab-hole']){
    const index=lessons.indexOf(level(id))
    assert(canEnter(branch,lessons,index))
    assert(!canEnter(branch,lessons,refine))
    for(const t of level(id).tasks){
      assert(assessTask(ref(t),withLibrary(t,branch,buildLibrary(lessons,branch))).pass)
      submitSolution(branch,lessons,index,t,ref(t),'个人线路')
    }
  }
  assert(canEnter(branch,lessons,refine))
  assert.deepEqual(outputs(branch,buildLibrary(lessons,branch)),['a = 0，b = 1','1/2','3/4'])
  const liveState=structuredClone(state)
  const inside=task('lab-inside'),i=lessons.indexOf(level('lab-inside'))
  const split=task('lab-refine',1),j=lessons.indexOf(level('lab-refine'))
  const unit=['oneQ'],two=['plusQ',unit,unit],three=['plusQ',two,unit]
  const rightThird=boardFor(inside,['divQ',['plusQ','a',['timesQ',two,'b']],three])
  assert.deepEqual(submitSolution(liveState,lessons,i,inside,rightThird,'靠右'),[])
  const dependent=boardFor(split,['betweenQ','a','b'])
  const context=withLibrary(split,liveState,buildLibrary(lessons,liveState))
  assert(assessTask(dependent,context).pass)
  assert.deepEqual(submitSolution(liveState,lessons,j,split,dependent,'取内分点'),[])
  assert(submitSolution(liveState,lessons,i,inside,ref(inside),'中点').includes(j))
  assert(!liveState.done.includes(j))
  assert.equal(liveState.taskAt['lab-refine'],split.taskId)
  assert.deepEqual(liveState.notebook[taskKey(level('lab-refine'),split)].board,dependent)
  submitSolution(liveState,lessons,i,inside,rightThird,'靠右')
  assert.deepEqual(liveState.done,state.done)

  const broken=structuredClone(state)
  broken.notebook['lab-inside'].board.links={}
  broken.grants=lessons.map(l=>l.id)
  broken.open=true
  broken.waived=[...broken.grants]
  const repaired=reload(broken)
  assert(!canEnter(repaired,lessons,lessons.indexOf(level('lab-refine'))))
  assert(!buildLibrary(lessons,repaired).parts.has('betweenQ'))
  assert(repaired.notebook['lab-refine'])
  repaired.notebook['lab-inside']=state.notebook['lab-inside']
  assert.deepEqual(reload(repaired).done,state.done)
  const missing=structuredClone(state)
  delete missing.notebook['lab-cancel-fraction']
  const unavailable=withLibrary(task('lab-left-inverse'),missing,buildLibrary(lessons,missing))
  assert(!assessTask(ref(unavailable),unavailable).pass)
  assert(!canEnter(reload(missing),lessons,lessons.indexOf(level('lab-left-inverse'))))
})

test('checked results become input terminals, including old submissions and saved layouts',()=>{
  const {lessons}=course(route()),state=blank()
  let imports=0,cross=0,used=0
  for(const [i,level] of lessons.entries())for(const task of level.tasks){
    const board=structuredClone(task.config.referenceAnswer)
    const key=taskKey(level,task)
    const wires=structuredClone(board.links)
    task.cases[0].given.forEach((g,pin)=>{
      if(!g.origins)return
      imports++
      assert(g.constant)
      assert.equal(g.origins.length,1)
      const origin=g.origins[0]
      if(origin.index!==i)cross++
      assert(origin.index<i||origin.index===i&&level.tasks.findIndex(t=>t.taskId===origin.task)<level.tasks.indexOf(task))
      const given='s'+pin
      if(Object.values(wires).includes(given)){
        const missing=withLibrary(task,state,{parts:new Map(),results:new Map()})
        assert(missing.cases[0].given[pin].blocked)
        assert(!assessTask(task.config.referenceAnswer,missing).pass,level.number)
        used++
      }
      if(g.sampleResult)return
      // 0.19.3 used a local zero-input rule in both saved solutions and drafts.
      const id='p'+board.uid++
      board.nodes.push({kind:task.config.inputs[pin].priorRule,id})
      for(const [socket,src] of Object.entries(board.links))if(src===given)board.links[socket]=id
      ;(board.pos.phone??={})[id]=[17,26]
    })
    state.sets[key]={index:0,saves:[{name:'draft',board:structuredClone(board)}]}
    recordTask(state,level,i,task,board,'solution')
  }
  assert.deepEqual({imports,cross,used},{imports:49,cross:32,used:48})
  state.done=state.done.map(i=>lessons[i].id)
  resumeCourse(state,lessons)
  assert.equal(state.done.length,lessons.length)
  for(const level of lessons)for(const task of level.tasks){
    const key=taskKey(level,task),draft=state.sets[key].saves[0].board
    assert.deepEqual(draft.links,task.config.referenceAnswer.links)
    assert.deepEqual(state.notebook[key]?.board.links,task.config.referenceAnswer.links)
    for(const input of task.config.inputs)if(input.priorRule)assert.deepEqual(draft.pos.phone[input.id],[17,26])
  }
})

test('opening values follow the submitted wiring in the playable chapter and the archived variants',()=>{
  checkOpening(course(route()).lessons,1)
  checkOpening(lessons,2)
})
function checkOpening(lessons,count){
  const state=blank()
  const first=lessons[0],type=lessons.find(l=>l.id==='01-02'),proof=lessons.find(l=>l.id==='01-03')
  const index=lessons.indexOf(proof)
  const stamp=(level,i)=>{
    const t=level.tasks[0]
    recordTask(state,level,i,t,t.config.referenceAnswer,'Mine')
  }
  stamp(first,0)
  const l=buildLibrary(lessons,state,index)
  for(const [target,values] of [[type,['Nat','Bool']],[proof,['true','false']]]){
    const task=withLibrary(target.tasks[0],state,l)
    assert(assessTask(task.config.referenceAnswer,task).pass)
    const inputs=task.cases.map(c=>c.given[1])
    assert.deepEqual(inputs.map(g=>g.term),values.slice(0,count))
    assert.deepEqual(inputs.map(g=>g.origins[0].case),[0,1].slice(0,count))
    assert(inputs.every(g=>findResult(l,g.origins[0]).slot.name==='Mine'))
  }
  const part=proof.tasks[1]
  assert(withLibrary(part,state,l).cases[0].given[2].blocked)
  stamp(proof,index)
  const library=buildLibrary(lessons,state,index)
  const input=withLibrary(part,state,library).cases[count-1].given[2]
  assert.equal(input.term,count===1?'true':'false')
  assert.equal(input.origins[0].task,'1')
  assert.equal(input.origins[0].level,proof.id)
  assert(!input.blocked)
  const producing=findResult(library,input.origins[0])
  producing.check.examples[count-1][2].term=count===1?'false':'true'
  assert(withLibrary(part,state,library).cases[count-1].given[2].blocked)
}
