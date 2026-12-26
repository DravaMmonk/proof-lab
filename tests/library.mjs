import assert from 'node:assert/strict'
import test from 'node:test'
import {lessons,puzzle} from './helpers/course.mjs'
import {derived,primitives} from '../dist/core/components.js'
import {assess,assessTask,choiceSource,validate} from '../dist/core/proof.js'
import {proofPackage} from '../dist/core/proof-package.js'
import {course,inventory} from '../dist/course/lessons.js'
import {buildLibrary,findResult,savedSubmission,withLibrary} from '../dist/course/library.js'
import {applyProgress,canEnter,recordTask,resetProgress,restoreLevelIds,resumeTasks,taskKey} from '../dist/course/progress.js'
import {entries} from '../dist/ui/notebook.js'
import {circuitDiagram} from '../dist/ui/circuit.js'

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
