import assert from 'node:assert/strict'
import test from 'node:test'
import {course} from '../dist/course/lessons.js'
import {bank,route} from '../tools/course/route.mjs'
import {installRules} from '../tools/course/rules.mjs'
import {assessTask} from '../dist/core/proof.js'
import {derived,primitives} from '../dist/core/components.js'
import {buildLibrary,resumeCourse,submitSolution,withLibrary} from '../dist/course/library.js'
import {canEnter,recordTask,taskKey} from '../dist/course/progress.js'
import {originIndex,primitiveForm} from '../dist/course/origin-index.js'
import {retiredBoards} from '../dist/course/merged-boards.js'

const {lessons}=course(route())
const level=id=>lessons.find(l=>l.id===id)
const index=id=>lessons.indexOf(level(id))
const blank=()=>({done:[],taskDone:[],taskAt:{},grants:[],sets:{},notebook:{}})
function passed(last,alternatives=[]){
  const state=blank()
  for(const [i,l] of lessons.entries()){
    for(const task of l.tasks){
      const key=taskKey(l,task)
      const answer=alternatives.includes(key)?task.config.alternativeAnswer:task.config.referenceAnswer
      recordTask(state,l,i,task,answer,'我的 '+key)
    }
    if(l.id===last)break
  }
  return state
}

test('all personal source graphs end at checked primitives and stated inputs, with no duplicate subproofs',()=>{
  const state=passed(),library=buildLibrary(lessons,state)
  assert.equal(derived.length,103)
  assert.equal(Object.keys(primitives).length,39)
  for(const kind of Object.keys(primitives)){
    assert(primitiveForm(kind))
    assert.doesNotMatch(primitiveForm(kind),/undefined|\$\d/)
  }
  assert.equal(primitiveForm('ratio'),'Rat.divInt a b')
  assert.match(primitiveForm('probe'),/只核验/)
  assert.equal(primitiveForm('timesI'),undefined)
  assert.equal(library.parts.size,derived.length)
  for(const entry of library.results.values()){
    const {rows,basic}=originIndex(entry,library)
    assert.equal(rows[0].entry,entry)
    assert.equal(new Set(rows.map(({entry:e})=>e.level.id+'@'+e.task.taskId)).size,rows.length)
    for(const [i,row] of rows.entries()){
      assert(!row.entry.reference&&row.entry.slot)
      assert.deepEqual(row.missing,[],row.entry.level.id)
      for(const j of row.uses){
        assert(i!==j&&rows[j].depth<=row.depth+1)
        assert(row.via.get(j).size&&[...row.via.get(j)].every(label=>label&&!label.startsWith('q_')))
        const p=rows[j].entry,q=row.entry
        assert(p.index<q.index||p.index===q.index&&p.level.tasks.indexOf(p.task)<p.level.tasks.indexOf(q.task))
      }
      assert(row.inputs.every(g=>!g.origins))
      assert(row.rules.every(k=>basic.includes(k)&&primitives[k]))
    }
  }
  const half=originIndex(library.parts.get('halfRoot'),library)
  assert(half.rows.some(r=>r.depth>=4))
  assert(half.rows.some(r=>r.entry.level.id==='lab-scale-down'))
  assert(half.basic.includes('recur'))
  assert(!half.basic.includes('em'))
})

test('a missing optional shortcut reopens only the solution that used it and recovers on resubmission',()=>{
  const target=level('lab-same'),task=target.tasks[0],source=level('07-and'),producer=source.tasks[0]
  const state=passed(target.id,[target.id])
  const chosen=state.notebook[target.id].board
  const sources=()=>{
    const lib=buildLibrary(lessons,state)
    return originIndex(lib.parts.get('sameB'),lib).rows.map(r=>r.entry.level.id)
  }
  resumeCourse(state,lessons)
  assert(sources().includes(source.id))
  delete state.notebook[taskKey(source,producer)]
  resumeCourse(state,lessons)
  const i=index(target.id),j=index(source.id)
  assert(!target.proofAncestors.includes(j))
  assert(!state.done.includes(i))
  assert(canEnter(state,lessons,i))
  const live=withLibrary(task,state,buildLibrary(lessons,state))
  assert(assessTask(task.config.referenceAnswer,live).pass)
  assert(!live.tools.includes('boolAnd'))
  assert(!assessTask(chosen,live).pass)
  assert.equal(state.notebook[target.id].board,chosen)
  assert(canEnter(state,lessons,j))
  submitSolution(state,lessons,j,producer,producer.config.referenceAnswer,'补回我的与门')
  assert(state.done.includes(i))
  assert(sources().includes(source.id))
  submitSolution(state,lessons,i,task,task.config.referenceAnswer,'不用与门')
  assert(!sources().includes(source.id))
  delete state.notebook[taskKey(source,producer)]
  resumeCourse(state,lessons)
  assert(state.done.includes(i))
})

test('old locations and personal circuits survive the split without unlocking new work',()=>{
  for(const [id,step,dest,task] of [
    ['lab-fault','1','lab-reverse-promise','1'],['lab-fault','2','lab-two-doors','1'],
    ['lab-fault','3','lab-encode-or','1'],['lab-fault','4','lab-bridge','1'],
    ['03-false','1','lab-both','3'],['03-false','2','lab-absurd','1'],
    ['03-01','1','lab-both','2'],['lab-lists','2','lab-length','1'],
    ['s2-1-stride','back','lab-timer',undefined],
    ['lab-repairs','2','lab-loss','2'],['lab-repairs','cross','lab-repairs','cross']
  ]){
    const state={...blank(),at:id,taskAt:{[id]:step}}
    for(let i=0;i<2;i++){
      resumeCourse(state,lessons)
      assert.equal(state.at,dest)
      assert.equal(state.taskAt[dest],task)
      assert.deepEqual(state.done,[])
    }
  }
  const state=passed('lab-unit-sides')
  const entry=state.notebook['lab-unit-sides']
  const card=entry.board.nodes.find(n=>n.kind==='law_lab_unit_sides_1_s0')
  card.kind='unitRightQ'
  const draft=structuredClone(entry)
  state.sets['lab-unit-sides']={saves:[draft],index:0}
  const key='lab-unit-sides@right'
  delete state.notebook[key]
  resumeCourse(state,lessons)
  assert.equal(card.kind,'law_lab_unit_sides_1_s0')
  assert.deepEqual(draft.board,entry.board)
  const i=index('lab-unit-sides'),first=lessons[i].tasks[0]
  assert(!state.done.includes(i))
  assert(!buildLibrary(lessons,state).parts.has('unitRightQ'))
  submitSolution(state,lessons,i,first,first.config.referenceAnswer,'右单位元')
  assert(state.done.includes(i))
  assert(buildLibrary(lessons,state).parts.has('unitRightQ'))
  const old=structuredClone(entry)
  state.sets['01-04@routes']={saves:[old],index:0}
  const retired=retiredBoards(state)
  assert.equal(retired.length,1)
  assert.equal(retired[0].saves[0],old)
  assert.equal(retired[0].sources.s3,'g : R → Q')
  assert.equal(retired[0].targets['t0.0'],'Q')
})

test('an old proof of ≤ by cases cannot depend on its later strict order reward',()=>{
  const state=passed('lab-order'),key='lab-order',old={
    nodes:[{id:'p0',kind:'pOr'},{id:'p1',kind:'lessN'},{id:'p2',kind:'equalN'}],
    links:{'p1.0':'s0','p1.1':'s1','p0.0':'p1','p2.0':'s0','p2.1':'s1','p0.1':'p2','t0.0':'p0'},
    uid:3,pos:{phone:{p1:[22,73]}}
  }
  const entry=state.notebook[key]
  entry.board=structuredClone(old)
  const draft=structuredClone(entry)
  delete draft.board.links['p1.1']
  state.sets[key]={saves:[draft],index:0}
  for(let pass=0;pass<2;pass++){
    resumeCourse(state,lessons)
    const library=buildLibrary(lessons,state)
    assert(library.parts.has('atMost'))
    assert(!library.parts.has('lessN'))
    assert.deepEqual(entry.legacyBoard,old)
    assert.equal(entry.board.nodes.length,6)
    assert(!entry.board.nodes.some(n=>n.kind==='lessN'))
    assert.equal(entry.board.links['p0.0'],'p1')
    const sub=draft.board.nodes.find(n=>n.kind==='subN')
    assert.equal(draft.board.links[sub.id+'.1'],'s0')
    assert.equal(draft.board.links[sub.id+'.0'],undefined)
  }
  delete state.notebook['lab-cut']
  resumeCourse(state,lessons)
  assert(!buildLibrary(lessons,state).parts.has('atMost'))
})

test('reusing a moved task key for a new exercise fails at compile time',()=>{
  const configs=route().slice(0,3)
  configs[2].tasks[1].formerLevel=configs[0].id
  assert.throws(()=>course(configs),/重复的任务存档标识/)
})

test('joint proofs migrate personal work, keep secondary goals and never award a draft or a preview',()=>{
  const tasks=lessons.flatMap(l=>l.tasks).filter(t=>t.config.pair)
  const old=bank(),state=passed()
  assert.equal(tasks.length,5)
  for(const t of tasks){
    const l=level(t.id),key=taskKey(l,t)
    const archive=old.find(item=>item.id===l.id)
    installRules(archive)
    delete state.notebook[key]
    const [a,b]=t.config.pair.map(p=>{
      const task=archive.tasks.find(v=>v.taskId===p.taskId)
      const board=t.id==='s7-2-basel'&&task.alternativeAnswer||task.referenceAnswer
      return state.notebook[p.key]={name:p.key,board}
    })
    const [first,second]=t.config.pair.map(p=>p.key)
    for(const at of [l.id,'01-01']){
      const cursor={...blank(),at,taskAt:{[l.id]:t.config.pair[1].taskId}}
      resumeCourse(cursor,lessons)
      assert.equal(cursor.at,at)
      assert.equal(cursor.taskAt[l.id],t.taskId)
      assert.deepEqual(cursor.done,[])
    }
    const partial=blank()
    partial.at=second.split('@')[0]
    partial.taskAt[partial.at]=second.split('@')[1]||'1'
    partial.notebook[first]=a
    partial.sets[first]={saves:[a,{...a,name:'另一个方案'}],index:0}
    partial.sets[second]={saves:[{...b,reference:true}],index:0}
    resumeCourse(partial,lessons)
    assert.equal(partial.at,l.id)
    assert.equal(partial.taskAt[l.id],t.taskId)
    assert(!partial.notebook[key]&&!partial.taskDone.includes(key))
    assert.equal(partial.sets[key].saves.length,2)
    for(const slot of partial.sets[key].saves){
      assert(slot.board.links['t0.0'])
      assert(!assessTask(slot.board,t).pass)
    }
    const preview=blank()
    preview.notebook[first]={...a,reference:true}
    preview.notebook[second]=b
    resumeCourse(preview,lessons)
    const draft=preview.sets[key].saves[0].board
    assert(!preview.notebook[key]&&!assessTask(draft,t).pass)
    assert.equal(draft.nodes.length,t.config.pair[0].start.nodes.length+b.board.nodes.length)
  }
  resumeCourse(state,lessons)
  assert.equal(state.done.length,lessons.length)
  for(const t of tasks){
    const key=taskKey(level(t.id),t)
    const {board}=state.notebook[key]
    assert(assessTask(board,t).pass)
    if(t.id==='s7-2-basel'){
      assert(Object.values(board.links).includes('s2'),'keep the player’s endpoint 1')
      assert(!Object.values(board.links).includes('s1'))
    }
    if(['s7-2-basel','s8-7-pnt','s8-9-hardy'].includes(t.id))
      assert.equal(Object.values(board.links).filter(id=>id===board.links['t0.0']).length,2)
    const broken=structuredClone(board)
    delete broken.links['t0.0']
    assert(!assessTask(broken,t).pass)
    delete state.notebook[key]
  }
  for(const [user,origin] of [['s8-4-two','s7-2-basel'],['s9-1-model','s8-9-hardy']]){
    const inputs=level(user).tasks[0].cases[0].given
    const ref=inputs.flatMap(g=>g.origins||[]).find(src=>src.level===origin)
    assert.equal(ref.goal,1)
    assert.equal(ref.task,'together')
  }
  // Re-entering the game must not recreate a removed result from the archive.
  resumeCourse(state,lessons)
  for(const t of tasks)assert(!state.notebook[taskKey(level(t.id),t)])
})
