import assert from 'node:assert/strict'
import {submission,sameCircuit,retainsCheck} from '../dist/board/submission.js'
import {lessons} from './helpers/course.mjs'

for(const level of lessons)for(const lesson of level.tasks){
  const board=structuredClone(lesson.config.referenceAnswer)
  const task=lesson.cases[0]
  const input={lesson:{...lesson,optional:level.optional},task,board,report:{pass:true}}
  const initial=structuredClone(lesson.start)
  const unchanged=()=>sameCircuit(initial,lesson.start)
  assert.equal(submission({...input,board:initial}).state,'ready',level.id)
  assert(unchanged())
  initial.pos.phone={t0:[20,30]}
  initial.uid++
  initial.nodes.reverse()
  initial.links=Object.fromEntries(Object.entries(initial.links).reverse())
  assert(unchanged())
  initial.nodes.push({id:'p'+initial.uid++,kind:'app'})
  assert(!unchanged())
  initial.nodes.pop()
  assert(unchanged())
  const socket='t0.0'
  if(initial.links[socket])delete initial.links[socket]
  else initial.links[socket]='s0'
  assert(!unchanged())
  assert.equal(submission(input).state,'ready')
  assert.equal(submission({...input,checked:true}).state,'pass')
  assert.equal(submission({...input,busy:1}).state,'busy')
  assert.equal(submission({...input,checked:true,report:{pass:false}}).state,'fail')
  for(const i of task.goals.keys()){
    const key='t'+i+'.0',source=board.links[key]
    assert(source)
    delete board.links[key]
    const action=submission({...input,report:{pass:false}})
    assert.equal(action.state,'ready',level.id)
    board.links[key]=source
    assert.equal(submission(input).state,'ready')
  }
}

const start={nodes:[{id:'p0',kind:'subst',positions:[1]}],links:{'p0.0':'s0','t0.0':'p0'}}
const board=structuredClone(start)
assert(sameCircuit(start,board))
board.nodes[0].positions=[2]
assert(!sameCircuit(start,board))
board.nodes[0].positions=[1]
board.links['p0.0']='s1'
assert(!sameCircuit(start,board))
delete board.links['t0.0']
assert(!sameCircuit(start,board))

// A layout-only edit retains both successful and failed checks. Reconnecting
// a changed graph can restore the latest submitted solution, never a new one.
const moved={...structuredClone(start),pos:{phone:{p0:[34,70]}}}
const failed={board:start,checked:true,accepted:null}
assert(retainsCheck(failed,moved))
assert(!retainsCheck(failed,board))
const accepted={board:moved,checked:true,accepted:start}
assert(!retainsCheck(accepted,board))
const draft={board,checked:false,accepted:start}
assert(retainsCheck(draft,moved))
assert(!retainsCheck(draft,{...start,nodes:[{...start.nodes[0],positions:[2]}]}))
assert(!retainsCheck({...draft,accepted:null},moved))
