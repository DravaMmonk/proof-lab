import assert from 'node:assert/strict'
import {submission} from '../dist/board/submission.js'
import {lessons} from './helpers/course.mjs'

for(const level of lessons)for(const lesson of level.tasks){
  const board=structuredClone(lesson.config.referenceAnswer)
  const task=lesson.cases[0]
  const input={lesson:{...lesson,optional:level.optional},task,board,report:{pass:true}}
  const initial=structuredClone(lesson.start)
  const state=()=>submission({...input,board:initial}).state
  const expected=level.optional?'skip':'ready'
  assert.equal(state(),expected,level.id)
  initial.pos.phone={t0:[20,30]}
  initial.uid++
  initial.nodes.reverse()
  initial.links=Object.fromEntries(Object.entries(initial.links).reverse())
  assert.equal(state(),expected)
  initial.nodes.push({id:'p'+initial.uid++,kind:'app'})
  assert.equal(state(),'ready')
  initial.nodes.pop()
  assert.equal(state(),expected)
  const socket='t0.0'
  if(initial.links[socket])delete initial.links[socket]
  else initial.links[socket]='s0'
  assert.equal(state(),'ready')
  assert.equal(submission(input).state,'ready')
  assert.equal(submission({...input,checked:true}).state,'pass')
  assert.equal(submission({...input,busy:1}).state,'busy')
  assert.equal(submission({...input,checked:true,report:{pass:false}}).state,'fail')
  for(const i of task.goals.keys()){
    const key='t'+i+'.0',source=board.links[key]
    assert(source)
    delete board.links[key]
    const action=submission({...input,report:{pass:false}})
    if(!level.optional||board.nodes.length!==lesson.start.nodes.length)assert.equal(action.state,'ready',level.id)
    board.links[key]=source
    assert.equal(submission(input).state,'ready')
  }
}

const start={nodes:[{id:'p0',kind:'subst',positions:[1]}],links:{'p0.0':'s0','t0.0':'p0'}}
const board=structuredClone(start)
const state=()=>submission({lesson:{optional:true,start,taskKind:'proof'},board}).state
assert.equal(state(),'skip')
board.nodes[0].positions=[2]
assert.equal(state(),'ready')
board.nodes[0].positions=[1]
board.links['p0.0']='s1'
assert.equal(state(),'ready')
delete board.links['t0.0']
assert.equal(state(),'ready')
