import assert from 'node:assert/strict'
import {submission} from '../dist/board/submission.js'
import {lessons} from './helpers/course.mjs'

for(const level of lessons)for(const lesson of level.tasks){
  const board=structuredClone(lesson.config.referenceAnswer)
  const task=lesson.cases[0]
  const input={lesson:{...lesson,optional:level.optional},task,board,report:{pass:true}}
  assert.equal(submission(input).state,'ready')
  assert.equal(submission({...input,checked:true}).state,'pass')
  assert.equal(submission({...input,busy:1}).state,'busy')
  assert.equal(submission({...input,checked:true,report:{pass:false}}).state,'fail')
  for(const i of task.goals.keys()){
    const key='t'+i+'.0',source=board.links[key]
    assert(source)
    delete board.links[key]
    const action=submission({...input,report:{pass:false}})
    assert.equal(action.state,level.optional?'skip':'incomplete',level.id)
    if(!level.optional)assert.deepEqual(action.missing,['t'+i])
    board.links[key]=source
    assert.equal(submission(input).state,'ready')
  }
}
