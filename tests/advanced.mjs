import assert from 'node:assert/strict'
import {lessons,atNumber} from './helpers/course.mjs'
import {advanced,advancedLevels,levelTags,starred} from '../dist/course/advanced.js'
import {submission} from '../dist/board/submission.js'
import {canEnter,missingPrerequisite,nextTutorial,nextUnfinished,tutorialProgress} from '../dist/course/progress.js'
import {pages} from '../dist/developer/curriculum.js'

// Every starred puzzle is skippable. Ordinary practice is skippable too.
const plan=pages(lessons)
assert.equal(lessons.filter(starred).length,advancedLevels.size)
const basics=[]
for(const level of lessons){
  const rank=advanced(level),tags=levelTags(level)
  const title=level.number+' '+level.name
  const outline=plan[level.config.series.id][1]
  assert.equal(outline.includes('<li>'+title+' ★'),!!rank,title)
  assert.equal(tags.includes('选做'),level.optional,title)
  assert.equal(tags.includes('基础教学'),!level.optional,title)
  assert.equal(level.optional,!level.config.tutorial,title)
  assert(!Object.hasOwn(level.config,'optional'),title)
  const i=lessons.indexOf(level)
  if(!level.optional){
    assert(canEnter({done:basics},lessons,i),title)
    if(basics.length)assert.equal(missingPrerequisite({done:basics.slice(0,-1)},lessons,i),basics.at(-1),title)
    basics.push(i)
  }
  // Never lock unrelated practice merely because an earlier exercise was skipped.
  for(const j of level.requires.filter(j=>lessons[j].optional)){
    const producer=lessons[j]
    const cited=producer.tasks.some(t=>t.citedBy?.some(ref=>ref.index===i))
    const used=level.tasks.some(t=>[...t.start.nodes,...t.config.referenceAnswer.nodes].some(n=>producer.rewards.includes(n.kind)))
    assert(cited||used,title+' ← '+producer.number)
    const state={done:level.ancestors.filter(k=>k!==j)}
    assert.equal(missingPrerequisite(state,lessons,i),j,title)
    assert(!canEnter(state,lessons,i),title)
  }
  for(const task of level.tasks){
    assert.equal(submission({lesson:task,board:task.start}).state==='skip',level.optional,title)
    assert.notEqual(submission({lesson:task,board:task.config.referenceAnswer}).state,'skip',title)
  }
  if(!rank)continue
  assert(level.optional,title)
  assert(rank.focus&&outline.includes(rank.focus),title)
  assert(tags.includes(rank.label),title)
  const prior=new Set(level.ancestors.flatMap(i=>[...lessons[i].unlock,...lessons[i].rewards]))
  const used=new Set(level.tasks.flatMap(t=>t.config.referenceAnswer.nodes.map(n=>n.kind)))
  if(rank.kind==='extension'){
    assert(prior.has(rank.part)&&used.has(rank.part),title)
  }else{
    assert.equal(rank.kind,'stage')
    assert([...used].filter(k=>prior.has(k)).length>=2,title)
  }
}

for(const [number,kind,skip] of [
  ['9-1',undefined,false],['9-8','stage',true],['10-5',undefined,true],
  ['10-15','stage',true],['63-7','stage',true],
  ['5-9','extension',true],['14-2','extension',true]
]){
  const lesson=atNumber(number)
  assert.equal(advanced(lesson)?.kind,kind,number)
  assert.equal(submission({lesson,board:lesson.start}).state==='skip',skip,number)
}
assert.equal(advanced(atNumber('5-9')).part,'subst')
assert.equal(lessons[nextUnfinished({done:basics},lessons,lessons.indexOf(atNumber('10-1')))].number,'10-5')
assert.equal(nextUnfinished({done:basics},lessons,lessons.length-1),-1)
for(const [from,to] of [['2-3','2-4'],['6-4','8-2'],['9-8','15-1']]){
  const i=lessons.indexOf(atNumber(from)),state={done:basics.filter(j=>j<i)}
  assert.equal(lessons[nextTutorial(state,lessons,i)].number,to)
}
assert.equal(nextTutorial({done:basics},lessons),-1)
const practiced=lessons.flatMap((l,i)=>l.optional?[i]:[])
assert.deepEqual(tutorialProgress({done:practiced,open:true,developer:true},lessons),{done:0,total:basics.length})
assert.deepEqual(tutorialProgress({done:basics},lessons),{done:basics.length,total:basics.length})
for(const [from,to] of [['2-2','2-3'],['9-7','9-8'],['9-8','10-1'],['3-14','3-15'],['5-9','5-10']]){
  const i=lessons.indexOf(atNumber(from))
  const done=lessons.slice(0,i+1).flatMap((l,j)=>l.optional?[]:[j])
  assert.equal(lessons[nextUnfinished({done},lessons,i)].number,to)
}
