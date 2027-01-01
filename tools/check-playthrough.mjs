// Exercise the shipped course through the player submission and restore APIs.
// This is deliberately slower than compiling a library of completed answers.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {course} from '../dist/course/lessons.js'
import {taskKey,canEnter,taskStatus,routeProgress} from '../dist/course/progress.js'
import {buildLibrary,resumeCourse,submitSolution,withLibrary} from '../dist/course/library.js'
import {assessTask,validate} from '../dist/core/proof.js'

const file=new URL('../dist/generated/course.json',import.meta.url)
const {lessons,sources}=course(JSON.parse(readFileSync(file)))
const main=lessons.filter(l=>!l.optional)
const side=lessons.filter(l=>l.optional)
const keyOf=l=>taskKey(l,l.tasks[0])
const children=lessons.map((_,i)=>lessons.filter(l=>l.requires.includes(i)).map(keyOf))

function play(hard){
  const state={difficulty:hard?'hard':'normal',done:[],grants:[],taskAt:{},taskDone:[],notebook:{},sets:{}}
  const available=()=>new Set(lessons.flatMap((l,i)=>canEnter(state,lessons,i)?
    l.tasks.filter((_,j)=>taskStatus(state,l,j,true)==='ready').map(t=>taskKey(l,t)):[]))
  function reload(){
    const done=state.done.slice().sort((a,b)=>a-b),tasks=state.taskDone.slice().sort()
    resumeCourse(state,lessons)
    assert.deepEqual(state.done,done)
    assert.deepEqual(state.taskDone.slice().sort(),tasks)
  }
  let alternatives=0,forks=0
  reload()
  assert.deepEqual([...available()],[keyOf(main[0])])
  // Skip every detour on the first run. In directory order every optional
  // ingredient of an alternative solution should already have been earned.
  const sequence=hard?lessons:[...main,...side]
  for(const level of sequence){
    const i=lessons.indexOf(level)
    for(const [j,t] of level.tasks.entries()){
      const key=taskKey(level,t),before=available()
      assert(before.has(key),'Locked '+key)
      const active=withLibrary(t,state,buildLibrary(lessons,state,i))
      const check=b=>validate(b,active)&&assessTask(b,active).pass
      assert(!check(t.start),'Starter passes '+key)
      const {referenceAnswer,alternativeAnswer}=t.config
      assert(check(referenceAnswer),'Unsolvable '+key)
      const useAlternate=hard&&alternativeAnswer
      if(useAlternate){
        assert(check(alternativeAnswer),'Blocked alternative '+key)
        alternatives++
      }
      assert.deepEqual(submitSolution(state,lessons,i,active,useAlternate||referenceAnswer,'玩家解答'),[])
      const next=level.tasks[j+1]
      const opened=next?[taskKey(level,next)]:children[i]
      if(opened.length===2)forks++
      before.delete(key)
      assert.deepEqual(available(),new Set([...before,...opened]),'Unexpected change of doors after '+key)
    }
    if(level===main.at(-1)&&!hard){
      assert.equal(routeProgress(state,lessons).side.done,0)
      reload()
    }else if(state.done.length%50===0)reload()
  }
  reload()
  assert.equal(state.done.length,lessons.length)
  assert.equal(state.taskDone.length,lessons.flatMap(l=>l.tasks).length)
  assert.equal(available().size,0)
  const library=buildLibrary(lessons,state)
  assert.deepEqual(new Set(library.parts.keys()),new Set(sources.keys()))
  console.log(state.difficulty,{tasks:state.taskDone.length,forks,alternatives,parts:library.parts.size})
}
play(false)
play(true)
