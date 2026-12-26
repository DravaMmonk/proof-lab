import {assessTask,validate,choiceSource} from '../core/proof.js'
import {program} from '../core/creations.js'
import {parts,derived} from '../core/components.js'
import {playableTask} from './lessons.js'
import {taskKey,solved} from './progress.js'

// Rebuild from submitted boards in course order. A completion flag or an
// unlocked chapter cannot stand in for an implementation.
const keyOf=({level,task})=>level+'@'+task
export const findResult=(library,origin)=>library.results.get(keyOf(origin))
export function usesPreview(ir,library){
  return ir.rules.some(k=>library.parts.get(k)?.reference)||
    ir.given.some(g=>ir.used.includes(g.id)&&g.origins?.some(o=>findResult(library,o)?.reference))
}

export function withLibrary(task,state,library){
  const current=playableTask(task,state.done,library.parts)
  const blocked={},classical=[],programs={}
  const constructive=task.config.components.disabled?.includes('em')
  const forbidden='本关禁用排中律，不能间接引用。'
  // A restricted tray may omit a part used inside another earned definition.
  for(const [kind,entry] of library.parts)if(entry.program)programs[kind]=entry.program
  for(const kind of current.tools){
    if(!derived.includes(kind))continue
    const entry=library.parts.get(kind)
    if(!entry)blocked[kind]='请先完成「'+parts[kind][0]+'」的来源任务。'
    else if(entry.classical&&constructive)blocked[kind]=forbidden
    else if(entry.classical)classical.push(kind)
  }
  const cases=current.cases.map(c=>{
    const given=c.given.map(g=>{
      if(!g.origins)return g
      const dependencies=g.origins.map(o=>findResult(library,o))
      if(dependencies.some(e=>!e))return {...g,blocked:'请先完成「'+(g.label||'前置成果')+'」的来源任务。'}
      const classical=dependencies.some(e=>e.classical)
      if(classical&&constructive)return {...g,blocked:forbidden}
      return {...g,classical,reference:dependencies.some(e=>e.reference)}
    })
    return {...c,given,blocked,classical,...(c.behavior?{programs}:{})}
  })
  return {...current,cases,blocked}
}

export function savedSubmission(state,level,task){
  if(!solved(state,level,task)||task.config.assessment==='subgoals')return
  const slot=state.notebook?.[taskKey(level,task)]
  if(slot&&!slot.reference&&validate(slot.board,task))return slot
}

export function personalSolution(state,level,task){
  const slot=savedSubmission(state,level,task)
  if(!slot)return
  const check=assessTask(slot.board,task,task.cases[task.creationCase??0])
  if(check.pass)return {slot,check}
}

export function buildLibrary(lessons,state,limit=lessons.length-1){
  const library={parts:new Map(),results:new Map()}
  for(let index=0;index<=limit;index++){
    const level=lessons[index]
    for(const base of level.tasks){
      const kind=base.config.creates
      if(!kind&&!base.citedBy)continue
      if(!state.developer&&!solved(state,level,base))continue
      const task=withLibrary(base,state,library)
      let solution=personalSolution(state,level,task)
      if(!solution&&state.developer){
        const board=base.config.referenceAnswer
        const check=assessTask(board,task,task.cases[task.creationCase??0])
        if(check.pass)solution={check,reference:true}
      }
      if(!solution)continue
      const {ir}=solution.check
      const reference=!!solution.reference||usesPreview(ir,library)
      const entry={...solution,index,level,task:base,reference,classical:!!choiceSource(ir)}
      library.results.set(keyOf({level:level.id,task:base.taskId}),entry)
      if(!kind)continue
      if(!state.done.includes(index)&&solution.slot&&state.previousWorkshops?.includes(level.id))entry.retained=true
      if(!state.developer&&!state.done.includes(index)&&!entry.retained)continue
      if(base.taskKind!=='proof')entry.program=program(ir)
      library.parts.set(kind,entry)
    }
  }
  return library
}
