import {assess} from '../core/proof.js'
import {circuitReadings} from '../core/computation.js'
import {observe} from '../core/workshop/experiment.js'

// One evaluation per graph. The input table and every card share the same
// environment, including local parameters of functions under construction.
const cache=new WeakMap()
export function measurements(ir){
  if(!ir.workshop)return []
  if(cache.has(ir))return cache.get(ir)
  const ids=Object.keys(ir.facts)
  const rows=observe(ir,ids)
  const samples=rows.map(([label,...values])=>{
    const current=new Map(ids.map((id,i)=>[id,values[i]]))
    const outputs=values.slice(ids.length)
    outputs.forEach((v,i)=>current.set('t'+i,v))
    return {label,current,outputs}
  })
  cache.set(ir,samples)
  return samples
}

// Construction cases each have a different graph. Definitions share one
// graph across the calls in the table, as do workshop measurements.
export function readings(lesson,report){
  if(report.ir.workshop)return measurements(report.ir)
  if(lesson.taskKind==='proof')return []
  if(!cache.has(report.ir))cache.set(report.ir,circuitReadings(report))
  return cache.get(report.ir)
}

// The board measures all construction cases. Reuse those reports when
// reading intermediate results, including cases that have not passed.
const constructions=new WeakMap()
export function constructionReports(lesson,board,task,report){
  if(!constructions.has(report)){
    constructions.set(report,new Map(lesson.cases.map(c=>[c,c===task?report:assess(board,c)])))
  }
  return constructions.get(report)
}

export function observationRows(lesson,board,task,report,watched){
  if(!watched.size)return []
  const samples=task.workshop||lesson.taskKind==='definition'?readings(lesson,report):
    Array.from(constructionReports(lesson,board,task,report).values(),r=>readings(lesson,r)[0])
  return Array.from(watched,([id,name])=>({name,watch:id,
    values:samples.map(s=>s?.current.get(id)??'—')}))
}
