import {observe} from '../core/workshop/experiment.js'

// One evaluation per graph. The input table and every card share the same
// environment, including local parameters of functions under construction.
const cache=new WeakMap()
export function measurements(ir){
  if(cache.has(ir))return cache.get(ir)
  const ids=Object.keys(ir.facts)
  const rows=observe(ir,ids,32)
  const samples=rows.map(([label,...values])=>{
    const current=new Map(ids.map((id,i)=>[id,values[i]]))
    const outputs=values.slice(ids.length)
    outputs.forEach((v,i)=>current.set('t'+i,v))
    return {label,current,outputs}
  })
  cache.set(ir,samples)
  return samples
}
