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

// Replay on demand. Static readings include unconnected cards, while events
// come only from the player's actual output calls, never the reference board.
export function caseObservation({lesson,task,report,caseIndex}){
  const index=task.workshop||lesson.taskKind==='definition'?caseIndex:0
  const {label,current}=readings(lesson,report)[index]
  const events=[]
  if(task.workshop)observe(report.ir,[],undefined,{label,events})
  else circuitReadings(report,{index,events})
  const nodes=new Map(report.ir.nodes.map(n=>[n.id,n]))
  const frames=[]
  function show(text,values,phase='',focus=text){
    frames.push({text,values,phase,focus})
  }
  for(const event of events){
    const {id,items,base,steps,value}=event
    if(!items){
      show(value,[[id,value]])
      continue
    }
    const [initial,step]=nodes.get(id).args
    const first=nodes.get(step),second=nodes.get(first?.args[0]),body=nodes.get(second?.args[0])
    // Only use infix notation for the matching wiring. A length fold, a
    // swapped step or an unfinished circuit must not masquerade as a sum.
    const sum=first?.binds&&second?.binds&&body?.op==='addNat'&&body.args[0]===first.binds&&body.args[1]===second.binds
    function expression(depth,tail){
      return items.slice(0,depth).reduceRight((r,x)=>sum?x+' + '+r:'ƒ('+x+', '+r+')',tail)
    }
    // Show the base once, at the empty tail where it is used.
    const previous=frames.at(-1)
    if(previous?.phase===''&&previous.values[0][0]===initial&&previous.text===base)frames.pop()
    for(let i=0;i<=items.length;i++){
      const xs='['+items.slice(i).join(', ')+']'
      show(expression(i,xs),i&&first?.binds?[[first.binds,items[i-1]]]:[],'↓',xs)
    }
    show(expression(items.length,base),items.length?[[initial,base]]:[[initial,base],[id,base]],'→',base)
    steps.forEach(({value,readings},i)=>{
      const values=readings.filter(r=>r.value!=null).map(r=>[r.id,r.value])
      show(expression(items.length-i-1,value),[...values,[id,value]],'↑',value)
    })
  }
  if(!frames.length){
    for(const [id,value] of current)if(!id.startsWith('t')&&value!=='—')show(value,[[id,value]])
  }
  report.ir.goals.forEach(({id,root})=>{
    const value=current.get(id)??'—'
    const last=frames.at(-1)
    if(last?.text===value&&last.values.some(([key])=>key===root)){
      last.values.push([id,value])
    }else show(value,root?[[root,value],[id,value]]:[[id,value]],'=')
  })
  return {current,frames}
}
