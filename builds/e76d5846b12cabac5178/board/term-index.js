import {componentLabels} from '../course/lessons.js'
import {portGlyph,wireTerms} from './port-pattern.js'
import {givenName,notation} from './notation.js'
import {displayType} from '../core/proof.js'
// Display names only. Neither the proof graph nor the Lean printer uses them.
const sub=n=>String(n).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])
const includesName=(s,n)=>s.split(/[^\p{L}\p{N}_?']+/u).includes(n)
// Give each solver variable one identity across the board's full formulas.
export function slotIndex(ids=new Map(),roles=new Map()){
  const counts={'○':0,'□':0,'◇':0}
  for(const slot of ids.values()){
    const kind=slot[0] in counts?slot[0]:'○'
    counts[kind]=Math.max(counts[kind],Number(slot.slice(1)))
  }
  return value=>String(value).replace(/\?([APBxfh]?)[₀-₉]+/gu,(key,prefix)=>{
    const kind=prefix==='P'?'◇':prefix==='A'||prefix==='B'?'□':'○'
    if(!ids.has(key))ids.set(key,(roles.get(key)??(prefix==='f'?'◎':kind))+(++counts[kind]))
    return ids.get(key)
  })
}
export function visibleLocals(report,links){
  const {facts,types}=report.ir
  const used=new Set(Object.values(links))
  return Object.entries(report.locals).filter(([id,{owner}])=>{
    // Keep existing wires editable even when their type constraint disappears.
    if(used.has(id))return true
    const type=types[facts[owner].type]
    if(type.op!=='→')return true
    const from=types[type.left],to=types[type.right]
    // Two distinct placeholders still display the original □1 → □2.
    return from.op!=='meta'||to.op!=='meta'||from.text===to.text
  })
}
export function termIndex(task,board,res,visible,locals=visibleLocals(res,board.links),view=notation(task,res),labels=componentLabels(board.nodes,task)){
  visible??=view.visible
  const rows=new Map(),names={},formulas={}
  const add=(term,type,port,local=false,full=term)=>{
    type=displayType(type)
    const key=JSON.stringify([term,type])
    if(!rows.has(key))rows.set(key,{term,type,full,local,ports:new Set()})
    const row=rows.get(key)
    if(port)row.ports.add(port)
    return row
  }
  for(const [,vars,type] of task.context.matchAll(/\(([^():]+) : ([^()]+)\)/g))
    for(const n of vars.trim().split(/\s+/))add(n,type)
  task.given.forEach((g,i)=>{
    const id='s'+i
    names[id]=view.proofs.get(id)??givenName(g,visible.has(id))
    if(visible.has(id))formulas[id]=names[id]
    add(names[id],res.values[id].type,id,g.local,g.term)
  })
  for(const [id,l] of locals){
    names[id]=view.proofs.get(id)??l.name
    if(visible.has(id))formulas[id]=names[id]
    add(names[id],l.type,id,true)
  }
  let serial=0
  const hole=()=>'?'+sub(++serial)
  const read=visible.size&&wireTerms(res.ir,72,names,labels)
  const binders=new Set(res.ir.nodes.filter(n=>n.binds).map(n=>n.id))
  for(const {id} of board.nodes){
    const v=res.values[id],term=v.term
    if(view.proofs.has(id))names[id]=view.proofs.get(id)
    else if(visible.has(id)&&term&&!v.msg)names[id]=formulas[id]=read(id)
    else if(!term)names[id]=hole()
    else names[id]=term.length<=12&&term!=='…'?term:labels.get(id)
    if(!v.msg||v.empty)add(names[id],v.type,id,v.scope.size>0,formulas[id]||term||names[id])
  }
  for(const [id,p] of Object.entries(res.ports)){
    const src=board.links[id],v=res.values[src]
    names[id]=names[src]||p.name
    if(!src||!v?.msg||v.empty)add(names[id],v?.type||p.type,id,src?!!v?.scope.size:binders.has(id.split('.')[0]),v?.term||names[id])
  }
  const goals=task.goals.map((type,i)=>{
    const id='t'+i+'.0',src=board.links[id],v=res.values[src]
    if(!src){
      names[id]=hole()
      add(names[id],type,id)
    }
    else if(!v.msg||v.empty)add(names[src],v.type,id,v.scope.size>0,v.term||names[src])
    return {type,id}
  })
  const entries=[...rows.values()]
  for(const r of entries)for(const meta of r.type.match(/\?[APB][₀-₉]+/gu)||[])
    add(meta,meta[1]==='P'?'Prop':'Type')
  for(const r of rows.values()){
    if(r.ports.size)continue
    for(const other of entries)if(includesName(other.type,r.term))
      for(const k of other.ports)r.ports.add(k)
    for(const g of goals)if(includesName(g.type,r.term))r.ports.add(g.id)
  }
  const roles=new Map()
  for(const [key,term] of Object.entries(names)){
    if(!/^\?[fx]?[₀-₉]+$/u.test(term))continue
    const [id,index]=key.split('.')
    const glyph=portGlyph(res.ir,id,index)
    if(glyph!=='○')roles.set(term,glyph)
  }
  const slots=slotIndex(new Map(),roles)
  for(const row of rows.values())slots(row.term+' : '+row.type)
  return {names,formulas,slots,rows:[...rows.values()].sort((a,b)=>Number(a.local)-Number(b.local))}
}
