import {displayType} from '../core/proof.js'
// Display names only. Neither the proof graph nor the Lean printer uses them.
const sub=n=>String(n).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])
const includesName=(s,n)=>s.split(/[^\p{L}\p{N}_?']+/u).includes(n)
// Give each solver variable one identity across the board's full formulas.
export function slotIndex(reserved=[],functions=new Set()){
  const ids=new Map(),used=new Set(reserved),counts={f:0,x:0,'□':0,'◇':0}
  function next(kind){
    if(kind==='□'||kind==='◇')return kind+(++counts[kind])
    const letters=kind==='f'?'fg':'xyzw'
    let name
    do{
      const i=counts[kind]++
      name=letters[i%letters.length]+(i<letters.length?'':sub(Math.floor(i/letters.length)))
    }while(used.has(name))
    return name
  }
  return value=>String(value).replace(/\?([APBxfh]?)[₀-₉]+/gu,(key,prefix)=>{
    const kind=prefix==='P'?'◇':prefix==='A'||prefix==='B'?'□':prefix==='f'||functions.has(key)?'f':'x'
    if(!ids.has(key))ids.set(key,next(kind))
    return ids.get(key)
  })
}
export function termIndex(task,board,res,rename=text=>text){
  const rows=new Map(),names={},aliases=new Map()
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
    names[id]=g.label||g.term
    add(names[id],g.type,id,g.local,g.term)
  })
  for(const [id,l] of Object.entries(res.locals)){
    names[id]=l.name
    if(!l.type.startsWith('?')||Object.values(board.links).includes(id))add(l.name,l.type,id,true)
  }
  let serial=0
  const functions=new Set()
  function hole(type){
    const key='?'+sub(++serial)
    if(['→','∀'].includes(res.ir.types[type].op))functions.add(key)
    return key
  }
  const binders=new Set(res.ir.nodes.filter(n=>n.binds).map(n=>n.id))
  for(const {id} of board.nodes){
    const v=res.values[id],term=v.term
    const key=term&&term!=='…'?term+' : '+v.type:id
    if(!aliases.has(key)){
      const compact=term?.replace(/^fun \(([^ ]+) : .+?\) => /,'λ $1. ')
      aliases.set(key,!term?hole(res.ir.facts[id].type):compact.length<=12&&term!=='…'?compact:'t'+sub(++serial))
    }
    names[id]=aliases.get(key)
    if(!v.msg||v.empty)add(names[id],v.type,id,v.scope.size>0,term||names[id])
  }
  for(const [id,p] of Object.entries(res.ports)){
    const src=board.links[id],v=res.values[src]
    names[id]=names[src]||p.name
    if(!src||!v?.msg||v.empty)add(names[id],v?.type||p.type,id,src?!!v?.scope.size:binders.has(id.split('.')[0]),v?.term||names[id])
  }
  const goals=task.goals.map((type,i)=>{
    const id='t'+i+'.0',src=board.links[id],v=res.values[src]
    if(!src){
      names[id]=hole(res.ir.goals[i].type)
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
  const slots=slotIndex(entries.map(row=>rename(row.term)),functions)
  for(const row of rows.values())slots(row.term+' : '+row.type)
  return {names,slots,rows:[...rows.values()].sort((a,b)=>Number(a.local)-Number(b.local))}
}
