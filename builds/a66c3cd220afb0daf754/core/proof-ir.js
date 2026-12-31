// One case per graph. IDs are stable references, never variable display names.
// null is an open input. Layout and save metadata deliberately stay outside.
import {programsUsed} from './creations.js'
import {component} from './components.js'
export const localId=id=>'l'+id.slice(1)
export function lower(board,task){
  const nodes=board.nodes.map(({id,kind,positions})=>{
    const args=component(kind,task)[3].map((_,i)=>board.links[id+'.'+i]??null)
    const binds=kind==='bind'?localId(id):kind.startsWith('bind')?'s'+kind.slice(4):null
    const blocked=task.blocked?.[kind]
    return {id,op:binds?'bind':kind,args,binds,...(positions?{positions:[...positions]}:{}),
      ...(blocked?{blocked}:{}),...(task.classical?.includes(kind)?{classical:true}:{})}
  })
  return {
    format:'qed.proof',version:1,context:task.context||'',
    assessment:task.assessment||'proof',behavior:task.behavior||null,
    ...(task.workshop?{workshop:task.workshop}:{}),
    ...(task.independent?{independent:true}:{}),
    ...(task.sample?{sample:task.sample}:{}),
    ...(task.programs?{programs:programsUsed(nodes,task.programs)}:{}),
    ...(task.symbols?{symbols:task.symbols}:{}),
    ...(task.laws?{laws:task.laws}:{}),
    given:task.given.map((g,i)=>({id:'s'+i,...g,local:!!g.local,constant:!!g.constant})),
    nodes,goals:task.goals.map((statement,i)=>({id:'t'+i,statement,root:board.links['t'+i+'.0']??null}))
  }
}

// Intern types to keep shared unification variables and avoid expanding a DAG
// into an exponential tree. No mutable solver links escape the checking pass.
export function annotate(graph,values,defs,goals,results){
  const types=[],seen=new Map(),facts={}
  function type(t){
    while(t.link)t=t.link
    if(seen.has(t))return seen.get(t)
    const index=types.length
    seen.set(t,index)
    const entry={op:t.op}
    types.push(entry)
    if(t.text!=null)entry.text=t.text
    else if(t.body)Object.assign(entry,{name:t.name,dom:type(t.dom),body:type(t.body)})
    else Object.assign(entry,{left:type(t.left),right:type(t.right)})
    if(t.op==='meta')entry.prop=!!t.prop
    return index
  }
  for(const [id,v] of Object.entries(values)){
    const d=defs.get(id)
    facts[id]={valid:!v.msg,type:type(v.ty),free:[...v.scope],...(d?{inputs:d.inputs.map(p=>type(p.ty))}:{name:v.term})}
    if(d?.motive)facts[id].motive={name:d.motive.name,body:type(d.motive.body)}
  }
  const reachable=new Set()
  function visit(id){
    if(!id||reachable.has(id))return
    reachable.add(id)
    const node=defs.get(id)?.node
    if(node){node.args.forEach(visit);visit(node.binds)}
  }
  const targets=graph.goals.map((goal,i)=>{
    visit(goal.root)
    return {...goal,type:type(goals[i]),status:results[i].pass?'accepted':results[i].empty?'open':'invalid'}
  })
  const rules=[...new Set(graph.nodes.filter(n=>reachable.has(n.id)).map(n=>n.op))]
  return {...graph,goals:targets,types,facts,rules,used:[...reachable],
    verification:{local:results.every(r=>r.pass),lean:'unchecked'}}
}

// Reconstruct immutable type trees on demand, sharing repeated subexpressions.
export function typeReader(types){
  const cache=[]
  function type(i){
    if(cache[i])return cache[i]
    const t=types[i],v=cache[i]={...t}
    if(t.body!=null)Object.assign(v,{body:type(t.body),dom:type(t.dom)})
    else if(t.left!=null)Object.assign(v,{left:type(t.left),right:type(t.right)})
    return v
  }
  return type
}
