import {component} from '../core/components.js'
import {escapesScope,loop,typeConflicts} from '../core/proof.js'

const owner=key=>key.split('.')[0]

// Derive short-lived focus from the active save's undo trail. No extra state
// survives a task switch, a reset, or an undo.
export function recentFocus(board,undo,mode){
  const focus=new Map()
  for(const [age,prev] of undo.slice(-3).reverse().entries()){
    const changed=Object.keys({...prev.links,...board.links}).filter(k=>prev.links[k]!==board.links[k])
    const added=board.nodes.filter(n=>!prev.nodes.some(p=>n.id===p.id))
    const ids=changed.length?changed.flatMap(k=>[owner(k),board.links[k]??prev.links[k]])
      :added.map(n=>n.id)
    if(!ids.length){
      const old=prev.pos[mode]??{}
      const moved=Object.entries(board.pos[mode]??{}).filter(([id,[x,y]])=>old[id]&&(old[id][0]!==x||old[id][1]!==y))
      if(moved.length===1)ids.push(moved[0][0])
    }
    for(const id of ids)if(!focus.has(id))focus.set(id,(3-age)*(added.length?1:3))
    board=prev
  }
  return focus
}

// Try only immediate neighbours of the new card. Keep a few alternatives
// because individually valid inputs may impose incompatible types together.
export function trayIntent(board,task,ports,{port,selected,recent=new Map(),states,values}){
  const {kind,id}=board.nodes.at(-1)
  const used=new Set(Object.values(board.links))
  const ranked=ports.filter(p=>!board.links[p.key]).map(p=>{
    const key=p.key,node=owner(key),input=key.includes('.')
    const known=input?states[key]==='awaiting'||node.startsWith('t')
      :!/[?…]/.test(values[node]?.type??'?')
    const focus=key===port?100:node===selected?20:recent.get(node)??0
    const weight=focus+(known?6:1)+(p.visible?4:0)+(used.has(key)?-5:0)
    return {...p,node,input,weight,focus,known}
  }).sort((a,b)=>b.weight-a.weight||a.along-b.along)
  const sources=ranked.filter(p=>!p.input).slice(0,6)
  const sinks=ranked.filter(p=>p.input).slice(0,6)
  let plans=[{links:board.links,matches:[],score:0}]
  function extend(candidates,socket){
    const next=[...plans]
    for(const plan of plans)for(const p of candidates){
      const reuse=plan.matches.includes(p)
      const src=socket?p.key:id,key=socket??p.key
      if(loop(plan.links,src,owner(key)))continue
      const links={...plan.links,[key]:src}
      const trial={...board,links}
      if(escapesScope(trial)||!task.independent&&Object.keys(typeConflicts(trial,task)).length)continue
      next.push({links,matches:reuse?plan.matches:[...plan.matches,p],score:plan.score+(reuse?1:p.weight)})
    }
    plans=next.sort((a,b)=>b.score-a.score).slice(0,4)
  }
  component(kind,task)[3].forEach((_,i)=>extend(sources,id+'.'+i))
  extend(sinks,null)
  const matches=plans[0].matches
  const explicit=ranked.find(p=>p.key===port)
  const sink=matches.find(p=>p.input)
  // Follow intermediate results forward, or work back from a specific branch.
  const result=matches.find(p=>!p.input&&p.node.startsWith('p')&&p.known)
  const branch=sink&&(states[sink.key]==='awaiting'||task.goals.length>1)
  const continuation=result&&(!sink||sink.node.startsWith('t'))?result:null
  const primary=explicit??matches.find(p=>p.node===selected)
    ??matches.filter(p=>p.focus>0).sort((a,b)=>b.focus-a.focus)[0]
    ??continuation??(branch&&!result?sink:matches[0])
    ??ranked.find(p=>!used.has(p.key))
  if(!primary)return null
  const byKey=new Map(ports.map(p=>[p.key,p]))
  const leads=[]
  for(const [input,source] of Object.entries(board.links)){
    const a=byKey.get(source),b=byKey.get(input)
    if(a&&b)leads.push([a,b])
  }
  const parallel=primary.input&&ports.some(p=>p.key!==primary.key&&p.key.includes('.')&&
    (owner(p.key)===primary.node||primary.node.startsWith('t')&&p.key.startsWith('t')))
  return {primary,matches,leads,parallel,explicit:!!explicit}
}

// Approximate crossings with endpoint segments. The rendered wire samples
// still determine whether a card would cover an existing curve.
function crosses(x,y,p,a,b){
  const side=q=>(p.x-x)*(q.y-y)-(p.y-y)*(q.x-x)
  if(side(a)*side(b)>=0)return false
  const dx=b.x-a.x,dy=b.y-a.y
  return (dx*(y-a.y)-dy*(x-a.x))*(dx*(p.y-a.y)-dy*(p.x-a.x))<0
}

export function placementGuide({primary,matches,leads,parallel,explicit},phone,part,preferred){
  const depth=phone?part.h:part.w
  const nearby=matches.filter(p=>p.visible||p===primary)
  const cross=p=>phone?p.x:p.y
  const mean=nearby.reduce((sum,p)=>sum+cross(p),0)/Math.max(1,nearby.length)
  const aim=[...preferred]
  if(!explicit&&nearby.length>1)aim[phone?0:1]=(cross(primary)+mean)/2
  function cost(x,y){
    let total=0
    for(const p of nearby){
      const forward=((phone?y:x)-p.along)*(p.input?-1:1)
      const backtrack=Math.max(0,depth/2-forward)
      const crossing=leads.some(([a,b])=>crosses(x,y,p,a,b))
      total+=Math.hypot(x-p.x,y-p.y)+backtrack+(crossing?depth/2:0)
    }
    const distance=Math.hypot(x-aim[0],y-aim[1])
    return distance*(explicit?3:1)+total/Math.max(1,nearby.length)*.45
  }
  return {aim,cost,explicit,parallel}
}
