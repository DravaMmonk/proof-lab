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

// Keep socket assignments through the search. Limit successful alternatives,
// not the number of ports examined before checking their types.
function planCard(board,task,{kind,id},sources,sinks,checkTypes){
  let plans=[{links:board.links,matches:[],routes:[],score:0}]
  function extend(candidates,socket){
    const next=[...plans]
    for(const plan of plans){
      let accepted=0
      const reverse=p=>!socket&&plan.matches.some(q=>q.along>=p.along&&q.node.startsWith('p'))
      const weight=p=>p.weight-(reverse(p)?5:0)
      const ordered=socket?candidates:[...candidates].sort((a,b)=>weight(b)-weight(a))
      for(const p of ordered){
        const reuse=plan.matches.includes(p)
        const src=socket?p.key:id,key=socket??p.key
        if(loop(plan.links,src,owner(key)))continue
        const links={...plan.links,[key]:src}
        const trial={...board,links}
        if(escapesScope(trial)||checkTypes&&Object.keys(typeConflicts(trial,task)).length)continue
        next.push({links,matches:reuse?plan.matches:[...plan.matches,p],
          routes:[...plan.routes,{port:p,socket:socket??id}],score:plan.score+(reuse?1:weight(p))})
        if(++accepted===4)break
      }
    }
    plans=next.sort((a,b)=>b.score-a.score).slice(0,4)
  }
  component(kind,task)[3].forEach((_,i)=>extend(sources,id+'.'+i))
  extend(sinks,null)
  return plans[0]
}

export function trayIntent(board,task,ports,{port,selected,recent=new Map(),states,values,links=board.links,hard=false}){
  const added=board.nodes.at(-1)
  const used=new Set(Object.values(board.links))
  const ranked=ports.filter(p=>!board.links[p.key]).map(p=>{
    const key=p.key,node=owner(key),input=key.includes('.')
    const known=input?states[key]==='awaiting'||node.startsWith('t')
      :!/[?…]/.test(values[node]?.type??'?')
    const focus=key===port?100:node===selected?20:recent.get(node)??0
    const weight=focus+(known?6:1)+(p.visible?4:0)+(used.has(key)?-5:0)
    return {...p,node,input,weight,focus,known}
  }).sort((a,b)=>b.weight-a.weight||a.along-b.along)
  const sources=ranked.filter(p=>!p.input)
  const sinks=ranked.filter(p=>p.input)
  // Use the same conflict-free projection as the port labels. Keep the real
  // occupied sockets, drawn wires and saved board untouched.
  const trial={...board,links}
  const checkTypes=!hard&&!task.independent
  let plan=planCard(trial,task,added,sources,sinks,checkTypes)
  const previous=board.nodes.at(-2)
  const output=previous&&sources.find(p=>p.node===previous.id)
  // Reconstruct one unfinished neighbour without committing any links.
  // Try its missing branch, a parallel goal, or a continuation of its output.
  let inferred=links
  if(checkTypes&&!port&&!selected&&output?.focus&&!used.has(output.key)&&
      (!output.known||previous.kind===added.kind&&task.goals.length>1)&&
      !Object.keys(board.links).some(k=>owner(k)===output.node)){
    const inputs=component(previous.kind,task)[3]
    const goals=sinks.filter(p=>p.node.startsWith('t'))
    const others=sources.filter(p=>p!==output)
    const prior=planCard(trial,task,previous,others.filter(p=>p.known),goals,true)
    const projected={...trial,links:prior.links}
    const goal=prior.matches.find(p=>p.input)
    if(goal){
      const available=sinks.filter(p=>!prior.links[p.key])
      const branch=planCard(projected,task,added,others,available,true)
      if(branch.matches.some(p=>p.input&&(p.node===output.node||p.node.startsWith('t')))){
        plan=branch
        inferred=prior.links
      }
    }else if(inputs.length&&prior.routes.length===inputs.length){
      const result={...output,known:true,weight:output.weight+5}
      const chain=planCard(projected,task,added,[result,...others],sinks.filter(p=>p.node!==output.node),true)
      if(chain.matches.includes(result)&&chain.score>plan.score)plan=chain
    }
  }
  const {matches,routes}=plan
  const explicit=matches.find(p=>p.key===port)
  const sink=matches.find(p=>p.input)
  const result=matches.find(p=>!p.input&&p.node.startsWith('p')&&p.known)
  const branch=sink&&(states[sink.key]==='awaiting'||task.goals.length>1)
  const continuation=result&&(!sink||sink.node.startsWith('t'))?result:null
  const primary=explicit??matches.find(p=>p.node===selected)
    ??matches.filter(p=>p.focus>0).sort((a,b)=>b.focus-a.focus)[0]
    ??continuation??(branch&&!result?sink:matches[0])
    ??ranked.find(p=>p.key!==port&&!used.has(p.key))
  if(!primary)return null
  const byKey=new Map(ports.map(p=>[p.key,p]))
  const leads=[]
  for(const [input,source] of Object.entries(board.links)){
    const a=byKey.get(source),b=byKey.get(input)
    if(a&&b)leads.push([a,b])
  }
  const parallel=primary.input&&sinks.some(p=>p!==primary&&
    (p.node===primary.node||primary.node.startsWith('t')&&p.node.startsWith('t')))
  return {primary,matches,routes,leads,parallel,inferred,explicit:!!explicit}
}

// Approximate crossings with endpoint segments. The rendered wire samples
// still determine whether a card would cover an existing curve.
function crosses(x,y,p,a,b){
  const side=q=>(p.x-x)*(q.y-y)-(p.y-y)*(q.x-x)
  if(side(a)*side(b)>=0)return false
  const dx=b.x-a.x,dy=b.y-a.y
  return (dx*(y-a.y)-dy*(x-a.x))*(dx*(p.y-a.y)-dy*(p.x-a.x))<0
}

export function placementGuide(intent,phone,part,preferred,sockets=new Map()){
  const {primary,routes,leads,parallel,explicit}=intent
  const depth=phone?part.h:part.w
  const cross=phone?'x':'y'
  const nearby=routes.filter(r=>r.port.visible||r.port===primary).map(({port,socket})=>{
    const offset=sockets.get(socket)??{x:0,y:0}
    return {port,offset,center:port[cross]-offset[cross]}
  })
  const aim=[...preferred]
  const main=nearby.find(r=>r.port===primary)
  if(main){
    const mean=nearby.reduce((sum,r)=>sum+r.center,0)/nearby.length
    const i=phone?0:1
    aim[i]=explicit?aim[i]-main.offset[cross]:(main.center+mean)/2
  }
  function cost(x,y){
    let total=0
    for(const {port:p,offset} of nearby){
      const u=x+offset.x,v=y+offset.y
      const forward=((phone?v:u)-p.along)*(p.input?-1:1)
      const crossing=leads.some(([a,b])=>crosses(u,v,p,a,b))
      total+=Math.hypot(u-p.x,v-p.y)+3*Math.max(0,-forward)+(crossing?depth*2:0)
    }
    const distance=Math.hypot(x-aim[0],y-aim[1])
    return distance*(explicit?3:1)+total/Math.max(1,nearby.length)*.45
  }
  return {aim,cost,explicit,parallel}
}
