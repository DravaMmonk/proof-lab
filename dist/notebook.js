import {assess,localId,validate} from './proof.js'
import {playableTask} from './lessons.js'
import {taskKey,solved} from './progress.js'

// A sketch is the reachable proof only. Source ports and goal connections
// belong to the original exercise and must never cross a task boundary.
export function sketch(board,task){
  const byId=new Map(board.nodes.map(n=>[n.id,n])),seen=new Set(),nodes=[],links={}
  function visit(id){
    const node=byId.get(id)
    if(!node||seen.has(id))return
    seen.add(id)
    for(const [port,src] of Object.entries(board.links)){
      if(!port.startsWith(id+'.')||src.startsWith('s'))continue
      visit(src)
      links[port]=src
    }
    nodes.push({id,kind:node.kind})
  }
  task.cases[0].goals.forEach((_,i)=>visit(board.links['t'+i+'.0']))
  return {nodes,links}
}

export function entries(state,levels,current){
  const result=[]
  for(const [index,level] of levels.entries()){
    if(index>current)break
    for(const [i,base] of level.tasks.entries()){
      if(!solved(state,level,base)||base.config.assessment==='subgoals')continue
      const key=taskKey(level,base),t=playableTask(base,state.done)
      // Old saves can contribute only an actual, still valid personal solution.
      const choices=[state.notebook?.[key],...(state.sets[key]?.saves||[]).filter(s=>!s.reference)]
      for(const slot of choices){
        if(!slot||!validate(slot.board,t))continue
        const checks=t.cases.map(c=>assess(slot.board,c))
        if(!checks.every(r=>r.pass))continue
        const shape=sketch(slot.board,t)
        if(shape.nodes.length)result.push({key,index,level,i,t,shape,checks,name:slot.name})
        break
      }
    }
  }
  return result.reverse()
}

export function insertSketch(board,lesson,entry,current){
  const {nodes,links}=entry.shape
  if(entry.index>=current)return {reason:'只能在后续关卡复用'}
  if(!lesson.canAdd)return {reason:'本关不可添加元件'}
  if(nodes.some(n=>!lesson.tools.includes(n.kind)))return {reason:'包含本关不可用的元件'}
  if(board.nodes.length+nodes.length>48)return {reason:'放入后会超过 48 个元件'}
  const next=structuredClone(board),ids=new Map()
  for(const n of nodes){
    const id='p'+next.uid++
    ids.set(n.id,id)
    if(n.kind==='bind')ids.set(localId(n.id),localId(id))
    next.nodes.push({kind:n.kind,id})
  }
  for(const [port,src] of Object.entries(links)){
    const [to,input]=port.split('.')
    if(!ids.has(src)||!ids.has(to))return {reason:'局部变量缺少对应的抽象'}
    next.links[ids.get(to)+'.'+input]=ids.get(src)
  }
  if(!validate(next,lesson))return {reason:'该结构不适用于本关'}
  return {next,focus:ids.get(nodes.at(-1).id)}
}

// A shared subproof can use a local only if every consumer is inside its scope.
// Propagate intersections until stable. Each update removes at least one local.
export function obligations(result){
  const {ir,ports}=result
  const graph=new Map(ir.nodes.map(n=>[n.id,n])),scope=new Map(),queue=[],holes=[]
  function send(id,env){
    if(!graph.has(id))return
    const old=scope.get(id)
    const next=old?old.filter(k=>env.includes(k)):env
    if(old&&old.length===next.length)return
    scope.set(id,next)
    queue.push(id)
  }
  for(const goal of ir.goals){
    if(goal.root)send(goal.root,[])
    else holes.push({port:goal.id+'.0',type:goal.statement,locals:[]})
  }
  const inside=(n,env)=>n.binds?[...env,n.binds]:env
  for(let i=0;i<queue.length;i++){
    const id=queue[i],n=graph.get(id)
    for(const src of n.args)send(src,inside(n,scope.get(id)))
  }
  for(const [id,env] of scope){
    const n=graph.get(id)
    n.args.forEach((src,j)=>{
      if(src)return
      const port=id+'.'+j
      holes.push({port,type:ports[port].type,locals:inside(n,env)})
    })
  }
  return holes
}
