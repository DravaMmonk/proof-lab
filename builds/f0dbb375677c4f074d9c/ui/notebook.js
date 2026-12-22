import {localId,validate} from '../core/proof.js'
import {buildLibrary,personalSolution,withLibrary,usesPreview} from '../course/library.js'
import {taskKey,solved} from '../course/progress.js'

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

export function entries(state,levels,current,library=buildLibrary(levels,state,current)){
  const result=[]
  for(const [index,level] of levels.entries()){
    if(index>current)break
    for(const [i,base] of level.tasks.entries()){
      if(!solved(state,level,base)||base.config.assessment==='subgoals')continue
      const key=taskKey(level,base),t=withLibrary(base,state,library)
      const solution=personalSolution(state,level,t)
      if(!solution||usesPreview(solution.check.ir,library))continue
      const shape=sketch(solution.slot.board,t)
      result.push({key,index,level,i,t,shape,check:solution.check,name:solution.slot.name})
    }
  }
  return result.reverse()
}

export function insertSketch(board,lesson,entry,current){
  const {nodes,links}=entry.shape
  if(entry.index>=current)return {reason:'只能在后续关卡复用'}
  if(!nodes.length)return {reason:'这份解法只用了题面卡片'}
  if(!lesson.canAdd)return {reason:'本关不可添加元件'}
  if(nodes.some(n=>!lesson.tools.includes(n.kind)||lesson.blocked?.[n.kind]))return {reason:'包含本关不可用的元件'}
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
