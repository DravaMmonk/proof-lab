import {assess,escapesScope,loop,typeConflicts} from '../core/proof.js'

// Replay only the sockets involved in a conflict. A consumer fixes the
// requested result, then earlier premises constrain later ones.
function diagnose(board,task,conflicts){
  const invalid=new Set()
  const links={...board.links}
  const probe=()=>typeConflicts({...board,links},task)
  for(const [id,side] of Object.entries(conflicts)){
    const goal=id.startsWith('t')?id+'.0':null
    const owner=goal?links[goal]:id
    const consumers=()=>Object.keys(links).filter(k=>links[k]===id).sort()
    let keys=side==='output'?consumers():Object.keys(links).filter(k=>k.startsWith(owner+'.')).sort()
    const fails=()=>probe()[id]===side
    for(const k of keys)delete links[k]
    // If the empty constructor already fails, its consumer requires
    // an impossible result. Keep the premises and isolate that consumer.
    if(side==='input'&&fails()){
      for(const k of keys)links[k]=board.links[k]
      keys=goal?[goal]:consumers()
      for(const k of keys)delete links[k]
    }
    for(const k of keys){
      links[k]=board.links[k]
      if(fails()){
        invalid.add(k)
        delete links[k]
      }
    }
  }
  return {invalid,links}
}

export const stateLabels={invalid:'接线冲突',filled:'已填入',pending:'上游待完成',preview:'代换预览',open:'待定',awaiting:'待填入'}

export function portState(board,task,report=assess(board,task)){
  const {invalid,links}=diagnose(board,task,report.conflicts)
  const expected=invalid.size?assess({...board,links},task):report
  const states={}
  for(const [key,p] of Object.entries(expected.ports)){
    if(invalid.has(key))states[key]='invalid'
    else if(p.suggestions)states[key]='preview'
    else if(p.connected)states[key]=p.filled&&!/[?…]/.test(p.type)?'filled':'pending'
    else states[key]=/[?…]/.test(p.type)?'open':'awaiting'
  }
  return {invalid,links,expected,states}
}

export function matchingPorts(board,task,selected,candidates){
  const fromInput=selected.includes('.')
  const existing=diagnose(board,task,typeConflicts(board,task)).invalid
  return candidates.filter(key=>{
    if(key.includes('.')===fromInput)return false
    const [input,src]=fromInput?[selected,key]:[key,selected]
    if(board.links[input]===src||loop(board.links,src,input.split('.')[0]))return false
    const next={...board,links:{...board.links,[input]:src}}
    if(escapesScope(next))return false
    const conflicts=typeConflicts(next,task)
    if(!Object.keys(conflicts).length)return true
    if(!existing.size)return false
    const {invalid}=diagnose(next,task,conflicts)
    return invalid.size>0&&[...invalid].every(k=>k!==input&&existing.has(k))
  })
}

// A source with any outgoing wire is already in use.
export function highestOpenPort(ports,links,selected){
  const used=new Set([...Object.keys(links),...Object.values(links)])
  let best
  for(const {key,y} of ports){
    if(used.has(key))continue
    if(!best||y<best.y||(y===best.y&&key===selected))best={key,y}
  }
  return best?.key
}

// Prefer the player's focus, then open premises on the proof already in use.
export function trayAnchor(board,task,id,states,port,selected){
  if(port&&!port.includes('.'))return port
  const used=new Set(Object.values(board.links))
  const inputs=Object.keys(states).filter(key=>{
    const owner=key.split('.')[0]
    return !board.links[key]&&(key===port||owner===selected||used.has(owner))
  })
  if(!inputs.length)return null
  const matches=new Set(matchingPorts(board,task,id,inputs))
  const rank=key=>key===port?0:key.split('.')[0]===selected?1:states[key]==='awaiting'?2:3
  inputs.sort((a,b)=>rank(a)-rank(b))
  return inputs.find(key=>matches.has(key))??inputs[0]
}
