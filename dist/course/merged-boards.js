import {assess,validate} from '../core/proof.js'

// Each old board proved one goal. Keep its local binders and substitutions
// intact when moving it into a board with shared input cards.
function combine(parts,inputs){
  const result={nodes:[],links:{},uid:0,pos:{}}
  for(const [i,slot] of parts.entries()){
    if(!slot)continue
    const {nodes,links}=slot.board
    const names=new Map(inputs[i].map((n,j)=>['s'+j,'s'+n]))
    names.set('t0','t'+i)
    for(const node of nodes){
      const id=result.uid++
      names.set(node.id,'p'+id)
      if(node.kind==='bind')names.set('l'+node.id.slice(1),'l'+id)
      result.nodes.push({...node,id:'p'+id})
    }
    for(const [key,value] of Object.entries(links)){
      const [id,port]=key.split('.')
      result.links[names.get(id)+'.'+port]=names.get(value)
    }
  }
  return result
}

// Keep each alternative once alongside the selected solutions to the other goals.
function joinSaves(state,lesson,inputs){
  const id=lesson.id
  const keys=inputs.map((_,i)=>i?id+'@'+(i+1):id)
  const groups=keys.map(key=>state.sets?.[key])
  if(groups.some(g=>g&&(!g.saves?.[g.index]||g.saves.some(s=>!Array.isArray(s.board?.nodes)||!s.board.links))))return
  const active=groups.map(g=>g?.saves[g.index])
  const saves=[]
  function add(parts,slot){
    const board=combine(parts,inputs)
    if(!validate(board,lesson))return false
    const name=slot.name
    let label=name,n=2
    while(saves.some(s=>s.name===label))label=name+' '+n++
    saves.push({name:label,board,reference:parts.every(v=>v?.reference===true)})
    return true
  }
  if(!add(active,active.find(Boolean)))return
  for(const [i,g] of groups.entries())for(const slot of g?.saves||[]){
    if(slot!==active[i]&&!add(active.with(i,slot),slot))return
  }
  state.sets[id]={index:0,saves}
  for(const key of keys.slice(1))delete state.sets[key]
  if(keys.slice(1).includes(id+'@'+state.taskAt[id]))state.taskAt[id]='1'
  if(!state.done.includes(id)&&!keys.every(k=>state.taskDone.includes(k)))
    state.taskDone=state.taskDone.filter(k=>k!==id)
}

export function restoreJointGoals(state,lessons){
  for(const [id,inputs] of [
    ['09-relation',[[0,1],[2],[2,3]]],
    ['s2-5-dense',[[0,1,2],[0,3,4]]]
  ]){
    if(!state.sets?.[id+'@2']&&!(inputs.length===3&&state.sets?.[id+'@3']))continue
    const task=lessons.find(l=>l.id===id)?.tasks[0]
    if(task)joinSaves(state,task,inputs)
  }
  const group=state.sets?.['s2-6-list']
  if(!group)return
  const task=lessons.find(l=>l.id==='s2-6-list')?.tasks[0]
  if(!task)return
  const c=task.cases[0]
  for(const slot of group.saves){
    const links=slot.board?.links
    if(!links?.['t0.0']||links['t1.0']||!validate(slot.board,task))continue
    // The old universal result is now the second output. Leave the new instance open.
    if(Object.values(links).some(v=>/^s[3-6]$/.test(v))||!assess(slot.board,{...c,goals:[c.goals[1]]}).pass)continue
    if(slot.reference)slot.board=structuredClone(task.config.referenceAnswer)
    else{
      links['t1.0']=links['t0.0']
      delete links['t0.0']
    }
  }
}
