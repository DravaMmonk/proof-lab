import {assess,validate} from '../core/proof.js'
import {replacedTasks} from './replaced-tasks.js'

// These exercises have no equivalent board. Keep the port meanings with the
// personal circuits so that an exported draft can still be read on its own.
const retired=[
  ['05-refl-joint','万物皆可自反（旧版）','(A B : Type)',['a : A','P : Prop','f : A → B'],['a = a','P = P','f a = f a']],
  ['04-03-reverse','从目标出发','(P Q : Prop)',['hq : Q','hp : P'],'P ∧ Q'],
  ['04-04','等式的反向与传递','',['x : Nat','y : Nat','h : x = y'],'y = x'],
  ['09-chain','看不见的中间人','(A B C : Type) (f : A → B) (x y z : A)',
    ['k : B → C','h : f y = f x','l : f y = f z'],'k (f x) = k (f z)'],
  ['s2-1-recur','计数器','(n : Nat)',['Nat.succ_eq_add_one n : Nat.succ n = n + 1',
    'Nat.add_one n : n + 1 = Nat.succ n','Nat.pred_succ n : Nat.pred (Nat.succ n) = n','Nat.pred : Nat → Nat'],
    'Nat.pred (n + 1) = n'],
  ...replacedTasks
]
export function retiredBoards(state){
  return retired.flatMap(([key,title,context,inputs,goal])=>{
    const [level,taskId='1']=key.split('@')
    const saves=state.sets?.[key]?.saves?.filter(s=>!s.reference)||[]
    const notebook=state.notebook?.[key]
    if(!saves.length&&!notebook)return []
    const sources=Object.fromEntries(inputs.map((text,i)=>['s'+i,text]))
    const targets=Object.fromEntries([].concat(goal).map((text,i)=>['t'+i+'.0',text]))
    return [{level,taskId,title,context,sources,targets,saves,notebook}]
  })
}

// Each old board proved one goal. Keep local binders and substitution sites.
// A null input was the previous theorem. Reuse the very wire proving t0,
// leaving its consumers open if the player has not built that proof yet.
export function combine(parts,inputs){
  const result={nodes:[],links:{},uid:0,pos:{}}
  for(const [i,slot] of parts.entries()){
    if(!slot)continue
    const {nodes,links}=slot.board
    const names=new Map(inputs[i].map((n,j)=>['s'+j,n===null?result.links['t0.0']:'s'+n]))
    names.set('t0','t'+i)
    for(const node of nodes){
      const id=result.uid++
      names.set(node.id,'p'+id)
      if(node.kind==='bind')names.set('l'+node.id.slice(1),'l'+id)
      result.nodes.push({...node,id:'p'+id})
    }
    for(const [key,value] of Object.entries(links)){
      const [id,port]=key.split('.')
      if(names.has(value)&&!names.get(value))continue
      result.links[names.get(id)+'.'+port]=names.get(value)
    }
  }
  return result
}

// Keep the original slots for export. Only two personal submissions can
// supply a new journal entry. A partial solution becomes an editable draft.
export function restorePairedProof(state,task,key){
  const pair=task.config.pair
  if(!pair||state.pairedProofs?.includes(key))return
  // An earlier release already moved some tasks while retaining their
  // original save keys. A cursor can use either address.
  const moved=pair.some(({taskId})=>state.taskAt[task.id]===taskId)
  const visiting=pair.some(({key:old})=>{
    const [id,step='1']=old.split('@')
    return state.at===id&&(state.taskAt[id]??'1')===step||old.includes('@')&&state.at===old
  })
  if(!moved&&!visiting&&!pair.some(p=>state.sets?.[p.key]||state.notebook[p.key]))return
  if(visiting)state.at=task.id
  if(visiting||moved)state.taskAt[task.id]=task.taskId
  state.pairedProofs??=[]
  state.pairedProofs.push(key)
  const inputs=pair.map(p=>p.inputs)
  function merged(slots){
    if(slots.some(s=>!Array.isArray(s.board?.nodes)||s.board.nodes.some(n=>!n?.id)||!s.board.links))return
    const board=combine(slots,inputs)
    if(validate(board,task))return board
  }
  const notes=pair.map(p=>state.notebook[p.key]).map(n=>n&&!n.reference?n:null)
  if(!state.notebook[key]&&notes.every(Boolean)){
    const board=merged(notes)
    if(board&&assess(board,task.cases[0]).pass)
      state.notebook[key]={name:notes[0].name,board}
  }
  if(state.sets?.[key])return
  const groups=pair.map(p=>state.sets?.[p.key]).map(g=>Array.isArray(g?.saves)?g:null)
  const active=groups.map((group,i)=>{
    const slot=group?.saves?.[group.index]
    return slot&&!slot.reference?slot:notes[i]||group?.saves.find(s=>s&&!s.reference)
  })
  if(!active.some(Boolean))return
  const slots=active.map((s,i)=>s||{board:pair[i].start})
  const saves=[]
  function add(parts,name){
    const board=merged(parts)
    if(!board)return
    let label=name,n=2
    while(saves.some(s=>s.name===label))label=name+' '+n++
    saves.push({name:label,board})
  }
  add(slots,active.find(Boolean).name)
  for(const [i,g] of groups.entries())for(const slot of g?.saves||[])
    if(slot&&!slot.reference&&slot!==active[i])add(slots.with(i,slot),slot.name)
  if(saves.length)(state.sets??={})[key]={index:0,saves}
}

// Keep each alternative once alongside the selected solutions to the other goals.
function joinSaves(state,lesson,inputs,keys){
  const id=lesson.id
  const groups=keys.map(key=>state.sets?.[key])
  if(!groups.slice(1).some(Boolean))return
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
}

// Follow one old target back to its premises. A shared wire can belong to
// several new boards. Keep the original draft available for export as well.
function splitReflexivity(state,lessons){
  const id='05-refl',tasks=lessons.find(l=>l.id===id)?.tasks
  if(state.splitReflexivity||tasks?.length!==3)return
  state.splitReflexivity=true
  const group=state.sets?.[id],note=state.notebook?.[id],proof=state.proofs?.[id]
  if(group)state.sets['05-refl-joint']=group
  if(note)state.notebook['05-refl-joint']=note
  const passed=state.done.includes(id)
  for(const [i,task] of tasks.entries()){
    const key=i?id+'@'+task.taskId:id
    if(passed&&!state.taskDone.includes(key))state.taskDone.push(key)
    const inputs=[['s0'],['s1'],['s0','s2']][i]
    function project(board){
      if(!Array.isArray(board?.nodes)||!board.links)return structuredClone(task.start)
      const links={},keep=new Set()
      function visit(port,target=port){
        const src=board.links[port]
        if(!src)return
        if(inputs.includes(src))links[target]='s'+inputs.indexOf(src)
        if(!/^[pl]/.test(src))return
        links[target]=src
        const owner='p'+src.slice(1)
        if(keep.has(owner))return
        keep.add(owner)
        for(const k of Object.keys(board.links))if(k.startsWith(owner+'.'))visit(k)
      }
      visit('t'+i+'.0','t0.0')
      const nodes=board.nodes.filter(n=>keep.has(n?.id))
      const result={nodes:structuredClone(nodes),links,uid:board.uid,pos:{}}
      return validate(result,task)?result:structuredClone(task.start)
    }
    if(group?.saves)state.sets[key]={...group,saves:group.saves.map(s=>({...s,board:project(s.board)}))}
    if(proof)state.proofs[key]=project(proof)
    if(note){
      const board=project(note.board)
      if(task.cases.every(c=>assess(board,c).pass))state.notebook[key]={...note,board}
      else delete state.notebook[key]
    }
  }
}

export function restoreJointGoals(state,lessons){
  splitReflexivity(state,lessons)
  // Run once. A new solution can be edited or replaced with a partial draft.
  if(state.jointGoals)return
  state.jointGoals=true
  for(const [id,inputs] of [
    ['09-relation',[[0,1],[2],[2,3]]],
    ['s2-5-dense',[[0,1,2],[0,3,4]]]
  ]){
    const task=lessons.find(l=>l.id===id)?.tasks[0]
    if(!task)continue
    const keys=inputs.map((_,i)=>i?id+'@'+(i+1):id)
    // The first task could be completed before the next board was ever opened.
    if(!state.done.includes(id)&&!keys.every(k=>state.taskDone.includes(k)))
      state.taskDone=state.taskDone.filter(k=>k!==id)
    if(keys.slice(1).includes(id+'@'+state.taskAt[id]))state.taskAt[id]='1'
    joinSaves(state,task,inputs,keys)
    const notes=keys.map(k=>state.notebook?.[k])
    if(notes.every(n=>n?.board?.nodes&&n.board.links)){
      const board=combine(notes,inputs)
      if(validate(board,task)&&assess(board,task.cases[0]).pass){
        state.notebook[id]={name:notes[0].name,board}
        for(const key of keys.slice(1))delete state.notebook[key]
      }
    }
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
