import {starred} from '../course/advanced.js'
import {component} from '../core/components.js'
import {localId,validate} from '../core/proof.js'
import {playableTask} from '../course/lessons.js'
import {canEnter,taskKey,taskStatus} from '../course/progress.js'
import {arrangeCards,frameSelection,packWorld,position} from './world-layout.js'
import {connectTask,routeWorld} from './world-wires.js'
import {sameCircuit} from './submission.js'
import {portState} from './port-state.js'
import {visibleLocals} from './term-index.js'

// Each level owns one region. Every task keeps its own circuit and evidence.
export function proofWorld(lessons,sources,state,phone,screen={}){
  const viewport={width:phone?390:1366,height:phone?844:768,hard:state.difficulty==='hard',...screen}
  const tiles=[],tasks=[],byTask=new Map(),slots=new Map()
  for(const [index,level] of lessons.entries()){
    const available=canEnter(state,lessons,index)
    const tile={index,landmark:level.config.landmark,starred:starred(level),optional:level.optional,number:level.number,slot:level.config.location[+phone],ancestors:level.ancestors,
      parents:level.requires.map(i=>tiles[i]),children:[]}
    if(available)tile.title=level.name
    for(const p of tile.parents)p.children.push(tile)
    tile.sections=level.tasks.map((task,step)=>{
      const key=taskKey(level,task)
      const status=available?taskStatus(state,level,step,true):'locked'
      const number=level.tasks.length>1?level.number+'.'+(step+1):level.number
      const part={index,step,status,key,tile,number,inputs:[],uses:[],entries:[],exits:[]}
      // Fog never inspects the player's draft, including after a prerequisite
      // is lost. A reference solution is never used as an unopened circuit.
      let board=task.start
      if(status!=='locked'){
        const group=state.sets[key],entry=group?.saves[group.index]??state.notebook[key]
        if(entry&&(!entry.reference||state.developer)&&validate(entry.board,playableTask(task,state.done)))board=entry.board
      }
      project(part,task,board,phone,sources,viewport)
      byTask.set(level.id+'@'+task.taskId,part)
      tasks.push(part)
      return part
    })
    const ready=tile.sections.find(t=>t.status==='ready')
    const last=tile.sections.find((t,i)=>level.tasks[i].taskId===state.taskAt[level.id]&&t.status!=='locked')
    tile.active=ready||last||tile.sections[0]
    tile.status=!available?'locked':state.done.includes(index)?'done':'ready'
    tile.frontier=tile.status==='locked'&&tile.parents.some(p=>p.status!=='locked')
    slots.set(tile.slot.join(','),tile)
    tiles.push(tile)
  }
  const root=tiles[lessons.findIndex(l=>l.id==='s9-5-line')]
  const map={tiles,tasks,root,phone,neighbor,update,sizePreview,repack}
  for(const task of tasks)connectTask(task,byTask)
  // The workbench projects a small neighborhood around the edited diagram.
  // Keep the previous bearings until the atlas needs a new partition.
  let dirty=true
  function update(part,board){
    project(part,lessons[part.index].tasks[part.step],board,phone,sources,viewport)
    position(part,part.x,part.y)
    connectTask(part,byTask)
    dirty=true
  }
  // A preview only supplies dimensions. Keep the same cards and evidence
  // edges, and leave measured editor layouts scoped to the active save.
  function sizePreview(part,sample){
    if(part.sample||part.status==='locked'||part.diagram.cards.some(c=>!sample.boxes.has(c.id)))return
    arrange(part,phone,viewport,sample)
    position(part,part.x,part.y)
    dirty=true
  }
  function repack(){
    if(!dirty)return
    Object.assign(map,packWorld(tiles,root,phone))
    routeWorld(map)
    dirty=false
  }
  function neighbor({slot:[x,y]},dx,dy){return slots.get([x+dx,y+dy].join(','))}
  repack()
  return map
}

function project(tile,task,board,phone,sources,screen){
  const sample=screen.samples?.get(board)
  // New puzzles can be opened in the authoring preview before their first
  // measurement. Use the ordinary draft layout until the boxes are saved.
  const opening=task.config.openingBoxes?.[+phone]??{}
  // A restored opening is a clone. Its saved positions still take precedence.
  const starter=(board===task.start||!sample&&sameCircuit(board,task.start))&&
    board.nodes.every(n=>opening[n.id])&&task.cases[0].given.every((_,i)=>opening['s'+i])&&!!opening.t0
  const c=task.cases[0],locked=tile.status==='locked'
  if(!locked){
    tile.board=board
    tile.title=task.name
  }
  const cards=[],byId=new Map(),wires=[]
  function add(id,label,inputs,origins=[]){
    const card={id,label:locked?'':label,origins:locked?[]:origins,inputs}
    cards.push(card)
    byId.set(id,card)
  }
  c.given.forEach((g,i)=>add('s'+i,g.label||g.term,0,g.origins))
  c.goals.forEach((g,i)=>add('t'+i,g,1))
  let locals
  for(const n of board.nodes)if(n.kind==='bind'){
    const id=localId(n.id)
    if(!sample&&!starter&&!locals){
      const {expected}=portState(board,c,undefined,screen.hard)
      locals=new Map(visibleLocals(expected,board.links))
    }
    if(sample?sample.boxes.has(id):starter?opening[id]:locals.has(id))add(id,'局部变量',0)
  }
  for(const {id,kind} of board.nodes){
    const [label,,,pins]=component(kind,c)
    add(id,label,pins.length,sources.has(kind)?[sources.get(kind)]:c.laws?.[kind]?.origins)
  }
  for(const [pin,source] of Object.entries(board.links)){
    const [id,port]=pin.split('.')
    wires.push({from:byId.get(source),to:byId.get(id),port:+port})
  }
  tile.diagram={cards,byId,wires}
  arrange(tile,phone,{...screen,opening,starter},sample,board)
}
function arrange(part,phone,screen,sample,board=part.board){
  const {cards}=part.diagram
  part.sample=sample
  const box=arrangeCards(cards,board,phone,screen,sample)
  for(const c of cards){c.dx=c.x-box.u;c.dy=c.y-box.v}
  Object.assign(part,box)
  if(sample?.frame)frameSelection(part,sample.frame,phone)
}
