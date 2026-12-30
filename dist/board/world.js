import {component} from '../core/components.js'
import {localId,validate} from '../core/proof.js'
import {playableTask} from '../course/lessons.js'
import {canEnter,missingPrerequisite,taskKey,taskStatus} from '../course/progress.js'
import {flowPositions} from './flow.js'
import {worldTrails} from './world-trails.js'

// A location belongs to a task, even when its old save key or display number
// changes. Two cells at the center share the same final task and hit target.
export function proofWorld(lessons,sources,state,phone){
  const w=phone?276:352,h=phone?240:224
  const columns=[],tiles=[],byTask=new Map(),byLevel=[]
  let width=0,height=0
  for(const [index,level] of lessons.entries()){
    const available=canEnter(state,lessons,index)
    byLevel.push(level.tasks.map((task,step)=>{
      const [col,row,cols,rows]=task.config.location[+phone]
      const status=available?taskStatus(state,level,step,true):'locked'
      const key=taskKey(level,task)
      const tile={index,step,status,key,x:(col+cols/2)*w,y:(row+rows/2)*h,w:cols*w,h:rows*h,
        root:cols===2||rows===2,optional:level.optional,number:level.number,parts:level.tasks.length,
        alternate:status==='done'&&!state.developer&&!!task.config.alternativeAnswer&&!!state.notebook[key],
        paired:status==='done'&&!!state.notebook[key]?.other,
        name:status==='locked'?'':task.name,inputs:[],uses:[],children:[],returns:[]}
      width=Math.max(width,(col+cols)*w)
      height=Math.max(height,(row+rows)*h)
      for(let x=col;x<col+cols;x++)(columns[x]??=[]).push(tile)
      byTask.set(level.id+'@'+task.taskId,tile)
      tiles.push(tile)
      return tile
    }))
  }
  const root=tiles.find(t=>t.root)
  const trails=worldTrails(lessons,byLevel,tiles,root,w,h)
  function at(x,y){
    return columns[Math.floor(x/w)]?.find(t=>y>=t.y-t.h/2&&y<t.y+t.h/2)
  }
  function neighbor(tile,dx,dy){
    const x=tile.x+dx*(tile.w/2+w*.45)
    const y=tile.y+dy*(tile.h/2+h*.18)
    return at(x,y)
  }
  function visible(x,y,dx,dy){
    const list=[]
    const lastCol=Math.min(Math.floor((x+dx)/w),width/w-1)
    for(let c=Math.max(0,Math.floor((x-dx)/w));c<=lastCol;c++){
      for(const t of columns[c])if(Math.abs(t.y-y)<=dy+t.h/2&&(!t.root||!list.includes(t)))list.push(t)
    }
    return list
  }
  function next(index){
    const group=byLevel[index]
    return group.find(t=>t.status==='ready')||group[0]
  }
  function prerequisite(tile){
    const index=missingPrerequisite(state,lessons,tile.index)
    return next(index??tile.index)
  }
  function diagram(tile){
    if(tile.diagram)return tile.diagram
    const level=lessons[tile.index],task=level.tasks[tile.step]
    let board=task.start
    // Locked diagrams never read drafts, notebook entries or reference slots.
    if(tile.status!=='locked'){
      const group=state.sets[tile.key],slot=group?.saves[group.index]??state.notebook[tile.key]
      if(slot&&(!slot.reference||state.developer)&&validate(slot.board,playableTask(task,state.done)))board=slot.board
    }
    tile.diagram=project(tile,task.cases[0],board,phone,sources)
    for(const card of tile.diagram.cards)for(const origin of card.origins){
      const from=byTask.get(origin.level+'@'+origin.task)
      if(from.status!=='done')continue
      const edge={from,to:tile,card,goal:'t'+(origin.goal??0)}
      card.portal=true
      from.uses.push(edge)
      if(from.diagram)from.diagram.byId.get(edge.goal).portal=true
      tile.inputs.push(edge)
    }
    for(const edge of tile.uses)tile.diagram.byId.get(edge.goal).portal=true
    return tile.diagram
  }
  // Reverse links need only the discovered consumers. Fog is generated on
  // demand as it crosses the viewport, independently of the editor.
  let cursor=0
  function discover(budget=Infinity){
    const start=performance.now()
    while(cursor<tiles.length){
      const tile=tiles[cursor++]
      if(tile.status!=='locked')diagram(tile)
      if(cursor%8===0&&performance.now()-start>=budget)return false
    }
    return true
  }
  return {tiles,byLevel,root,width,height,w,h,phone,at,neighbor,visible,next,prerequisite,diagram,discover,...trails}
}

function project(tile,task,board,phone,sources){
  const cards=[],byId=new Map(),wires=[]
  const locked=tile.status==='locked'
  function add(id,label,inputs,origins=[]){
    const card={id,label:locked?'':label,origins:locked?[]:origins,inputs,w:120,h:60}
    cards.push(card)
    byId.set(id,card)
  }
  task.given.forEach((g,i)=>add('s'+i,g.label||g.term,0,g.origins))
  for(const {id,kind} of board.nodes){
    if(kind==='bind')add(localId(id),'局部变量',0)
    const [label,,,pins]=component(kind,task)
    add(id,label,pins.length,sources.has(kind)?[sources.get(kind)]:task.laws?.[kind]?.origins)
  }
  task.goals.forEach((g,i)=>add('t'+i,tile.root?'黎曼猜想':g,1))
  for(const [pin,source] of Object.entries(board.links)){
    const [id,port]=pin.split('.')
    wires.push({from:byId.get(source),to:byId.get(id),port:+port})
  }
  // Preserve free placements from the matching workbench. Unvisited boards
  // use the same signal flow as Arrange, without measuring any hidden DOM.
  const saved=board.pos[phone?'phone':'desk']
  const coords=saved&&cards.every(c=>saved[c.id])?saved:flowPositions(cards,board.links,phone,432,0,460,316)
  let left=Infinity,right=-Infinity,top=Infinity,bottom=-Infinity
  for(const card of cards){
    const [x,y]=coords[card.id]
    left=Math.min(left,x-card.w/2);right=Math.max(right,x+card.w/2)
    top=Math.min(top,y-card.h/2);bottom=Math.max(bottom,y+card.h/2)
  }
  const scale=Math.min((tile.w-56)/(right-left),(tile.h-66)/(bottom-top),.76)
  for(const c of cards){
    const [x,y]=coords[c.id]
    c.x=tile.x+(x-(left+right)/2)*scale
    c.y=tile.y+(y-(top+bottom)/2)*scale
    c.w*=scale;c.h*=scale
  }
  return {cards,byId,wires}
}
