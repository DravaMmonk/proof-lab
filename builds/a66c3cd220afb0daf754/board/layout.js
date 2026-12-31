import {openingSize} from '../ui/viewport.js'
import {flowLayout,portraitLayout,openingPortrait,openingHeight,openingWidth,deskMargin,phoneMinZoom,phoneEdge,phoneScroll,spacing,freePosition,desktopTrayLayout,trayLayout,separateCards,resizeAnchors,pushCards} from './flow.js'
import {$,all,clamp} from '../ui/dom.js'
import {session} from '../course/session.js'
import {directedSlot,phoneSlot,deskSlot} from './open-slot.js'
import {placementGuide} from './tray-intent.js'
import {workspace} from './workspace.js'

function measure(){
  const w=$('board').clientWidth,h=$('board').clientHeight
  workspace.size={w,h,cx:w/2,cy:h/2+(workspace.phone?15:18)}
}
// Anchor the default rows below the opening overlays.
const mobileTop=-292
export const minZoom=()=>workspace.phone?clamp(document.body.clientHeight/800,.74,phoneMinZoom):.08
const maxZoom=()=>workspace.phone?1.8:2.4

const cards={localEntries:[]}
const position=id=>settled.get(id)
function overlayHeight(){
  const toolbar=$('tools').querySelector('.board-zoom')
  return toolbar.getBoundingClientRect().bottom-$('board').getBoundingClientRect().top+24
}
let settled=new Map(),measured
function boundY(y,height){
  return workspace.phone?Math.max(y,Math.ceil(mobileTop+height/2)):y
}
export function cardBox(el,id,x,y,zoom){
  const w=el.offsetWidth,h=el.offsetHeight,side=boundX(4800,w,zoom)
  return {id,el,w,h,x,y,flowAxis:workspace.phone?'y':'x',left:-side,right:side,top:workspace.phone?boundY(-4800,h):-4800,
    bottom:4800,gapX:workspace.phone?8:28,gapY:workspace.phone?28:18}
}
export function boardCards(){
  return all('.node',$('pieces')).map(el=>cardBox(el,el.dataset.id))
}
function phoneSpace(bottom=visibleArea().bottom){
  return bottom-$('board').getBoundingClientRect().top-overlayHeight()
}
// Measure the same question at the reference phone width even on a tablet.
// The actual task panel keeps its full width for reading.
function referenceMissionHeight(panel){
  if(panel===$('mission')&&workspace.closed&&!workspace.casesOpen)return 0
  if(workspace.size.w<=openingSize.phone.width)return panel.offsetHeight
  const previous=panel.style.maxWidth
  panel.classList.add('measure-phone')
  panel.style.maxWidth=(openingSize.phone.width-20)+'px'
  const height=panel.offsetHeight
  panel.style.maxWidth=previous
  panel.classList.remove('measure-phone')
  return height
}
function phoneOpening(boxes,links,z,panel=$('mission'),tray=$('shelf').offsetHeight>0){
  let space
  if(panel===$('mission'))space=phoneSpace()
  else{
    // A preview opens with its own brief. Ignore the current selection
    // and the height of any open case table.
    const bottom=tray?lowerPanelsTop():$('dock').querySelector('.task-controls').getBoundingClientRect().top
    const current=parseFloat($('level').style.getPropertyValue('--task-height'))
    space=phoneSpace(bottom-20)+current-panel.offsetHeight-10
  }
  const limit=openingHeight(referenceMissionHeight(panel),tray)
  return openingPortrait(boxes,links,workspace.size.w,mobileTop,Math.floor(space)-1,z,limit)
}
function deskPositions(boxes,links,opening){
  const {width,top,bottom}=deskSpace()
  return flowLayout(boxes,links,false,workspace.size.w,0,width,bottom-top,opening?openingWidth:Infinity)
}
export function arrangedPositions(){
  const boxes=boardCards(),{links}=session.board
  return workspace.phone?portraitLayout(boxes,links,workspace.size.w,mobileTop,Math.floor(phoneSpace())-1,phoneMinZoom)
    :deskPositions(boxes,links,false)
}
export function canvasArea(){
  const board=$('board').getBoundingClientRect()
  let bottom=lowerPanelsTop()
  if(workspace.phone){
    for(const id of ['term-panel','selection']){
      if(id==='selection'&&(!workspace.sel&&!workspace.port||$('board').classList.contains('moving-part')))continue
      const r=$(id).getBoundingClientRect()
      if(r.height)bottom=Math.min(bottom,r.top)
    }
  }
  return {left:board.left,right:board.right,top:$('tools').getBoundingClientRect().bottom,bottom}
}
export function visibleArea(){
  const {left,right,top,bottom}=canvasArea()
  return {left:left+16,right:right-16,top:top+22,bottom:bottom-20}
}
function insertCard(cards,{insert:id,anchor}){
  const part=cards.find(c=>c.id===id)
  const others=cards.filter(c=>c!==part)
  const {phone,camera:{z}}=workspace
  const area=visibleArea(),origin=$('world').getBoundingClientRect()
  const view={z,left:(area.left-origin.left)/z,right:(area.right-origin.left)/z,
    top:(area.top-origin.top)/z,bottom:(area.bottom-origin.top)/z}
  const target=anchor&&others.find(c=>c.id===anchor.id)
  let preferred
  if(target){
    const [dx,dy]=spacing(part,target),sign=anchor.before?-1:1
    preferred=phone?[anchor.cross,target.y+sign*dy]:[target.x+sign*dx,anchor.cross]
  }
  const rect=part.el.getBoundingClientRect()
  const sockets=new Map(all('.port-anchor',part.el).map(el=>{
    const r=el.getBoundingClientRect()
    return [el.dataset.socket,{x:(r.left+r.width/2-rect.left-rect.width/2)/z,
      y:(r.top+r.height/2-rect.top-rect.height/2)/z}]
  }))
  const guide=target&&placementGuide(anchor.intent,phone,part,preferred,sockets)
  if(guide)preferred=guide.aim
  const obstacles=[...others]
  const shelf=$('shelf').getBoundingClientRect()
  if(shelf.height&&shelf.top<area.bottom)obstacles.push({
    x:(shelf.left+shelf.width/2-origin.left)/z,y:(shelf.top+shelf.height/2-origin.top)/z,
    w:shelf.width/z,h:shelf.height/z})
  // The previous wire layer remains mounted until the new positions are settled.
  const wires=[]
  for(const path of all('.lead',$('wires'))){
    const length=path.getTotalLength()
    for(let d=0;d<=length;d+=8/z)wires.push(path.getPointAtLength(d))
  }
  const locate=area=>phone?phoneSlot(part,obstacles,area,wires,preferred,session.board.links,anchor,guide)
    :deskSlot(part,obstacles,area,wires,preferred,guide,target)
  let placement=(guide&&directedSlot(part,obstacles,view,wires,anchor,guide,phone))??locate(view)
  // Pan only when the visible area cannot accommodate the card.
  if(!placement.slot){
    const row=part.h+part.gapY+32/z
    const top=phone?Math.max(view.top-row,mobileTop):view.top-row
    // A goal can already sit below the tray after an earlier insertion.
    const bottom=phone?Math.max(view.bottom,...others.map(c=>c.y+c.h/2)):view.bottom
    const extended={...view,top,bottom:bottom+row}
    placement=locate(extended)
  }
  if(placement.layout)return placement.layout
  let {slot,move}=placement
  if(!slot){
    const layout=phone?trayLayout(cards,id,mobileTop,anchor):desktopTrayLayout(cards,id,area.bottom-area.top,anchor)
    if(!layout)return null
    slot=layout.get(id)
  }
  part.x=slot[0];part.y=slot[1]
  if(move)cards=cards.map(c=>c.id===move.id?move:c)
  return pushCards(cards,new Set([id]))
}
function settleBoard(priority){
  if(workspace.phone){
    const z=workspace.camera.z
    $('board').style.setProperty('--page-width',Math.floor((workspace.size.w-18)/z)+'px')
  }
  const cards=boardCards()
  const mode=workspace.phone?'phone':'desk'
  const sameBoard=measured?.board===session.board&&measured.mode===mode&&
    (!workspace.phone||measured.zoom===workspace.camera.z)
  // Restore the measured opening when a task is revisited. Different
  // overlays and toolbar heights must not reflow a board on every switch.
  if(!priority&&!sameBoard){
    const old=workspace.map.sampleFor(session.board)
    if(old&&(!workspace.phone||old.zoom===workspace.camera.z)&&old.boxes.size===cards.length&&
        cards.every(c=>old.boxes.get(c.id)?.w===c.w&&old.boxes.get(c.id).h===c.h)){
      settled=new Map(Array.from(old.boxes,([id,{x,y}])=>[id,[x,y]]))
      mountCards(cards,mode)
      return true
    }
  }
  // A new example changes the text on the same sockets. Preserve their
  // layout even on an opening board with no saved positions.
  if(!priority&&sameBoard&&measured.width===workspace.size.w&&
      cards.length===settled.size&&cards.every(c=>settled.has(c.id))){
    if(measured.task!==session.task||!resizeAnchors(cards,measured.sizes)){
      mountCards(cards,mode)
      return true
    }
  }
  // Font changes can resize a card without creating a new board edit.
  if(priority?.resize||(!priority&&sameBoard&&measured.task===session.task)){
    priority=resizeAnchors(cards,measured.sizes)
  }
  const result=resolveLayout(cards,session.board,{priority})
  if(!result)return false
  settled=result
  mountCards(cards,mode,priority)
  return true
}
// Keep the result detached until the active editor actually mounts the cards.
export function resolveLayout(cards,board,{priority,brief,tray}){
  const saved=board.pos[workspace.phone?'phone':'desk']??{}
  const missing=cards.filter(c=>!saved[c.id])
  if(missing.length&&!priority?.insert){
    const positions=workspace.phone?phoneOpening(cards,board.links,brief?minZoom():workspace.camera.z,brief,tray)
      :deskPositions(cards,board.links,true)
    if(!positions)return false
    for(const c of missing)[c.x,c.y]=positions[c.id]
    // A newly visible assumption must yield to the player's existing layout.
    if(missing.length<cards.length)cards.sort((a,b)=>Number(!saved[a.id])-Number(!saved[b.id]))
  }
  for(const c of cards)if(saved[c.id])[c.x,c.y]=saved[c.id]
  // Reflow saved rows in reading order without overwriting the player's positions.
  if(workspace.phone&&!priority)cards.sort((a,b)=>a.y-b.y||a.x-b.x)
  if(priority?.move)return pushCards(cards,priority.move)
  if(priority?.insert)return insertCard(cards,priority)
  if(priority instanceof Set)for(const c of cards){
    if(settled.has(c.id))[c.x,c.y]=settled.get(c.id)
  }
  return separateCards(cards,priority,board.links)
}
function mountCards(cards,mode,priority){
  measured={board:session.board,task:session.task,mode,width:workspace.size.w,
    zoom:workspace.camera.z,sizes:new Map(cards.map(({id,w,h})=>[id,{w,h}]))}
  for(const {id,el,x,y} of cards){
    const [u,v]=settled.get(id)
    el.style.left=u+'px'
    el.style.top=v+'px'
    if(priority&&(priority instanceof Set||id===priority.insert||u!==x||v!==y)){
      const positions=session.board.pos[mode]??={}
      positions[id]=[u,v]
    }
  }
  measured.hasSource=cards.some(c=>c.el.classList.contains('is-source'))
}
export function boardBounds(){
  if(!measured)return
  if(measured.bounds)return measured.bounds
  let left=Infinity,right=-Infinity,top=Infinity,bottom=-Infinity
  for(const [id,{w,h}] of measured.sizes){
    const [x,y]=settled.get(id)
    left=Math.min(left,x-w/2)
    right=Math.max(right,x+w/2)
    top=Math.min(top,y-h/2)
    bottom=Math.max(bottom,y+h/2)
  }
  return measured.bounds={left,right,top,bottom,hasSource:measured.hasSource}
}
// Sample the settled layout, never a transient drag or a scaled DOM rect.
// Socket offsets stay in board pixels as the camera changes.
export function shareGeometry(centers,html){
  if(measured.shared||measured.board!==session.board||workspace.gesture?.type==='move')return
  const boxes=new Map()
  for(const [id,{w,h}] of measured.sizes){
    const [x,y]=settled.get(id)
    boxes.set(id,{w,h,x,y,ports:{}})
  }
  for(const [key,[x,y]] of centers){
    const [id,index='-1']=key.split('.')
    const box=boxes.get(id)
    box.ports[index]=[x-box.x,y-box.y]
  }
  measured.shared=true
  workspace.map.record(session.board,{boxes,html,zoom:workspace.camera.z})
}
// Move just enough to keep a new or expanded card clear of the panels.
export function revealCard(id,anchor){
  let r=$('node-'+id).getBoundingClientRect()
  const {left,right,top,bottom}=visibleArea()
  if(anchor){
    const {primary,matches}=anchor.intent
    for(const p of [primary,...matches.filter(p=>p!==primary&&p.visible)]){
      const el=$('node-'+p.node)
      if(!el)continue
      const box=el.getBoundingClientRect()
      const union={left:Math.min(r.left,box.left),right:Math.max(r.right,box.right),
        top:Math.min(r.top,box.top),bottom:Math.max(r.bottom,box.bottom)}
      if(union.right-union.left<=right-left&&union.bottom-union.top<=bottom-top)r=union
    }
  }
  const dx=Math.max(0,left-r.left)+Math.min(0,right-r.right)
  const dy=Math.max(0,top-r.top)+Math.min(0,bottom-r.bottom)
  if(Math.abs(dx)<1&&Math.abs(dy)<1)return
  workspace.camera.x+=dx
  workspace.camera.y+=dy
  applyView()
}
// Resolve the visible rectangle after wiring has removed the port picker.
export function revealAssumption(id){
  const el=$('node-'+id),w=el.offsetWidth,h=el.offsetHeight
  const board=$('board').getBoundingClientRect(),world=$('world').getBoundingClientRect()
  const {z}=workspace.camera,[x,y]=position(id)
  const upper=$('tools').querySelector('.board-zoom').getBoundingClientRect().bottom
  const side=boundX(4800,w)
  const left=Math.max(-side,Math.ceil((board.left-world.left)/z+w/2+8))
  const right=Math.min(side,Math.floor((board.right-world.left)/z-w/2-14))
  const top=Math.max(boundY(-4800,h),Math.ceil((upper-world.top)/z+h/2+22))
  const bottom=Math.floor((canvasArea().bottom-world.top)/z-h/2-18)
  const occupied=[]
  for(const [key,[u,v]] of settled){
    if(key===id)continue
    const node=$('node-'+key)
    occupied.push({x:u,y:v,w:node.offsetWidth,h:node.offsetHeight})
  }
  const obstacles=[...occupied]
  for(const panel of [$('shelf'),$('term-panel')]){
    const r=panel.getBoundingClientRect()
    if(!r.height||r.right<=board.left)continue
    obstacles.push({x:(r.left+r.width/2-world.left)/z,y:(r.top+r.height/2-world.top)/z,w:r.width/z,h:r.height/z})
  }
  const card={id,w,h,x,y,left,right,top,bottom,gapX:workspace.phone?8:28,gapY:workspace.phone?28:18}
  const visible=freePosition(card,obstacles)
  // When the viewport is full, find the closest gap just beyond its edge.
  const point=visible??freePosition({...card,x:clamp(x,left,right),y:clamp(y,top,bottom),
    left:-side,right:side,top:boundY(-4800,h),bottom:4800},occupied)??[x,y]
  const [u,v]=point
  if(u!==x||v!==y){
    setPosition(id,u,v)
    settled.set(id,point)
    measured.shared=false
    measured.bounds=null
    el.style.left=u+'px'
    el.style.top=v+'px'
  }
  if(!visible){
    workspace.camera.x+=(clamp(u,left,right)-u)*z
    workspace.camera.y+=(clamp(v,top,bottom)-v)*z
    applyView()
  }
}
// Mobile uses a fixed-width board. Measure rendered cards, including saved layouts.
function boundX(x,width,zoom=workspace.camera.z){
  if(!workspace.phone)return x
  const edge=phoneEdge(workspace.size.w,width,zoom)
  return clamp(x,-edge,edge)
}
function setPosition(id,x,y,board=session.board){
  const node=$('node-'+id)
  x=boundX(x,node.offsetWidth)
  y=boundY(y,node.offsetHeight)
  const pos=board.pos[workspace.phone?'phone':'desk']??={}
  pos[id]=[Math.round(clamp(x,-4800,4800)),Math.round(clamp(y,-4800,4800))]
}
// A taller case table can cover the first row. Pan only if the player was
// at the top of the page, keeping the zoom, layout and scrolled views intact.
export function revealFirstRow(previousTop){
  if(!workspace.phone||!settled.size)return
  const {camera,size}=workspace
  const first=Math.min(...Array.from(settled,([id,[,y]])=>y-$('node-'+id).offsetHeight/2))
  const target=overlayHeight()-size.cy-first*camera.z
  if(camera.y+size.cy+first*camera.z>=previousTop-1&&camera.y<target){
    camera.y=target
    applyView()
  }
}
function phoneRange(){
  const {camera,size}=workspace
  const top=overlayHeight()-size.cy-mobileTop*camera.z
  const height=(boardBounds()?.bottom??mobileTop)-mobileTop
  const space=phoneSpace()
  return {top,height,space,overflow:Math.max(0,height*camera.z-space)}
}
export function syncScroll(){
  const {camera}=workspace,range=phoneRange()
  if(!workspace.gesture&&camera.y!==phoneScroll(camera.y,range.top,range.space,range.height,camera.z)){
    applyView()
  }else updatePageJump(range)
}
function updatePageJump(range){
  const button=$('page-jump')
  if(!button)return
  const {top,overflow}=range
  const up=top-workspace.camera.y>=overflow-12
  const label=up?'回到画布上端':'跳到画布下端'
  if(button.hidden!==(overflow<=12))button.hidden=overflow<=12
  if(button.title===label)return
  button.title=label
  button.setAttribute('aria-label',label)
  button.classList.toggle('up',up)
}
export function jumpPage(){
  const {top,overflow}=phoneRange()
  workspace.camera.y=$('page-jump').classList.contains('up')?top:top-overflow
  applyView()
}
function applyView(origin){
  if(workspace.phone){
    const {camera}=workspace,range=phoneRange()
    camera.x=0
    camera.y=phoneScroll(camera.y,range.top,range.space,range.height,camera.z,origin)
    updatePageJump(range)
  }
  const {x,y,z}=workspace.camera
  $('world').style.transform='translate('+(workspace.size.cx+x)+'px,'+(workspace.size.cy+y)+'px) scale('+z+')'
  $('board').style.backgroundSize=23*z+'px '+23*z+'px'
  $('board').style.backgroundPosition=x+'px '+y+'px'
  workspace.map.invalidate()
}
// Move only the camera. A readable, visible card should stay under the pointer.
export function focusCard(el,force){
  const {camera,size,phone}=workspace
  const work=$('board').getBoundingClientRect()
  const {top,bottom}=phone?{
    top:$('tools').querySelector('.board-zoom').getBoundingClientRect().bottom-work.top+18,
    bottom:canvasArea().bottom-work.top-16
  }:deskSpace()
  const rect=el.getBoundingClientRect()
  if(!force&&rect.left>=work.left+10&&rect.right<=work.right-10&&
      rect.top>=work.top+top&&rect.bottom<=work.top+bottom)return
  const [x,y]=position(el.dataset.id)
  camera.x=-x*camera.z
  camera.y=(top+bottom)/2-size.cy-y*camera.z
  applyView()
}

// Fit the board between the upper toolbar and the bottom controls.
function deskSpace(){
  const work=$('board').getBoundingClientRect()
  return {width:workspace.size.w-2*deskMargin,top:$('tools').getBoundingClientRect().bottom-work.top+22,
    bottom:lowerPanelsTop()-work.top-18}
}
// The workspace stays full-size. Measure only the overlays that sit below
// the selected component's actions, including safe-area padding and wrapping.
function lowerPanelsTop(){
  const boxes=[$('dock').querySelector('.task-controls')]
  if(workspace.phone)boxes.push($('shelf'))
  else if($('shelf').getBoundingClientRect().bottom>boxes[0].getBoundingClientRect().top-72)boxes.push($('shelf'))
  return Math.min(...boxes.map(el=>el.getBoundingClientRect()).filter(r=>r.height).map(r=>r.top))
}
export {measure,mobileTop,maxZoom,overlayHeight,settled,boundY,settleBoard,cards,position,boundX,setPosition,applyView,deskSpace,lowerPanelsTop}
