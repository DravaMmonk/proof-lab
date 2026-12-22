import {flowLayout,portraitLayout,spacing,freePosition,desktopTrayLayout,trayLayout,separateCards,resizeAnchors,pushCards} from './flow.js'
import {$,all,clamp} from '../ui/dom.js'
import {session} from '../course/session.js'
import {openSlot,phoneSlot,deskSlot} from './open-slot.js'
import {placementGuide} from './tray-intent.js'
import {workspace} from './workspace.js'

function measure(){
  const w=$('board').clientWidth,h=$('board').clientHeight
  workspace.size={w,h,cx:w/2,cy:h/2+(workspace.phone?15:18)}
}
// Anchor the default rows below the opening overlays.
const mobileTop=-292
export const minZoom=()=>workspace.phone?.25:.08
const maxZoom=()=>workspace.phone?1.8:2.4

const cards={localEntries:[]}
const position=id=>settled.get(id)
function overlayHeight(){
  const toolbar=$('tools').querySelector('.board-zoom')
  const inset=toolbar.getBoundingClientRect().bottom-$('board').getBoundingClientRect().top+24
  // Keep pan bounds stable when only the floating task is toggled.
  const extra=workspace.closed&&!workspace.casesOpen?$('mission').offsetHeight+10:0
  return inset+extra
}
// The toolbar sets the opening camera, not the edge of the dotted canvas.
let canvasTop=mobileTop,settled=new Map(),measured
function boundY(y,height){
  return workspace.phone?Math.max(y,Math.ceil(canvasTop+height/2)):y
}
export function cardBox(el,id,x,y){
  const w=el.offsetWidth,h=el.offsetHeight,side=boundX(4800,w)
  return {id,el,w,h,x,y,flowAxis:workspace.phone?'y':'x',left:-side,right:side,top:workspace.phone?boundY(-4800,h):-4800,
    bottom:4800,gapX:workspace.phone?8:28,gapY:workspace.phone?28:18}
}
export function boardCards(){
  return all('.node',$('pieces')).map(el=>cardBox(el,el.dataset.id))
}
export function phoneSpace(){
  return Math.floor(visibleArea().bottom-$('board').getBoundingClientRect().top-overlayHeight())
}
export function arrangedPositions(boxes=boardCards()){
  const {phone,size}=workspace
  if(phone)return portraitLayout(boxes,session.board.links,size.w,mobileTop,phoneSpace()-8)
  const {width,top,bottom}=deskSpace()
  return flowLayout(boxes,session.board.links,false,size.w,0,width,bottom-top)
}
export function visibleArea(){
  const board=$('board').getBoundingClientRect()
  const top=$('tools').getBoundingClientRect().bottom+22
  const bottom=Math.min(lowerPanelsTop(),board.top+termsTop())-20
  return {left:board.left+16,right:board.right-16,top,bottom}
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
  const guide=target&&placementGuide(anchor.intent,phone,part,preferred)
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
  let placement=locate(view)
  // Pan only when the visible area cannot accommodate the card.
  if(!placement.slot){
    const row=part.h+part.gapY+32/z
    const top=phone?Math.max(view.top-row,canvasTop+(area.top-$('board').getBoundingClientRect().top)/z):view.top-row
    // A goal can already sit below the tray after an earlier insertion.
    const bottom=phone?Math.max(view.bottom,...others.map(c=>c.y+c.h/2)):view.bottom
    const extended={...view,top,bottom:bottom+row}
    placement=phone?locate(extended):{slot:openSlot(part,obstacles,extended,wires,
      [(view.left+view.right)/2,(view.top+view.bottom)/2])}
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
  if(workspace.phone)canvasTop=mobileTop-overlayHeight()/workspace.layoutScale
  const cards=boardCards()
  const mode=workspace.phone?'phone':'desk'
  const saved=session.board.pos[mode]??{}
  // Font changes can resize a card without creating a new board edit.
  const same=measured?.board===session.board&&measured.task===session.task&&measured.mode===mode
  if(priority?.resize||(!priority&&same)){
    priority=resizeAnchors(cards,measured.sizes)
  }
  const missing=cards.filter(c=>!saved[c.id])
  if(missing.length&&!priority?.insert){
    const positions=arrangedPositions(cards)
    if(!positions)return false
    for(const c of missing)[c.x,c.y]=positions[c.id]
    // A newly visible assumption must yield to the player's existing layout.
    if(missing.length<cards.length)cards.sort((a,b)=>Number(!saved[a.id])-Number(!saved[b.id]))
  }
  for(const c of cards)if(saved[c.id])[c.x,c.y]=saved[c.id]
  // Restore the width of a fitted layout before resolving collisions.
  if(workspace.phone&&!priority){
    for(const c of cards){
      const side=Math.ceil(Math.abs(c.x))
      if(side<=c.right)continue
      workspace.layoutScale=Math.min(workspace.layoutScale,(workspace.size.w-16)/(2*side+c.w))
    }
    for(const c of cards){
      c.right=boundX(4800,c.w)
      c.left=-c.right
    }
  }
  let result
  if(priority?.move)result=pushCards(cards,priority.move)
  else if(!priority?.insert){
    if(priority instanceof Set)for(const c of cards){
      if(settled.has(c.id))[c.x,c.y]=settled.get(c.id)
    }
    result=separateCards(cards,priority,session.board.links)
  }else result=insertCard(cards,priority)
  if(!result)return false
  measured={board:session.board,task:session.task,mode,sizes:new Map(cards.map(({id,w,h})=>[id,{w,h}]))}
  settled=result
  for(const {id,el,x,y} of cards){
    const [u,v]=settled.get(id)
    el.style.left=u+'px'
    el.style.top=v+'px'
    if(priority&&(priority instanceof Set||id===priority.insert||u!==x||v!==y)){
      const positions=session.board.pos[mode]??={}
      positions[id]=[u,v]
    }
  }
  return true
}
// Move just enough to keep a new or expanded card clear of the panels.
export function revealCard(id){
  const r=$('node-'+id).getBoundingClientRect()
  const {left,right,top,bottom}=visibleArea()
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
  const bottom=Math.floor((lowerPanelsTop()-world.top)/z-h/2-18)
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
function boundX(x,width){
  if(!workspace.phone)return x
  const edge=Math.max(0,Math.floor((workspace.size.w/2-8)/workspace.layoutScale-width/2))
  return clamp(x,-edge,edge)
}
function setPosition(id,x,y,board=session.board){
  const node=$('node-'+id)
  x=boundX(x,node.offsetWidth)
  y=boundY(y,node.offsetHeight)
  const pos=board.pos[workspace.phone?'phone':'desk']??={}
  pos[id]=[Math.round(clamp(x,-4800,4800)),Math.round(clamp(y,-4800,4800))]
}
function applyView(){
  if(workspace.phone){
    // Zooming out can expose more working space. Zooming in must never
    // narrow placement bounds and push existing cards into each other.
    if(workspace.camera.z<workspace.layoutScale){
      workspace.layoutScale=workspace.camera.z
      canvasTop=mobileTop-overlayHeight()/workspace.layoutScale
    }
    const range=workspace.size.w/2*Math.max(0,workspace.camera.z/workspace.layoutScale-1)
    workspace.camera.x=clamp(workspace.camera.x,-range,range)
    let bottom=mobileTop
    for(const node of all('.node',$('pieces'))){
      const id=node.dataset.id
      const [,y]=position(id)
      bottom=Math.max(bottom,y+node.offsetHeight/2)
    }
    // Allow panning past floating controls without resizing or refitting the board.
    const clearance=Math.max($('controls').offsetHeight+$('shelf').offsetHeight+48,
      workspace.size.h-termsTop()+20)
    const top=-workspace.size.cy-canvasTop*workspace.camera.z
    const limit=workspace.size.h-workspace.size.cy-bottom*workspace.camera.z-clearance
    workspace.camera.y=clamp(workspace.camera.y,Math.min(limit,top),top)
  }
  const {x,y,z}=workspace.camera
  $('world').style.transform='translate('+(workspace.size.cx+x)+'px,'+(workspace.size.cy+y)+'px) scale('+z+')'
  $('board').style.backgroundSize=23*z+'px '+23*z+'px'
  $('board').style.backgroundPosition=x+'px '+y+'px'
  $('tools').querySelector('[data-do="minus"]').disabled=z<=minZoom()
  $('tools').querySelector('[data-do="plus"]').disabled=z>=maxZoom()
  if($('zoom'))$('zoom').textContent=Math.round(z*100)+'%'
}
function termsTop(){
  if(!workspace.phoneTermsOpen)return workspace.size.h
  return $('term-panel').getBoundingClientRect().top-$('board').getBoundingClientRect().top
}

// Move only the camera. A readable, visible card should stay under the pointer.
export function focusCard(el,force){
  const {camera,size,phone}=workspace
  const work=$('board').getBoundingClientRect()
  const {top,bottom}=phone?{
    top:$('tools').querySelector('.board-zoom').getBoundingClientRect().bottom-work.top+18,
    bottom:Math.min(termsTop(),lowerPanelsTop()-work.top)-16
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
  return {width:workspace.size.w-84,top:$('tools').getBoundingClientRect().bottom-work.top+22,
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
function zoom(factor,dx=0,dy=0){
  const z=clamp(workspace.camera.z*factor,minZoom(),maxZoom())
  if(z===workspace.camera.z)return
  workspace.camera.x=dx+(workspace.camera.x-dx)*z/workspace.camera.z
  workspace.camera.y=dy+(workspace.camera.y-dy)*z/workspace.camera.z
  workspace.camera.z=z
  applyView()
}

export {measure,mobileTop,maxZoom,overlayHeight,settled,boundY,settleBoard,cards,position,boundX,setPosition,applyView,deskSpace,lowerPanelsTop,zoom}
