import {freePosition,desktopTrayLayout,trayLayout,separateCards} from './flow.js'
import {$,all,clamp} from '../ui/dom.js'
import {session} from '../course/session.js'
import {workspace} from './workspace.js'

function measure(){
  const w=$('board').clientWidth,h=$('board').clientHeight
  workspace.size={w,h,cx:w/2,cy:h/2+(workspace.phone?15:18)}
}
// Anchor the default rows below the opening overlays.
const mobileTop=-292
const maxZoom=()=>workspace.phone?1.8:2.4

// Size the gap by the contents between terminals, independent of screen height.
const mobileRowGap=144
function mobileRows(n){return n<=2?n:Math.ceil(n/2)}
const inputRows=()=>Math.max(1,Math.ceil((session.task.given.length+cards.localEntries.length)/3))
const inputSpace=()=>workspace.phone?(inputRows()-1)*134:0
function mobileOrigin(){
  const rows=mobileRows(session.board.nodes.length)
  const gap=rows?228+(rows-1)*mobileRowGap:session.lesson.tray.length?144:164
  return mobileTop+50+inputSpace()+gap/2
}
function overlayHeight(){
  const toolbar=$('tools').querySelector('.board-zoom')
  const inset=toolbar.getBoundingClientRect().bottom-$('board').getBoundingClientRect().top+24
  // Keep pan bounds stable when only the floating task is toggled.
  const extra=workspace.closed?$('mission').offsetHeight+10:0
  return inset+extra
}
// The toolbar sets the opening camera, not the edge of the dotted canvas.
let canvasTop=mobileTop,settled=new Map()
function boundY(y,height){
  return workspace.phone?Math.max(y,Math.ceil(canvasTop+height/2)):y
}
export function cardBox(el,id,x,y){
  const w=el.offsetWidth,h=el.offsetHeight,side=boundX(4800,w)
  return {id,el,w,h,x,y,left:-side,right:side,top:workspace.phone?boundY(-4800,h):-4800,
    bottom:4800,gapX:workspace.phone?8:28,gapY:workspace.phone?28:18}
}
export function boardCards(){
  return all('.node',$('pieces')).map(el=>cardBox(el,el.dataset.id,...position(el.dataset.id)))
}
function settleBoard(priority){
  settled.clear()
  if(workspace.phone)canvasTop=mobileTop-overlayHeight()/workspace.minZoom
  const cards=boardCards()
  // A new local is placed in the remaining space after the manual drop.
  if(typeof priority==='string'&&priority.startsWith('p')){
    const local=cards.findIndex(c=>c.id==='l'+priority.slice(1)&&!placedPosition(c.id))
    if(local>=0)cards.push(...cards.splice(local,1))
  }
  let result
  if(!priority?.insert)result=separateCards(cards,priority)
  else if(workspace.phone)result=trayLayout(cards,priority.insert,mobileTop,priority.anchor)
  else{
    const {top,bottom}=deskSpace()
    result=desktopTrayLayout(cards,priority.insert,bottom-top,priority.anchor)
  }
  if(!result)return false
  settled=result
  for(const {id,el,x,y} of cards){
    const [u,v]=settled.get(id)
    el.style.left=u+'px'
    el.style.top=v+'px'
    if(priority&&(id===priority.insert||u!==x||v!==y)){
      const positions=session.board.pos[workspace.phone?'phone':'desk']??={}
      positions[id]=[u,v]
    }
  }
  return true
}
// Keep the new card clear of the task and tray on tall proofs.
export function revealInsertion(id){
  const r=$('node-'+id).getBoundingClientRect()
  const top=$('tools').querySelector('.board-zoom').getBoundingClientRect().bottom+20
  const bottom=lowerPanelsTop()-18
  const dy=Math.max(0,top-r.top)+Math.min(0,bottom-r.bottom)
  if(dy){workspace.camera.y+=dy;applyView()}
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
// Keep automatically paired cards apart when a formula expands.
const rowOffsets=new Map()
const cards={layoutNodes:[],localEntries:[]}
function placedPosition(id){
  const mode=workspace.phone?'phone':'desk'
  return session.board.pos[mode]?.[id]??session.lesson.start.pos[mode]?.[id]
}
function spaceRows(){
  if(session.board.nodes.length<(workspace.phone?3:4))return
  const pairs=[]
  for(let i=0;i+1<session.board.nodes.length;i+=2){
    const a=cards.layoutNodes[i].id,b=cards.layoutNodes[i+1].id
    if(placedPosition(a)||placedPosition(b))continue
    const left=$('node-'+a),right=$('node-'+b)
    pairs.push({a,b,left,right,w:left.offsetWidth,v:right.offsetWidth})
  }
  for(const {a,b,left,right,w,v} of pairs){
    const gap=workspace.phone?16:32,base=workspace.phone?176:230
    const available=workspace.phone?workspace.size.w-20-gap:Infinity
    // Give unused space from the shorter card to its neighbour.
    const l=Math.min(w,available-Math.min(v,available/2))
    const r=Math.min(v,available-l)
    if(l<w)left.style.maxWidth=l+'px'
    if(r<v)right.style.maxWidth=r+'px'
    const distance=Math.max(base,(l+r)/2+gap)
    const shift=workspace.phone?(l-r)/4:0
    for(const [id,el,x] of [[a,left,shift-distance/2],[b,right,shift+distance/2]]){
      rowOffsets.set(id,x)
      el.style.left=x+'px'
    }
  }
}
// Leave room for the ports of widened cards on the outer edges of a desktop row.
function spaceTerminals(){
  if(workspace.phone||!session.board.nodes.length)return
  let left=0,right=0
  for(const {id} of session.board.nodes){
    if(placedPosition(id))continue
    const [x]=position(id),half=$('node-'+id).offsetWidth/2
    left=Math.min(left,x-half)
    right=Math.max(right,x+half)
  }
  for(const el of all('.node[data-io]',$('pieces'))){
    const {id}=el.dataset
    if(placedPosition(id))continue
    const [x]=position(id),margin=el.offsetWidth/2+46
    const target=/^[sl]/.test(id)?Math.min(x,left-margin):Math.max(x,right+margin)
    rowOffsets.set(id,target)
    el.style.left=target+'px'
  }
}
function position(id){
  if(settled.has(id))return settled.get(id)
  const stored=placedPosition(id)
  if(stored)return stored
  const src=/^[sl]/.test(id),end=id[0]==='t'
  const {w,h}=workspace.size
  if(src||end){
    const n=src?session.task.given.length+cards.localEntries.length:session.task.goals.length
    const i=id.startsWith('l')?session.task.given.length+cards.localEntries.findIndex(([k])=>k===id):+id.slice(1),f=i-(n-1)/2
    if(workspace.phone){
      const first=mobileTop+50
      if(src&&n>3){
        const cols=Math.ceil(n/inputRows()),row=Math.floor(i/cols),count=Math.min(cols,n-row*cols)
        return [(i%cols-(count-1)/2)*Math.min(170,(w-12)/count),first+row*134]
      }
      return [f*Math.min(170,(w-12)/n),end?2*mobileOrigin()-first-inputSpace():first]
    }
    const room=session.board.nodes.length===3?418:session.board.nodes.length>1?354:session.board.nodes.length?254:170
    const span=session.lesson.presentation.mode!=='proof'?Math.min(370,(w-260)*.43):Math.min(430,(w-245)*.46)
    return [rowOffsets.get(id)??(end?1:-1)*Math.max(room,span),f*Math.max(115,Math.min(158,(h-115)/Math.max(2.5,n)))]
  }
  const i=cards.layoutNodes.findIndex(n=>n.id===id),n=cards.layoutNodes.length
  if(n===1)return [0,workspace.phone?mobileOrigin():0]
  if(workspace.phone){
    const cols=n>2?2:1
    const mid=n%2===1&&i===n-1
    return [rowOffsets.get(id)??(mid?0:cols===2?88*(i%2?1:-1):(i?28:-28)),mobileOrigin()+(Math.floor(i/cols)-(mobileRows(n)-1)/2)*mobileRowGap]
  }
  if(n===2)return [(i?1:-1)*Math.min(136,Math.max(98,(w-465)/4)),(i?1:-1)*(w<940?76:45)]
  if(n===3){
    if(session.lesson.presentation.layout==='parallel')return [i===2?125:-125,i===2?0:(i?90:-90)]
    return [[-186,-82],[0,84],[180,-76]][i]
  }
  return [rowOffsets.get(id)??((i%2)-.5)*230,(Math.floor(i/2)-(Math.ceil(n/2)-1)/2)*158]
}
// Mobile uses a fixed-width board. Measure rendered cards, including saved layouts.
function boundX(x,width){
  if(!workspace.phone)return x
  const edge=Math.max(0,Math.floor((workspace.size.w/2-8)/workspace.minZoom-width/2))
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
    const range=workspace.size.w/2*Math.max(0,workspace.camera.z/workspace.minZoom-1)
    workspace.camera.x=clamp(workspace.camera.x,-range,range)
    let bottom=mobileTop
    for(const node of all('.node',$('pieces'))){
      const id=node.dataset.id
      const [,y]=position(id)
      bottom=Math.max(bottom,y+node.offsetHeight/2)
    }
    // Allow panning past floating controls without resizing or refitting the board.
    const clearance=$('controls').offsetHeight+$('shelf').offsetHeight+48
    const top=-workspace.size.cy-canvasTop*workspace.camera.z
    const limit=workspace.size.h-workspace.size.cy-bottom*workspace.camera.z-clearance
    workspace.camera.y=clamp(workspace.camera.y,Math.min(limit,top),top)
  }
  const {x,y,z}=workspace.camera
  $('world').style.transform='translate('+(workspace.size.cx+x)+'px,'+(workspace.size.cy+y)+'px) scale('+z+')'
  $('board').style.backgroundSize=23*z+'px '+23*z+'px'
  $('board').style.backgroundPosition=x+'px '+y+'px'
  $('tools').querySelector('[data-do="minus"]').disabled=z<=workspace.minZoom
  $('tools').querySelector('[data-do="plus"]').disabled=z>=maxZoom()
  if($('zoom'))$('zoom').textContent=Math.round(z*100)+'%'
}
// Fit the board between the upper toolbar and the bottom controls.
function deskSpace(){
  const work=$('board').getBoundingClientRect()
  return {top:$('tools').getBoundingClientRect().bottom-work.top+22,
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
  const z=clamp(workspace.camera.z*factor,workspace.minZoom,maxZoom())
  if(z===workspace.camera.z)return
  workspace.camera.x=dx+(workspace.camera.x-dx)*z/workspace.camera.z
  workspace.camera.y=dy+(workspace.camera.y-dy)*z/workspace.camera.z
  workspace.camera.z=z
  applyView()
}

export {measure,mobileTop,maxZoom,inputRows,overlayHeight,settled,boundY,settleBoard,rowOffsets,cards,spaceRows,spaceTerminals,position,boundX,setPosition,applyView,deskSpace,lowerPanelsTop,zoom}
