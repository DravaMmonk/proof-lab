import {$} from '../ui/dom.js'
import {workspace} from './workspace.js'
import {session} from '../course/session.js'
import {pushCards} from './flow.js'
import {dragTo,rebound} from './drag.js'
import {boardCards,cardBox,position,visibleArea} from './layout.js'
import {draftGate,draw} from './render.js'

// Only detached boxes move during a gesture. Save their last visible positions on drop.
export function beginPreview(id,kind){
  const cards=boardCards(),home=new Map()
  const area=visibleArea(),origin=$('world').getBoundingClientRect(),z=workspace.camera.z
  const byId=new Map(cards.map(c=>[c.id,c]))
  for(const [socket,source] of Object.entries(session.board.links)){
    const a=byId.get(source),b=byId.get(socket.split('.')[0])
    if(a&&b){
      a.peers??=[]
      b.peers??=[]
      a.peers.push(b)
      b.peers.push(a)
    }
  }
  for(const c of cards){
    c.view={
      left:Math.ceil((area.left-origin.left)/z+c.w/2),right:Math.floor((area.right-origin.left)/z-c.w/2),
      top:Math.ceil((area.top-origin.top)/z+c.h/2),bottom:Math.floor((area.bottom-origin.top)/z-c.h/2)
    }
    const xy=position(c.id)
    home.set(c.id,xy)
    c.x=xy[0];c.y=xy[1]
  }
  const adding=!id
  if(adding){
    id='p'+session.board.uid
    const gate=draftGate(kind,id)
    cards.push(cardBox(gate,id,0,0))
    gate.style.transform='translate(-50%,-50%) scale('+workspace.camera.z+')'
  }
  const moving=cards.find(c=>c.id===id)
  let frame,last,active=false
  function paint(){
    for(const c of cards){
      if(c===moving&&(adding||!active))continue
      c.el.style.left=c.x+'px'
      c.el.style.top=c.y+'px'
    }
    draw()
    workspace.map.preview(byId)
  }
  function tick(now){
    frame=null
    if(!rebound(cards,moving,home,Math.max(1,now-last)))return
    last=now
    paint()
    frame=requestAnimationFrame(tick)
  }
  function stop(){
    cancelAnimationFrame(frame)
    workspace.map.preview()
    frame=null
  }
  function show(point,cursor){
    if(point){
      if(adding&&!active){
        moving.x=Math.round(point[0])
        moving.y=Math.round(point[1])
        const layout=pushCards(cards,id)
        if(layout)for(const c of cards)[c.x,c.y]=layout.get(c.id)
        active=!!layout
      }else{
        dragTo(cards,moving,point)
        active=true
      }
      if(active&&!frame){
        last=performance.now()
        frame=requestAnimationFrame(tick)
      }
    }else{
      stop()
      active=false
      for(const c of cards)if(home.has(c.id))[c.x,c.y]=home.get(c.id)
    }
    if(cursor){
      const [x,y]=active?[moving.x,moving.y].map((v,i)=>cursor[i]+(v-point[i])*workspace.camera.z):cursor
      moving.el.style.left=x+'px'
      moving.el.style.top=y+'px'
    }
    paint()
  }
  function finish(){
    stop()
    return active?new Map(cards.map(c=>[c.id,[c.x,c.y]])):undefined
  }
  return {show,stop,finish}
}
