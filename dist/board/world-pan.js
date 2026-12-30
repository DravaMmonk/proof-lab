import {$} from '../ui/dom.js'
import {session} from '../course/session.js'
import {workspace} from './workspace.js'
import {applyView,canvasArea,overlayHeight,mobileTop} from './layout.js'
import {sliceTarget} from './neighborhood.js'

// A vertical phone pan belongs to the page first. Only the part beyond its
// scroll range can move the local map, after a short hold at the edge.
export function workbenchPan({scene,animate,switchTo,introduce,refresh}){
  let drag,timer,extraX=0,extraY=0
  function offset(x,y){
    extraX=x;extraY=y
    const camera=workspace.camera
    $('board').style.backgroundPosition=(camera.x+x)+'px '+(camera.y+y)+'px'
    $('world').style.translate=x||y?x+'px '+y+'px':''
    refresh()
  }
  function cancel(){
    clearTimeout(timer)
    timer=null
    if(drag&&!drag.target&&!workspace.phone)Object.assign(workspace.camera,drag.start)
    if(drag)applyView()
    drag=null
    offset(0,0)
  }
  function camera(p){
    const {camera:{x,y,z},size}=workspace
    return {x:-p.u+(size.w/2-size.cx-x-extraX)/z,y:-p.v+(size.h/2-size.cy-y-extraY)/z,z}
  }
  function windowAt({x,y,z}){
    const {size}=workspace,rect=$('board').getBoundingClientRect()
    const {top,bottom}=canvasArea()
    const middle=(top+bottom)/2-rect.top
    const center=workspace.phone?(middle-overlayHeight())/z+mobileTop:(middle-size.cy-y)/z
    return {x:(size.w/2-size.cx-x)/z,y:center,w:size.w/z,h:(bottom-top)/z,
      top:top-rect.top,bottom:bottom-rect.top}
  }
  function start(g){
    const local=scene()
    const {top,bottom}=canvasArea(),board=$('board').getBoundingClientRect()
    return {origin:local.center.source,local,start:g.camera,offsetY:(top+bottom)/2-board.top-board.height/2,
      height:bottom-top,width:board.width,undo:session.undo,redo:session.redo,
      trail:session.sourceTrail,free:false}
  }
  function move(g,dx,dy){
    const {phone}=workspace
    const d=drag??=start(g)
    if(d.target){
      const u=dx-d.hitX,v=dy-d.hitY,distance=Math.hypot(d.hitX,d.hitY)
      const reverse=-(u*d.hitX+v*d.hitY)/distance
      if(reverse<Math.min(92,distance*.43)){
        offset(42*Math.tanh(u/110),42*Math.tanh(v/110))
        return
      }
      // The original pointer still owns the drag. Reverse it without
      // losing undo history, even if the two boards fit at different scales.
      switchTo(d.origin,'drag')
      Object.assign(session,{undo:d.undo,redo:d.redo,sourceTrail:d.trail})
      workspace.camera={...d.start}
      d.target=null
      d.returned=true
    }
    const travel=phone?Math.abs(dx)>Math.abs(dy)*.75: false
    workspace.camera.x=phone?0:d.start.x+dx
    workspace.camera.y=d.start.y+dy
    applyView(d.start.y)
    if(phone){
      const over=d.start.y+dy-workspace.camera.y
      if(travel&&Math.abs(dx)>12)d.free=true
      if(!d.free){
        if(Math.abs(over)>26){
          timer??=setTimeout(()=>{
            if(drag!==d||workspace.gesture!==g)return
            d.free=true
            move(g,d.dx,d.dy)
          },165)
          d.dx=dx;d.dy=dy
        }else{clearTimeout(timer);timer=null}
        offset(0,Math.max(-18,Math.min(18,over*.25)))
        return
      }
      offset(travel||Math.abs(dx)>36?dx:0,over)
    }
    if(workspace.port||workspace.moveTarget||session.busy||Math.hypot(dx,dy)<48)return
    const {x,y,z}=camera(d.local.center)
    const target=sliceTarget(d.local,x,y+d.offsetY/z,d.width/z,d.height/z)
    if(!target){d.returned=false;return}
    if(d.returned)return
    d.hitX=dx;d.hitY=dy;d.target=target
    switchTo(target,'drag')
    offset(0,0)
  }
  function release(){
    clearTimeout(timer);timer=null
    const d=drag
    if(!d)return
    drag=null
    const camera=workspace.camera
    if(!d.target&&!workspace.phone){
      const x=camera.x-d.start.x,y=camera.y-d.start.y
      Object.assign(camera,d.start)
      applyView()
      offset(x,y)
    }
    const x=extraX,y=extraY
    const finish=()=>{
      offset(0,0)
      if(d.target)introduce()
    }
    if(x||y)animate(176,k=>offset(x*(1-k)**3,y*(1-k)**3),finish)
    else finish()
  }
  return {move,release,cancel,camera,windowAt,active:()=>!!drag}
}
