import {$} from '../ui/dom.js'
import {session} from '../course/session.js'
import {workspace} from './workspace.js'
import {applyView,canvasArea,overlayHeight,mobileTop} from './layout.js'
import {sliceAt} from './neighborhood.js'

// A vertical phone pan belongs to the page first. Only the part beyond its
// scroll range can move the local map, after a short hold at the edge.
export function workbenchPan({scene,animate,switchTo,refresh,hint}){
  let drag,timer,extraX=0,extraY=0
  function offset(x,y){
    extraX=x;extraY=y
    const camera=workspace.camera
    $('board').style.backgroundPosition=(camera.x+x)+'px '+(camera.y+y)+'px'
    $('world').style.translate=x||y?x+'px '+y+'px':''
    refresh()
  }
  function endDrag(){
    clearTimeout(timer)
    timer=null
    drag=null
    hint.hidden=true
    hint.classList.remove('target')
    hint.style.top=''
  }
  function cancel(){
    endDrag()
    if(extraX||extraY)offset(0,0)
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
    const short=workspace.phone&&document.body.clientHeight<660
    hint.style.top=(short?31:top-board.top-$('tools').offsetHeight/2)+'px'
    hint.classList.add('target')
    return {local,start:g.camera,offsetY:(top+bottom)/2-board.top-board.height/2,
      height:bottom-top,width:board.width,scrollable:workspace.phone&&!$('page-jump').hidden,free:true}
  }

  // Preview the actual neighbor under the viewport. Entering a task
  // rebuilds the editor and saves the active slot, so only do it on drop.
  function preview(d){
    const {x,y,z}=camera(d.local.center)
    const candidate=d.free&&!workspace.port&&!workspace.moveTarget&&!session.busy&&Math.hypot(extraX,extraY)>=48
      ?sliceAt(d.local,x,y+d.offsetY/z,d.width/z,d.height/z):undefined
    if(candidate===d.candidate)return
    d.candidate=candidate
    hint.hidden=!candidate
    if(candidate)hint.textContent=candidate.status==='locked'?candidate.number+' 尚未解锁':'松开进入 '+candidate.number
  }
  function move(g,dx,dy){
    const d=drag??=start(g)
    if(workspace.phone){
      const travel=Math.abs(dx)>Math.abs(dy)*.75
      workspace.camera.y=d.start.y+dy
      applyView(d.start.y)
      const over=d.start.y+dy-workspace.camera.y
      // Track the finger immediately, but don't turn a fast scroll to the
      // end of a long proof into a level change.
      const edge=Math.abs(over)>26?Math.sign(over):0
      if(d.edge!==edge){
        clearTimeout(timer)
        d.edge=edge
        d.held=false
        if(edge&&d.scrollable)timer=setTimeout(()=>{
          d.held=d.free=true
          preview(d)
        },165)
      }
      d.free=!d.scrollable||d.held||travel&&Math.abs(dx)>12
      offset(travel||Math.abs(dx)>36?dx:0,over)
    }else offset(dx,dy)
    preview(d)
  }
  function release(){
    const target=drag?.candidate
    endDrag()
    if(target&&target.status!=='locked'){
      switchTo(target.sections[0].source,'drag')
      offset(0,0)
      return
    }
    const x=extraX,y=extraY
    if(x||y)animate(280,k=>offset(x*(1-k)**3,y*(1-k)**3))
  }
  return {move,release,cancel,camera,windowAt,active:()=>!!drag}
}
