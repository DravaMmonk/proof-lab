import {$} from './dom.js'
import {close,topDialog} from './dialogs.js'
import {mapBar} from './world-controls.js'
import {summary} from './summary.js'
import {bindMapGestures} from '../board/world-gestures.js'
import {taskAtPoint,directTap,focusTarget,frameRoutes,nearestReady,mapScales,mapView,travelView,pauseGate} from '../board/world-camera.js'

const centered=(t,z)=>({x:t.x,y:t.y,z})
export function mountAtlas({animate,interrupt,paint,prepare,refresh,signal,lockTravel,editorView,redraw,introduce}){
  const panel=$('atlas'),canvas=$('proof-map'),light=$('proof-light')
  const hint=$('atlas-hint')
  const browsing=()=>!panel.hidden
  const gate=pauseGate(265,pending=>panel.classList.toggle('waiting',pending))
  let map,current,limits,view,branches,selected,accent,keyTarget
  let pendingIntro=false
  function cancel(){
    gate.cancel()
    keyTarget=null
    hint.hidden=true
    if(branches){branches=null;refresh()}
    interrupt()
  }
  function full(){return centered(map.root,limits.full)}
  function draw(){
    const focus=view.z>=limits.near*.74?taskAtPoint(map,view.x,view.y):null
    if(focus!==selected){
      selected=focus
      accent=focus?[...focus.entries,...focus.exits]:[]
    }
    const grid=23*view.z*2**Math.max(0,Math.ceil(Math.log2(.62/view.z)))
    panel.style.backgroundSize=grid+'px '+grid+'px'
    panel.style.backgroundPosition=(limits.width/2-view.x*view.z)+'px '+(limits.height/2-view.y*view.z)+'px'
    paint(map,view,branches||accent,branches)
  }
  function travel(to,after,minimum=320){
    const from=view
    const zoom=Math.abs(Math.log2(to.z/from.z))
    const distance=Math.hypot(to.x-from.x,to.y-from.y)*Math.min(from.z,to.z)
    const duration=Math.min(760,Math.max(minimum,280+zoom*85+distance*.28))
    animate(duration,p=>{
      view=travelView(from,to,p)
      draw()
    },after)
  }
  function open(scene,part,paths){
    map=scene;current=part
    panel.hidden=false
    $('game').inert=true
    panel.prepend(canvas,light)
    mapBar(map.phone)
    limits=mapScales(map,panel.clientWidth,panel.clientHeight)
    selected=null;accent=[]
    view=editorView()
    branches=paths?.length?paths:null
    draw()
    panel.focus({preventScroll:true})
    if(branches){
      const goal=frameRoutes(map,limits,current.tile,paths)
      travel(goal,()=>signal(paths,'cross',1080,()=>{
        branches=null
        lockTravel(false)
        refresh()
      }),600)
    }else if(paths){
      const next=nearestReady(map,current)
      travel(next?centered(next,limits.near):full(),()=>{
        lockTravel(false)
        hint.textContent=next?'可继续探索 · '+next.number:'全部任务已完成'
        hint.hidden=false
      },600)
    }else travel(centered(current,limits.near))
  }
  function hide(){
    reset()
    if(!browsing())return
    panel.hidden=true
    $('game').inert=false
    $('board').prepend(canvas,light)
    pendingIntro=false
    branches=map=selected=current=accent=null
    refresh()
  }

  function resize(){
    if(!browsing()||!panel.clientWidth||!panel.clientHeight)return
    if(limits.width===panel.clientWidth&&limits.height===panel.clientHeight)return
    if(!panel.inert)reset()
    const old=limits
    limits=mapScales(map,panel.clientWidth,panel.clientHeight)
    if(!panel.inert)view=view.z<=old.full+.001?full():mapView(map,limits,view,view.z*limits.near/old.near)
    refresh()
  }
  function enter(part){
    if(part.status==='locked'){
      hint.textContent=part.number+' 尚未解锁'
      hint.hidden=false
      return
    }
    lockTravel(true)
    if(part!==current){
      const {x,y}=part
      prepare(part)
      current=part
      pendingIntro=true
      // The first measurement may widen the level. Keep the chosen task
      // at the same screen point while the packed atlas changes underneath.
      view={x:view.x+part.x-x,y:view.y+part.y-y,z:view.z}
      limits=mapScales(map,panel.clientWidth,panel.clientHeight)
      selected=null;accent=[]
    }
    travel(editorView(),()=>{
      const show=pendingIntro
      hide()
      redraw()
      if(show){
        lockTravel(true)
        introduce()
      }
    },480)
  }
  function settle(){
    const part=focusTarget(map,limits,view)
    if(part)gate.wait(()=>{
      if(browsing()&&!topDialog()&&part===focusTarget(map,limits,view))enter(part)
    })
  }
  function tap(x,y){
    const u=view.x+x/view.z,v=view.y+y/view.z
    const part=taskAtPoint(map,u,v)
    if(!part)return
    if(directTap(part,limits,view.z,u,v))enter(part)
    else travel(centered(part,limits.near))
  }
  const reset=bindMapGestures(canvas,{
    get browsing(){return browsing()},
    start(){cancel();return view},
    change(base,factor,dx,dy,sx,sy){
      view=mapView(map,limits,base,base.z*factor,dx,dy,sx,sy)
      refresh()
    },tap,settle,cancel
  })
  function action(key){
    if(key==='recap'){close();summary();return}
    if(!browsing())return
    cancel()
    switch(key){
      case 'return':if(topDialog())close();enter(current);break
      case 'current':travel(centered(current,limits.near));break
      case 'full':travel(full());break
      case 'minus':travel(mapView(map,limits,view,view.z/1.55));break
      case 'plus':travel(mapView(map,limits,view,view.z*1.55),settle);break
    }
  }
  function keyboard(e){
    if(topDialog()||e.ctrlKey||e.metaKey||e.altKey)return
    const delta={ArrowUp:[0,-1],ArrowDown:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
    const key={Escape:'return',Home:'current','+':'plus','=':'plus','-':'minus',End:'full'}[e.key]
    // Consecutive keystrokes act on the requested task even while the
    // camera is still crossing the previous one.
    const part=keyTarget??taskAtPoint(map,view.x,view.y)
    if(delta){
      panel.focus({preventScroll:true})
      const [dx,dy]=delta
      const sibling=dy&&part?.tile.sections[part.step+dy]
      const next=sibling||(part?map.neighbor(part.tile,dx,dy):map.at(view.x+dx*map.w,view.y+dy*map.h))?.active
      if(next){
        cancel()
        keyTarget=next
        travel(centered(next,Math.max(limits.near,view.z)),()=>{
          keyTarget=null
          settle()
        })
      }
    }else if(key)action(key)
    else if(e.key==='Enter'&&!e.target.closest('button')&&part){cancel();enter(part)}
    else return
    e.preventDefault()
  }
  new ResizeObserver(resize).observe(panel)
  const leave=()=>{if(browsing()&&!panel.inert)reset()}
  window.addEventListener('blur',leave)
  document.addEventListener('visibilitychange',leave)
  return {browsing,open,draw,hide,cancel,action,keyboard}
}
