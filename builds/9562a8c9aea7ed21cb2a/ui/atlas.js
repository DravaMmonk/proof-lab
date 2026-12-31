import {$} from './dom.js'
import {close,topDialog} from './dialogs.js'
import {mapBar} from './world-controls.js'
import {summary} from './summary.js'
import {bindMapGestures} from '../board/world-gestures.js'
import {focusTarget,frameRoutes,mapScales,mapView,travelView,pauseGate} from '../board/world-camera.js'

const centered=(t,z)=>({x:t.x,y:t.y,z})
export function mountAtlas({animate,interrupt,paint,play,refresh,signal}){
  const panel=$('atlas'),canvas=$('proof-map'),light=$('proof-light')
  const browsing=()=>!panel.hidden
  const gate=pauseGate(265,pending=>panel.classList.toggle('waiting',pending))
  let map,current,limits,view,branches,selected,accent
  function cancel(){
    gate.cancel()
    if(branches){branches=null;refresh()}
    interrupt()
  }
  function manual(){
    cancel()
    selected=null
  }
  function full(){return centered(map.root,limits.full)}
  function draw(){
    const tile=map.at(view.x,view.y)
    const focus=view.z>=limits.near*.74?tile:null
    if(focus!==selected){
      selected=focus
      accent=focus?map.links.filter(w=>w.from.tile===focus||w.to.tile===focus):[]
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
  function open(scene,part,origin,paths){
    map=scene;current=part
    panel.hidden=false
    $('game').inert=true
    panel.prepend(canvas,light)
    mapBar(map.phone)
    limits=mapScales(map,panel.clientWidth,panel.clientHeight)
    branches=paths;selected=null;accent=[]
    view=origin
    panel.focus({preventScroll:true})
    if(paths){
      const goal=frameRoutes(map,limits,current.tile,paths)
      travel(goal,()=>signal(paths,'cross',1080,()=>{branches=null;refresh()}),600)
    }else travel(centered(current.tile,limits.near))
  }
  function hide(){
    reset()
    if(!browsing())return
    panel.hidden=true
    $('game').inert=false
    $('board').prepend(canvas,light)
    branches=map=selected=current=accent=null
    refresh()
  }

  function resize(){
    if(!browsing()||!panel.clientWidth||!panel.clientHeight)return
    if(limits.width===panel.clientWidth&&limits.height===panel.clientHeight)return
    reset()
    const old=limits
    limits=mapScales(map,panel.clientWidth,panel.clientHeight)
    view=view.z<=old.full+.001?full():mapView(map,limits,view,view.z*limits.near/old.near)
    refresh()
  }
  function enter(tile){
    const part=tile===current.tile?current:tile.active
    if(part.status==='locked')return
    travel(centered(part,limits.focus),()=>{
      hide()
      play(part)
    },480)
  }
  function settle(){
    const tile=focusTarget(map,limits,view)
    if(tile)gate.wait(()=>{
      if(browsing()&&!topDialog()&&tile===focusTarget(map,limits,view))enter(tile)
    })
  }
  function tap(x,y){
    const t=map.at(view.x+x/view.z,view.y+y/view.z)
    if(!t)return
    if(view.z<limits.near*.73||t.status==='locked')travel(centered(t,Math.max(view.z,limits.near)))
    else enter(t)
  }
  const reset=bindMapGestures(canvas,{
    get browsing(){return browsing()},
    start(){manual();return view},
    change(base,factor,dx,dy,sx,sy){
      view=mapView(map,limits,base,base.z*factor,dx,dy,sx,sy)
      refresh()
    },tap,settle,cancel
  })
  function action(key){
    if(key==='recap'){close();summary();return}
    if(!browsing())return
    manual()
    switch(key){
      case 'return':if(topDialog())close();hide();break
      case 'current':travel(centered(current.tile,limits.near));break
      case 'full':travel(full());break
      case 'minus':travel(mapView(map,limits,view,view.z/1.55));break
      case 'plus':travel(mapView(map,limits,view,view.z*1.55),settle);break
    }
  }
  function keyboard(e){
    if(topDialog()||e.ctrlKey||e.metaKey||e.altKey)return
    const delta={ArrowUp:[0,-1],ArrowDown:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
    const key={Escape:'return',Home:'current','+':'plus','=':'plus','-':'minus',End:'full'}[e.key]
    const t=map.at(view.x,view.y)
    if(delta){
      manual()
      const [dx,dy]=delta
      const n=t?map.neighbor(t,dx,dy):map.at(view.x+dx*map.w,view.y+dy*map.h)
      if(n)travel(centered(n,Math.max(limits.near,view.z)),settle)
    }else if(key)action(key)
    else if(e.key==='Enter'&&!e.target.closest('button')&&t){manual();enter(t)}
    else return
    e.preventDefault()
  }
  new ResizeObserver(resize).observe(panel)
  window.addEventListener('blur',reset)
  document.addEventListener('visibilitychange',reset)
  return {browsing,open,draw,hide,cancel,action,keyboard}
}
