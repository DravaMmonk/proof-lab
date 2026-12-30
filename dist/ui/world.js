import {$} from './dom.js'
import {topDialog,close} from './dialogs.js'
import {showDirectory} from './map.js'
import {mapBar,mapTarget,mapLinks,connections,exploration,ending} from './world-controls.js'
import {summary} from './summary.js'
import {otherSolution} from './solutions.js'
import {session,data,lessons,sources} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {boardBounds} from '../board/layout.js'
import {proofWorld} from '../board/world.js'
import {portalAt} from '../board/world-trails.js'
import {worldPainter} from '../board/world-paint.js'
import {bindMapGestures} from '../board/world-gestures.js'
import {focusTarget,mapScales,mapView,panExit,pauseGate,workFrame,zoomExit,zoomIntent} from '../board/world-camera.js'

export function mountWorld(enter){
  const panel=$('atlas'),canvas=$('proof-map'),hint=$('world-hint')
  const paint=worldPainter(canvas)
  const reduced=matchMedia('(prefers-reduced-motion: reduce)')
  let map,current,selected,limits,view,trace,targets,choices,discoveries
  let arrival,back,wave,follow,lastTap,tapDelay
  let fit=1,frame,animation,exit,preview,wheel
  const browsing=()=>!panel.hidden
  const blocked=()=>topDialog()||document.hidden||session.busy||workspace.gesture||workspace.port||workspace.moveTarget
  const gate=pauseGate(265,waiting=>panel.classList.toggle('waiting',waiting))
  function cancel(){
    gate.cancel()
    clearTimeout(follow)
    clearTimeout(tapDelay)
    cancelAnimationFrame(animation)
    wave=null
    exit=wheel=null
    hint.hidden=true
  }
  function build(){
    map=proofWorld(lessons,sources,data,workspace.phone)
    current=map.byLevel[session.at][session.taskIndex]
  }
  function select(tile){
    selected=tile
    panel.classList.toggle('centered',!!tile)
    if(tile)map.diagram(tile)
    choices=mapTarget(map,tile,current,arrival,back)
  }
  function snapshot(){
    if(!map||current.index!==session.at||current.step!==session.taskIndex)build()
    return {first:current.status!=='done',known:new Set(map.tiles.filter(t=>t.status!=='locked').map(t=>t.key))}
  }
  // Visible circuits take priority. Collect reverse links in small batches
  // during the camera move so a complete journal doesn't block input.
  function discover(){
    cancelAnimationFrame(preview)
    if(map.discover(2.5)){
      mapLinks(selected)
      invalidate()
    }else preview=requestAnimationFrame(discover)
  }
  function boardFrame(){
    return workFrame(boardBounds(),workspace.size,workspace.camera,fit)
  }
  function draw(){
    frame=null
    if(!session.lesson||!boardBounds()||$('screen-notice').open)return
    if(map&&map.phone!==workspace.phone){
      const target=selected
      build()
      if(browsing()){
        selected=target&&map.byLevel[target.index][target.step]
        if(arrival)arrival.unveiled=arrival.unveiled.map(t=>map.byLevel[t.index][t.step])
        back=null
        mapBar(workspace.phone)
        resize(true)
        discover()
      }
    }
    if(browsing()){
      const tile=map.at(view.x,view.y)
      if(tile!==selected)select(tile)
      if(wave){
        wave.progress=Math.min(1,(performance.now()-wave.start)/970)
        if(wave.progress<1)invalidate()
        else wave=null
      }
      paint(map,view,null,tile,trace,wave)
    }else{
      if(!map||current.index!==session.at||current.step!==session.taskIndex)build()
      const f=boardFrame()
      const z=Math.max(f.w/current.w,f.h/current.h)
      const x=current.x+(workspace.size.w/2-f.x)/z
      const y=current.y+(workspace.size.h/2-f.y)/z
      paint(map,{x,y,z},current)
    }
  }
  function invalidate(){
    frame??=requestAnimationFrame(draw)
  }
  function focus(t,z){
    return {x:t.x,y:t.y,z}
  }
  function resize(force=false){
    if(!browsing()||!panel.clientWidth||!panel.clientHeight)return
    const before=limits
    limits=mapScales(map,panel.clientWidth,panel.clientHeight)
    if(!force&&before.full===limits.full&&before.focus===limits.focus&&before.near===limits.near)return invalidate()
    resetPointers()
    const z=view.z<=before.full+.001?limits.full:Math.abs(view.z-before.near)<.001?limits.near:
      view.z*limits.focus/before.focus
    view=z===limits.full?full():mapView(map,limits,selected?focus(selected,z):view,z)
    trace=null
    selected=null
    lastTap=null
    invalidate()
  }
  function full(){return focus(map.root,limits.full)}
  function travel(to,after){
    cancel()
    const from=view,start=performance.now()
    function tick(now){
      const t=reduced.matches?1:Math.min(1,Math.max(0,(now-start)/165))
      const progress=1-(1-t)**3
      view={...to}
      for(const k of ['x','y','z'])view[k]=from[k]+(to[k]-from[k])*progress
      invalidate()
      if(t<1)animation=requestAnimationFrame(tick)
      else after?.()
    }
    animation=requestAnimationFrame(tick)
  }
  function open(direction,{before,explore=false}={}){
    if(browsing()||blocked())return
    cancel()
    build()
    panel.hidden=false
    $('game').inert=true
    panel.prepend(canvas)
    mapBar(workspace.phone)
    limits=mapScales(map,panel.clientWidth,panel.clientHeight)
    view=focus(current,limits.focus)
    arrival=before&&{unveiled:map.tiles.filter(t=>t.status==='ready'&&!before.known.has(t.key))}
    select(current)
    discover()
    panel.focus({preventScroll:true})
    if(explore){
      view=focus(current,limits.near)
      invalidate()
      action('explore')
      return
    }
    const neighbor=direction?.x!=null&&map.neighbor(current,direction.x,direction.y)
    const destination=neighbor||current
    travel(focus(destination,neighbor?limits.focus*.7:limits.near),neighbor?settle:null)
    if(arrival){
      const {unveiled}=arrival
      if(!reduced.matches)wave={from:current,targets:new Set(unveiled),start:performance.now()}
      const next=unveiled.find(t=>t.index===current.index)
      if(next&&!reduced.matches)follow=setTimeout(()=>{
        if(!browsing()||blocked()||selected!==current)return
        approach(next)
      },1050)
      if(current.root&&before.first)ending()
    }
    invalidate()
  }
  function hide(){
    resetPointers()
    cancelAnimationFrame(preview)
    // A profile switch can reopen the same task with different fog and drafts.
    map=null
    if(!browsing())return
    panel.hidden=true
    $('game').inert=false
    $('board').prepend(canvas)
    trace=targets=selected=back=choices=discoveries=arrival=lastTap=null
    invalidate()
  }
  function play(tile){
    if(!browsing()||blocked()||tile.status==='locked')return
    hide()
    enter(tile.index,tile.step)
  }
  function settle(){
    const target=focusTarget(map,limits,view)
    if(!target)return
    gate.wait(()=>{
      if(blocked()||!browsing()||focusTarget(map,limits,view)!==target)return
      travel(focus(target,limits.focus),()=>play(target))
    })
  }
  function approach(tile){
    travel(focus(tile,limits.focus*.7),settle)
  }
  function tunnel(edge,from){
    trace=edge
    back=from
    const to=edge.from===from?edge.to:edge.from
    travel(focus(to,limits.near))
  }
  function tap(x,y){
    const u=view.x+x/view.z,v=view.y+y/view.z
    const tile=map.at(u,v)
    if(!tile)return
    const portal=portalAt(tile,map.diagram(tile),u,v,view.z)
    const prior=lastTap
    lastTap=null
    trace=null
    if(portal){
      const now=performance.now()
      if(prior?.card===portal.card&&now-prior.time<350){
        const links=portal.inputs.concat(portal.uses)
        if(links.length===1)tunnel(links[0],tile)
        else targets=connections(portal)
      }else{
        lastTap={card:portal.card,time:now}
        tapDelay=setTimeout(()=>approach(tile),350)
      }
      return
    }
    const near=view.z>=limits.near*.7&&tile.status!=='locked'
    if(near)approach(tile)
    else travel(focus(tile,limits.near))
  }
  function change(base,factor,dx=0,dy=0,sx=dx,sy=dy){
    trace=lastTap=null
    view=mapView(map,limits,base,base.z*factor,dx,dy,sx,sy)
    invalidate()
  }
  const resetPointers=bindMapGestures(canvas,{
    get browsing(){return browsing()},
    start(){cancel();return view},change,cancel,tap,settle
  })
  function action(key){
    if(!browsing())return
    cancel()
    trace=lastTap=null
    if(topDialog())close()
    switch(key){
      case 'return':play(current);break
      case 'enter':if(selected)play(selected);break
      case 'current':travel(focus(current,limits.near));break
      case 'full':travel(full());break
      case 'plus':change(view,1.5);settle();break
      case 'minus':change(view,1/1.5);break
      case 'prerequisite':travel(focus(map.prerequisite(selected),limits.near));break
      case 'directory':showDirectory();break
      case 'links':targets=connections(selected);break
      case 'recap':summary();break
      case 'other':
        if(selected!==current)play(selected)
        otherSolution()
        break
      case 'explore':
        discoveries=exploration(map,selected,choices,current)
        break
      default:{
        if(key.startsWith('go')){
          const {other,kind}=choices[Number(key.slice(2))]
          if(kind==='back')back=null
          if(kind==='origin'||kind==='fork')back=selected
          if(kind==='other'){play(other);otherSolution()}
          else if(other.status==='ready'&&kind!=='back')approach(other)
          else travel(focus(other,limits.near))
        }else if(key.startsWith('found')){
          travel(focus(discoveries[Number(key.slice(5))],limits.near))
        }else if(key.startsWith('link')){
          const {edge,other}=targets[Number(key.slice(4))]
          tunnel(edge,edge.from===other?edge.to:edge.from)
        }
      }
    }
  }
  function keyboard(e){
    if(topDialog()||e.ctrlKey||e.metaKey||e.altKey)return
    const delta={ArrowUp:[0,-1],ArrowDown:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
    const key={Escape:'return',Home:'current','+':'plus','=':'plus','-':'minus',End:'full'}[e.key]
    if(delta){
      const tile=selected||view
      const [dx,dy]=delta
      const next=selected?map.neighbor(tile,dx,dy):map.at(view.x+dx*map.w,view.y+dy*map.h)
      if(next)travel(focus(next,Math.max(limits.near,view.z)),settle)
    }else if(key)action(key)
    else if(e.key==='Enter'&&!e.target.closest('button')&&selected)
      action(selected.status==='locked'?'prerequisite':'enter')
    else return
    e.preventDefault()
  }
  function request(direction){
    exit=direction
    hint.hidden=!direction
  }
  function release(){
    const direction=exit
    if(!direction||blocked())return cancel()
    hint.textContent='正在打开地图…'
    gate.wait(()=>{cancel();open(direction)})
  }
  function zoom(base,factor){
    if(browsing()||workspace.port||workspace.moveTarget||session.busy)return
    const intent=zoomIntent(base,factor,workspace.gesture?null:wheel)
    cancel()
    if(!intent)return
    if(!workspace.gesture)wheel=intent
    if(!zoomExit(intent.z,fit))return
    hint.textContent='松开浏览地图'
    request(true)
    if(!workspace.gesture)release()
  }
  function pan(dx,dy,overscroll){
    if(workspace.port||workspace.moveTarget||session.busy)return
    hint.textContent='松开浏览地图'
    request(panExit(workspace.phone,boardFrame(),workspace.size,dx,dy,overscroll))
  }
  new ResizeObserver(()=>resize()).observe(panel)
  window.addEventListener('blur',resetPointers)
  document.addEventListener('visibilitychange',resetPointers)
  document.addEventListener('pointerdown',cancel,true)
  return {get browsing(){return browsing()},open,hide,invalidate,cancel,action,keyboard,zoom,pan,release,snapshot,
    fitted(z){fit=z}}
}
