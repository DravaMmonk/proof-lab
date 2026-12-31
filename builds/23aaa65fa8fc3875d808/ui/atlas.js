import {$} from './dom.js'
import {close,topDialog} from './dialogs.js'
import {mapBar} from './world-controls.js'
import {summary} from './summary.js'
import {bindMapGestures} from '../board/world-gestures.js'
import {mapBlend} from '../board/world-transition.js'
import {taskAtPoint,directTap,focusTarget,nearestReady,mapScales,localScales,localNeighbor,
  mapView,travelView,pauseGate,zoomExit} from '../board/world-camera.js'

const centered=(t,z)=>({x:t.x,y:t.y,z})
export function mountAtlas({animate,interrupt,paint,prepare,refresh,lockTravel,editorView,redraw,introduce}){
  const panel=$('atlas'),canvas=$('proof-map'),light=$('proof-light')
  const hint=$('atlas-hint')
  const browsing=()=>!panel.hidden
  const gate=pauseGate(265,pending=>panel.classList.toggle('waiting',pending))
  let world,local,map,current,middle,limits,view,selected,accent,keyTarget,finishTrip

  function message(text){
    hint.textContent=text
    hint.hidden=!text
  }
  function focus(part){
    if(!middle||middle.focus===part)return
    middle.focus=part
    canvas.classList.toggle('pointing',!!part&&part.status!=='locked')
    refresh()
  }
  function cancel(){
    gate.cancel()
    keyTarget=null
    message('')
    focus(null)
    interrupt()
    // Escape finishes a committed level change but suppresses its preface.
    finishTrip?.(true)
  }
  function full(){return middle?limits.home:centered(world.root,limits.full)}
  function bounds(){
    const width=panel.clientWidth,height=panel.clientHeight
    const bar=$('atlas-tools'),bottom=bar.offsetTop+bar.offsetHeight
    if(!middle)return mapScales(world,width,height,bottom+10)
    Object.assign(middle,{width,height})
    return localScales(local,width,height,bottom+16)
  }
  function project(scene){
    map=scene
    middle=map===local?{html:$('pieces').innerHTML}:null
    mapBar(world.phone,!!middle)
    limits=bounds()
    selected=null
    accent=[]
    canvas.classList.remove('pointing')
  }
  function draw(){
    if(!middle){
      const part=view.z>=limits.near*.74?taskAtPoint(map,view.x,view.y):null
      if(part!==selected){
        selected=part
        accent=part?[...part.entries,...part.exits]:[]
      }
    }
    const grid=23*view.z*2**Math.max(0,Math.ceil(Math.log2(.62/view.z)))
    panel.style.backgroundSize=grid+'px '+grid+'px'
    panel.style.backgroundPosition=(limits.width/2-view.x*view.z)+'px '+(limits.height/2-view.y*view.z)+'px'
    paint(map,view,accent,middle,current)
  }

  // One clock controls the zoom, the projection blend and the unlock signal.
  // In-map pans can be interrupted. A change of level or scale finishes once.
  function travel(to,{trip,blend,wires,after}={}){
    const from=view
    const zoom=Math.abs(Math.log2(to.z/from.z))
    const distance=Math.hypot(to.x-from.x,to.y-from.y)*Math.min(from.z,to.z)
    const pulse=wires?.length>0
    const duration=pulse?1120:Math.min(740,Math.max(trip?480:270,240+zoom*83+distance*.25))
    if(trip){
      lockTravel(true)
      finishTrip=finish
    }
    if(blend){
      view=to
      draw()
    }
    function frame(p){
      if(blend)return blend.frame(travelView(from,to,p),p,to)
      view=travelView(from,to,pulse?Math.min(1,p/.68):p)
      if(pulse)middle.pulse=p<1?{wires,progress:p}:null
      if(trip==='open')panel.style.opacity=Math.min(1,p*5)
      if(trip==='enter')panel.style.opacity=Math.min(1,(1-p)*5)
      draw()
    }
    function finish(skipped=false){
      finishTrip=null
      if(skipped)frame(1)
      blend?.dispose()
      panel.style.opacity=''
      if(trip)lockTravel(false)
      after?.(skipped)
    }
    frame(0)
    animate(duration,frame,finish)
  }

  function setWorld(atlas,scene){
    world=atlas
    local=scene
    current=local.center.source
  }
  function open(atlas,scene,wires){
    setWorld(atlas,scene)
    panel.hidden=false
    panel.prepend(canvas,light)
    project(local)
    view=editorView(local.center)
    travel(full(),{trip:'open',wires,after(skipped){
      if(!wires||skipped)return
      const next=wires.map(w=>w.to.number)
      if(next.length>3)message('新开放 '+next.length+' 个任务')
      else if(next.length)message('新开放 · '+next.join('、'))
      else{
        const ready=nearestReady(world,current)
        message(ready?'可继续探索 · '+ready.number:'全部任务已完成')
      }
    }})
  }
  function changeScale(inward){
    if(inward===!!middle)return
    message('')
    if(!inward)world.repack()
    // Both coordinate systems refer to the same top-left board origin.
    const dx=current.x-current.u+local.center.u,dy=current.y-current.v+local.center.v
    view={x:view.x+(inward?-dx:dx),y:view.y+(inward?-dy:dy),z:view.z}
    const blend=mapBlend(panel,view,inward)
    project(inward?local:world)
    travel(full(),{trip:'map',blend})
  }
  function hide(){
    if(!browsing())return
    panel.hidden=true
    reset()
    $('game').inert=false
    $('board').prepend(canvas,light)
    middle=world=map=local=selected=current=accent=null
    refresh()
  }
  // A change of layout can replace every task's screen coordinates.
  // Keep the chosen map and use task addresses across the two placements.
  function reframe(atlas,scene){
    const part=taskAtPoint(map,view.x,view.y)
    const overview=view.z<=(middle?limits.near:limits.full)+.001
    const scale=view.z/limits.near
    reset()
    setWorld(atlas,scene)
    if(!middle)world.repack()
    project(middle?local:world)
    const target=part&&(middle?local.tiles.find(t=>t.sections[0].key===part.key):world.tiles[part.index].sections[part.step])
    view=overview||!target?full():centered(target,Math.min(limits.max,limits.near*scale))
  }
  function resize(){
    if(!browsing()||!panel.clientWidth||!panel.clientHeight)return
    if(limits.width===panel.clientWidth&&limits.height===panel.clientHeight)return
    const old=limits
    limits=bounds()
    if(!panel.inert){
      reset()
      view=view.z<=(middle?old.near:old.full)+.001?full():mapView(map,limits,view,view.z*limits.near/old.near)
    }
    refresh()
  }
  function enter(part){
    if(part.status==='locked')return message(part.number+' 尚未解锁')
    const target=part.source??part
    const changed=target!==current
    if(changed)prepare(target)
    travel(editorView(part),{trip:'enter',after(skipped){
      hide()
      redraw()
      if(changed&&!skipped){
        lockTravel(true)
        introduce()
      }
    }})
  }

  function settle(shrinking){
    if(shrinking){
      if(middle&&zoomExit(view.z,limits.near)){
        message('正在打开大地图…')
        gate.wait(()=>changeScale(false))
      }
      return
    }
    const part=focusTarget(map,limits,view)
    if(part)gate.wait(()=>{
      if(browsing()&&!topDialog()&&part===focusTarget(map,limits,view)){
        if(!middle&&part===current)changeScale(true)
        else enter(part)
      }
    })
  }
  function tap(x,y){
    const u=view.x+x/view.z,v=view.y+y/view.z
    const part=taskAtPoint(map,u,v)
    if(!part)return
    if(middle||directTap(part,limits,view.z,u,v))enter(part)
    else travel(centered(part,limits.near))
  }
  const reset=bindMapGestures(canvas,{
    get browsing(){return browsing()&&!panel.inert},
    start(){cancel();return view},
    change(base,factor,dx,dy,sx,sy){
      view=mapView(map,limits,base,base.z*factor,dx,dy,sx,sy)
      refresh()
    },tap,settle,cancel
  })
  canvas.addEventListener('pointermove',e=>{
    if(!middle||panel.inert||e.pointerType==='touch'||e.buttons)return
    focus(taskAtPoint(local,view.x+(e.clientX-limits.width/2)/view.z,view.y+(e.clientY-limits.height/2)/view.z))
  })
  canvas.addEventListener('pointerleave',()=>focus(null))

  function action(key){
    if(key==='recap'){close();summary();return}
    if(!browsing()||panel.inert)return
    cancel()
    switch(key){
      case 'return':
        if(topDialog())close()
        if(middle)enter(local.center)
        else changeScale(true)
        break
      case 'current':travel(middle?full():centered(current,limits.near));break
      case 'full':if(middle)changeScale(false);else travel(full());break
      case 'minus':
        if(middle&&view.z<=limits.near*1.1)changeScale(false)
        else travel(mapView(map,limits,view,Math.max(middle?limits.near:limits.full,view.z/1.55)))
        break
      case 'plus':travel(mapView(map,limits,view,view.z*1.55),{after:()=>settle(false)});break
    }
  }
  function keyboard(e){
    if(topDialog()||e.ctrlKey||e.metaKey||e.altKey)return
    const delta={ArrowUp:[0,-1],ArrowDown:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
    const key={Escape:'return',Home:'current','+':'plus','=':'plus','-':'minus',End:'full'}[e.key]
    const part=keyTarget??taskAtPoint(map,view.x,view.y)
    if(delta){
      panel.focus({preventScroll:true})
      const [dx,dy]=delta
      const sibling=dy&&part?.tile.sections[part.step+dy]
      const next=middle?localNeighbor(local,part??local.center,dx,dy):
        sibling||(part?map.neighbor(part.tile,dx,dy):map.at(view.x+dx*map.w,view.y+dy*map.h))?.active
      if(next){
        cancel()
        keyTarget=next
        focus(next)
        travel(centered(next,Math.max(limits.near,view.z)),{after:()=>{
          keyTarget=null
          if(!middle)settle(false)
        }})
      }
    }else if(key){if(!e.repeat)action(key)}
    else if(e.key==='Enter'&&!e.repeat&&!e.target.closest('button')&&part){cancel();enter(part)}
    else return
    e.preventDefault()
  }
  new ResizeObserver(resize).observe(panel)
  const leave=()=>{if(browsing()&&!panel.inert)reset()}
  window.addEventListener('blur',leave)
  document.addEventListener('visibilitychange',leave)
  return {browsing,open,draw,hide,cancel,action,keyboard,reframe}
}
