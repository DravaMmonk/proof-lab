import {$} from './dom.js'
import {close,topDialog} from './dialogs.js'
import {mapBar} from './world-controls.js'
import {summary} from './summary.js'
import {bindMapGestures} from '../board/world-gestures.js'
import {attract,focusTarget,nearestReady,mapScales,forkScale,nextLevel,
  mapView,travelView,pauseGate,zoomExit} from '../board/world-camera.js'

const centered=(t,z)=>({x:t.x,y:t.y,z})
export function mountAtlas({animate,interrupt,paint,prepare,refresh,lockTravel,editorView,redraw,introduce}){
  const panel=$('atlas'),canvas=$('proof-map'),light=$('proof-light')
  const hint=$('atlas-hint'),art=$('atlas-art')
  const browsing=()=>!panel.hidden
  const gate=pauseGate(265,pending=>{
    canvas.style.cursor=pending?(middle&&zoomExit(view.z,limits.near)?'zoom-out':'zoom-in'):''
  })
  let map,current,edited,middle,limits,view,hovered,keyTarget,finishTrip,bookmark,blend
  const center=()=>map.at(view.x,view.y)

  function message(text){
    if(!text&&hint.hidden)return
    hint.textContent=text
    hint.hidden=!text
    if(!middle)return
    middle.hint=hint.hidden?null:hint.getBoundingClientRect()
    refresh()
  }
  function hover(tile){
    if(hovered===tile)return
    hovered=tile
    if(middle)middle.hover=tile
    canvas.classList.toggle('pointing',!!tile&&(!middle||tile.status!=='locked'))
    refresh()
  }
  function cancel(){
    gate.cancel()
    keyTarget=null
    message('')
    hover(null)
    interrupt()
    // Escape finishes a committed level change but suppresses its preface.
    finishTrip?.(true)
  }
  function overview(){return centered(map.root,limits.full)}
  function bounds(){
    const width=panel.clientWidth,height=panel.clientHeight
    const bar=$('atlas-tools'),bottom=bar.offsetTop+bar.offsetHeight
    if(middle)Object.assign(middle,{width,height,tools:bar.getBoundingClientRect()})
    const scales=mapScales(map,width,height,bottom+10)
    if(middle)scales.near=forkScale(current,scales,bottom+10)
    return scales
  }
  function project(detail){
    middle=detail?{html:$('pieces').innerHTML,current:edited}:null
    mapBar(map.phone,detail)
    limits=bounds()
    hovered=null
    canvas.classList.remove('pointing')
    delete panel.dataset.focusLevel
  }
  function draw(){
    if(middle&&!blend){
      const tile=keyTarget??center()??current
      if(tile!==middle.focus||!panel.dataset.focusLevel){
        middle.focus=tile
        panel.dataset.focusLevel=tile.number
        panel.setAttribute('aria-label',tile.number+' '+(tile.status==='locked'?'尚未解锁':tile.title))
      }
    }
    const grid=23*view.z*2**Math.max(0,Math.ceil(Math.log2(.62/view.z)))
    panel.style.backgroundSize=grid+'px '+grid+'px'
    panel.style.backgroundPosition=(limits.width/2-view.x*view.z)+'px '+(limits.height/2-view.y*view.z)+'px'
    if(blend){
      // Do not mount hundreds of faces near full extent. Only crossfade
      // the two inks once the camera is close enough to read the boards.
      const t=Math.min(1,Math.max(0,(view.z/blend.zoom-.78)/.2),blend.progress*4)
      const k=t*t*(3-2*t)
      canvas.style.opacity=k===1?'':1-k
      light.style.opacity=art.style.opacity=k===0?'':k
      paint(map,view,null,k?blend.detail:null,current,k)
    }else{
      const selected=middle?null:hovered??(view.z>=limits.near*.55?center():null)
      paint(map,view,selected,middle,current)
    }
  }

  // One clock controls the zoom, the detail blend and the unlock signal.
  // In-map pans can be interrupted. A change of level or scale finishes once.
  function travel(to,{trip,wires,after,snap}={}){
    const from=view
    const zoom=Math.abs(Math.log2(to.z/from.z))
    const distance=Math.hypot(to.x-from.x,to.y-from.y)*Math.min(from.z,to.z)
    const pulse=wires?.length>0
    const duration=snap?Math.min(260,130+distance):pulse?1120:Math.min(740,Math.max(trip?480:270,240+zoom*83+distance*.25))
    if(trip){
      lockTravel(true)
      finishTrip=finish
    }
    function frame(p){
      if(blend)blend.progress=middle?p:1-p
      view=travelView(from,to,pulse?Math.min(1,p/.68):p)
      if(pulse)middle.pulse=p<1?{wires,progress:p}:null
      if(trip==='open')panel.style.opacity=Math.min(1,p*5)
      if(trip==='enter')panel.style.opacity=Math.min(1,(1-p)*5)
      draw()
    }
    function finish(skipped=false){
      finishTrip=null
      if(skipped)frame(1)
      if(blend){
        blend=null
        canvas.style.opacity=light.style.opacity=art.style.opacity=''
      }
      panel.style.opacity=''
      if(trip)lockTravel(false)
      after?.(skipped)
    }
    frame(0)
    animate(duration,frame,finish)
  }

  function setWorld(atlas,part){
    map=atlas
    map.repack()
    edited=part
    current=part.tile
  }
  function open(atlas,part,unlocked){
    setWorld(atlas,part)
    panel.hidden=false
    panel.prepend(canvas,light)
    project(true)
    view=editorView(edited)
    const opened=new Set(unlocked?.map(p=>p.tile))
    const wires=current.exits.filter(w=>opened.has(w.to))
    travel(centered(current,limits.near),{trip:'open',wires,after(skipped){
      if(!unlocked||skipped)return
      if(wires.length===2&&opened.size===2){
        // The two highlighted regions are the choices. Describe the
        // same bearings to players navigating the map with arrow keys.
        $('announcement').textContent='新开放，'+wires.map(({to,direction:[x,y]})=>
          (x?x<0?'向左':'向右':y<0?'向上':'向下')+(to.optional?'支线 ':'主线 ')+to.number+' '+to.title).join('，')
        return
      }
      const next=Array.from(opened,t=>t.number)
      if(next.length>3)message('新开放 '+next.length+' 个关卡')
      else if(next.length)message('新开放 · '+next.join('、'))
      else{
        const ready=nearestReady(map,current)
        message(ready?'可继续探索 · '+ready.number:'全部关卡已完成')
      }
    }})
  }
  function changeScale(inward,target=bookmark){
    if(inward===!!middle)return
    message('')
    if(middle)bookmark=center()??current
    const previous=middle
    project(inward)
    blend={detail:middle??previous,zoom:inward?limits.near:view.z}
    blend.detail.focus=inward?target:bookmark
    travel(inward?centered(target,limits.near):overview(),{trip:'map'})
  }
  function hide(){
    if(!browsing())return
    panel.hidden=true
    reset()
    $('game').inert=false
    $('board').prepend(canvas,light)
    middle=map=hovered=current=edited=bookmark=null
    delete panel.dataset.focusLevel
    refresh()
  }
  // A change of orientation replaces all positions. Keep each chosen
  // level by address, independently of the editor's current board.
  function reframe(atlas,part){
    const target=center(),full=!middle&&view.z<=limits.full+.001
    const scale=view.z/limits.near
    reset()
    setWorld(atlas,part)
    const locate=p=>map.tiles[p.index]
    if(bookmark)bookmark=locate(bookmark)
    project(!!middle)
    view=full?overview():centered(target?locate(target):current,Math.min(limits.max,limits.near*scale))
  }
  function resize(){
    if(!browsing()||!panel.clientWidth||!panel.clientHeight)return
    if(limits.width===panel.clientWidth&&limits.height===panel.clientHeight)return
    const old=limits
    limits=bounds()
    if(!panel.inert){
      reset()
      view=!middle&&view.z<=old.full+.001?overview():mapView(map,limits,view,view.z*limits.near/old.near)
    }
    refresh()
  }
  function enter(tile){
    if(!middle)return changeScale(true,tile)
    if(tile.status==='locked')return message(tile.number+' 尚未解锁')
    // A map gesture never changes tasks within the current level.
    const changed=tile!==current
    const part=changed?tile.active:edited
    if(changed)prepare(part)
    travel(editorView(part),{trip:'enter',after(skipped){
      hide()
      redraw()
      if(changed&&!skipped){
        lockTravel(true)
        introduce()
      }
    }})
  }

  function settle(shrinking,dragging){
    if(dragging){
      if(!middle)return
      const to=attract(center(),view,limits,true)
      if(to!==view)travel(to,{snap:true})
      return
    }
    if(shrinking){
      if(middle&&zoomExit(view.z,limits.near))gate.wait(()=>changeScale(false))
      return
    }
    if(!middle){
      if(view.z>=limits.near*.85)gate.wait(()=>changeScale(true,center()))
      return
    }
    const tile=focusTarget(map,limits,view)
    if(tile)gate.wait(()=>{
      if(browsing()&&!topDialog()&&tile===focusTarget(map,limits,view))enter(tile)
    })
  }
  function tap(x,y){
    const tile=map.at(view.x+x/view.z,view.y+y/view.z)
    if(tile)enter(tile)
  }
  const reset=bindMapGestures(canvas,{
    get browsing(){return browsing()&&!panel.inert},
    start(){cancel();return view},
    change(base,factor,dx,dy,sx,sy,dragging){
      const zoom=middle?Math.max(limits.near*.78,base.z*factor):Math.min(limits.near,base.z*factor)
      view=mapView(map,limits,base,zoom,dx,dy,sx,sy)
      if(middle&&dragging)view=attract(center(),view,limits)
      refresh()
    },tap,settle,cancel
  })
  canvas.addEventListener('pointermove',e=>{
    if(!browsing()||panel.inert||e.pointerType==='touch'||e.buttons)return
    hover(map.at(view.x+(e.clientX-limits.width/2)/view.z,view.y+(e.clientY-limits.height/2)/view.z))
  })
  canvas.addEventListener('pointerleave',()=>hover(null))

  function action(key){
    if(key==='recap'){close();summary();return}
    if(!browsing()||panel.inert)return
    cancel()
    switch(key){
      case 'return':
        if(topDialog())close()
        if(middle)enter(current)
        else changeScale(true)
        break
      case 'current':
        if(middle)travel(centered(current,limits.near))
        else changeScale(true,current)
        break
      case 'full':if(middle)changeScale(false);else travel(overview());break
      case 'minus':
        if(middle&&view.z<=limits.near*1.1)changeScale(false)
        else travel(mapView(map,limits,view,Math.max(middle?limits.near:limits.full,view.z/1.55)))
        break
      case 'plus':
        if(!middle)changeScale(true,view.z<=limits.full+.001?bookmark:center())
        else travel(mapView(map,limits,view,view.z*1.55),{after:()=>settle(false)})
        break
    }
  }
  function keyboard(e){
    if(topDialog()||e.ctrlKey||e.metaKey||e.altKey)return
    const delta={ArrowUp:[0,-1],ArrowDown:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
    const key={Escape:'return',Home:'current','+':'plus','=':'plus','-':'minus',End:'full'}[e.key]
    const tile=keyTarget??center()
    if(delta){
      panel.focus({preventScroll:true})
      const next=nextLevel(map,tile??current,...delta)
      if(next){
        cancel()
        if(!middle)changeScale(true,next)
        else{
          keyTarget=next
          travel(centered(next,Math.max(limits.near,view.z)),{after:()=>{keyTarget=null}})
        }
      }
    }else if(key){if(!e.repeat)action(key)}
    else if(e.key==='Enter'&&!e.repeat&&!e.target.closest('button')&&tile){cancel();enter(tile)}
    else return
    e.preventDefault()
  }
  new ResizeObserver(resize).observe(panel)
  const leave=()=>{if(browsing()&&!panel.inert)reset()}
  window.addEventListener('blur',leave)
  document.addEventListener('visibilitychange',leave)
  return {browsing,open,draw,hide,cancel,action,keyboard,reframe}
}
