import {$} from './dom.js'
import {topDialog,closeAll} from './dialogs.js'
import {preface} from './mission.js'
import {summary} from './summary.js'
import {ending} from './world-controls.js'
import {mountAtlas} from './atlas.js'
import {session,data,lessons,sources} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {proofWorld} from '../board/world.js'
import {sameGeometry} from '../board/world-layout.js'
import {neighborhood} from '../board/neighborhood.js'
import {connection,followCards} from '../board/world-wires.js'
import {destinations} from '../board/world-pulse.js'
import {worldPainter} from '../board/world-paint.js'
import {sizeOpenings} from '../board/world-preview.js'
import {workbenchPan} from '../board/world-pan.js'
import {handoff} from '../board/world-transition.js'
import {pauseGate,zoomExit,zoomIntent} from '../board/world-camera.js'
import {focusCard} from '../board/layout.js'

export function mountWorld(enter,resizeBoard){
  const canvas=$('proof-map'),hint=$('world-hint')
  const render=worldPainter(canvas,$('proof-light'))
  const reduced=matchMedia('(prefers-reduced-motion: reduce)')
  const gate=pauseGate(265,waiting=>hint.hidden=!waiting)
  let samples,sampleSize,map,current,local,viewport,home
  let tick,animation,transfer,pending,wheel,exit,fit=1
  let layer,pulse,lightTimer,introTimer,knownBeforeWin,traveling=false
  let reveal=0,fadeTime
  const atlas=mountAtlas({animate,interrupt,paint,prepare,refresh,signal,lockTravel,editorView,redraw,introduce})
  const pan=workbenchPan({scene,animate,switchTo,refresh,hint})
  // A repeated tap on Continue must not act on the newly uncovered editor.
  function lockTravel(active){
    traveling=active
    $('game').inert=active||atlas.browsing()
    $('atlas').inert=active
    if(!active)resizeBoard()
    if(!active&&atlas.browsing())$('atlas').focus({preventScroll:true})
  }
  function stopMotion(){
    clearTimeout(introTimer)
    pending=null
    cancelAnimationFrame(animation)
    animation=null
  }
  function interrupt(){
    stopMotion()
    dispose()
    if(traveling)lockTravel(false)
    if(pulse){pulse=null;illuminate()}
  }
  function dispose(){
    transfer?.dispose()
    transfer=null
  }
  const unavailable=()=>document.hidden||$('screen-notice').open
  function whenVisible(next){
    if(unavailable())pending=next
    else next?.()
  }
  function animate(duration,update,after){
    stopMotion()
    if(reduced.matches){update(1);after?.();return}
    let previous,elapsed=0
    function finish(){
      animation=null
      whenVisible(after)
    }
    function frame(now){
      if(unavailable()){
        previous=undefined
        pending=()=>{animation=requestAnimationFrame(frame)}
        return
      }
      // Do not jump across an entire leg when the tab resumes.
      elapsed+=Math.min(64,Math.max(0,now-(previous??now)))
      previous=now
      const progress=Math.min(1,elapsed/duration)
      update(progress)
      if(progress<1)animation=requestAnimationFrame(frame)
      else animation=requestAnimationFrame(finish)
    }
    animation=requestAnimationFrame(frame)
  }
  function illuminate(){
    clearTimeout(lightTimer)
    if(!layer||unavailable())return
    const now=performance.now(),target=Number(layer.exploring)
    const step=reduced.matches?1:(now-(fadeTime??now))/240
    reveal=target?Math.min(1,reveal+step):Math.max(0,reveal-step)
    fadeTime=reveal===target?null:now
    const breathe=layer.breathing&&!reduced.matches
    layer.glow(breathe?.5-.5*Math.cos(now*.0031):.72,pulse,reveal*reveal*(3-2*reveal))
    if(fadeTime!=null)lightTimer=setTimeout(illuminate,16)
    else if(breathe&&!pulse)lightTimer=setTimeout(illuminate,42)
  }
  function signal(wires,stage,duration,after){
    if(reduced.matches){after?.();return}
    animate(duration,progress=>{
      pulse={wires,stage,progress}
      illuminate()
    },()=>{
      pulse=null
      if(stage!=='cross')illuminate()
      after?.()
    })
  }
  function paint(...args){
    layer=render(...args)
    illuminate()
  }
  function sizeKey(){return [document.body.clientWidth,workspace.phone,document.body.clientHeight<610].join('/')}
  function checkSize(){
    if(sampleSize===sizeKey())return
    sampleSize=sizeKey()
    samples=new WeakMap()
  }
  function sampleFor(board){
    checkSize()
    return samples.get(board)
  }
  function activeSample(){
    const sample=sampleFor(session.board)
    if(sample&&!sample.frame)sample.frame=pan.windowAt(home??workspace.camera)
    return sample
  }
  function build(){
    activeSample()
    viewport=sampleSize
    map=proofWorld(lessons,sources,data,workspace.phone,{width:document.body.clientWidth,height:document.body.clientHeight,samples})
    local=null
  }
  function scene(){
    if(!map)build()
    current=map.tiles[session.at].sections[session.taskIndex]
    if(current.sample!==activeSample()||current.board!==session.board){
      map.update(current,session.board)
      local=null
    }
    if(local?.center.source!==current){
      const frame=pan.windowAt(home??workspace.camera)
      local=neighborhood(map,current,frame)
      if(map.phone&&sizeOpenings(map,local))local=neighborhood(map,current,frame)
    }
    return local
  }
  function preview(cards){
    if(local&&followCards(local,cards))illuminate()
  }
  function record(board,sample){
    const previous=sampleFor(board)
    if(!sameGeometry(previous,sample))samples.set(board,sample)
    else previous.html=sample.html
    local=null
    refresh()
  }
  function refresh(){tick??=requestAnimationFrame(draw)}
  function panelsChanged(){
    if(!local||atlas.browsing())return
    local.frame=pan.windowAt(home??workspace.camera)
    refresh()
  }
  function redraw(){
    cancelAnimationFrame(tick)
    draw()
  }
  function draw(){
    tick=null
    if(!session.lesson||!workspace.size||unavailable())return
    // Keep the atlas under the same focus while the player resizes it.
    if(atlas.browsing())return atlas.draw()
    // A resize can precede the rotation notice by a frame. Keep the same
    // task objects and measured samples until the editor can resize too.
    if(viewport&&viewport!==sizeKey()){
      if(traveling||workspace.gesture)return
      build()
    }
    const s=scene()
    paint(s,pan.camera(s.center))
  }
  function snapshot(){
    scene()
    return {first:current.status!=='done',known:new Set(map.tasks.filter(t=>t.status!=='locked').map(t=>t.key))}
  }

  function introduce(){
    if(current.status!=='ready')return lockTravel(false)
    const show=()=>{
      lockTravel(false)
      if(!atlas.browsing()&&!blocked())preface()
    }
    clearTimeout(introTimer)
    if(reduced.matches)whenVisible(show)
    else introTimer=setTimeout(()=>whenVisible(show),120)
  }
  function prepare(part){
    knownBeforeWin=null
    enter(part.index,part.step,part.index===session.at?'task':'world')
    // The opaque atlas still owns the screen. Measure the real editor
    // before choosing the final zoom, including its panels and safe area.
    scene()
    map.repack()
  }
  function switchTo(target,mode,done){
    knownBeforeWin=null
    scene()
    const from=current
    interrupt()
    lockTravel(true)
    const same=from.index===target.index
    const n=local.tiles.find(t=>t.sections[0].source===target)
    const view=pan.camera(local.center)
    const dragging=mode==='drag'
    const step=Math.sign(target.step-from.step)
    const {w,h}=workspace.size
    const x=n?(n.x-view.x)*view.z:map.phone?0:step*w
    const y=n?(n.y-view.y)*view.z:map.phone?step*h:0
    // Bound travel across a long proof to a single screen.
    const distance=Math.max(1,Math.abs(x)/w,Math.abs(y)/h)
    paint(local,view)
    const finish=()=>{
      dispose()
      if(done)done()
      else introduce()
    }
    transfer=handoff({from,to:target,dx:x/distance,dy:y/distance,mode,redraw,reduced:reduced.matches,
      change(){
        if(dragging)pan.cancel()
        enter(target.index,target.step,same?'task':'world')
      }})
    if(transfer)animate(transfer.duration,transfer.frame,finish)
    else finish()
  }
  function task(step){
    if(atlas.browsing())atlas.hide()
    closeAll()
    scene()
    const to=current.tile.sections[step]
    if(to&&to!==current&&to.status!=='locked')switchTo(to,'task')
  }
  function editorView(){
    const {size,camera:{x,y,z}}=workspace,r=$('board').getBoundingClientRect()
    return {x:current.x-current.u+(document.body.clientWidth/2-r.left-size.cx-x)/z,
      y:current.y-current.v+(document.body.clientHeight/2-r.top-size.cy-y)/z,z}
  }
  function open(paths){
    if(atlas.browsing()||blocked())return
    scene()
    map.repack()
    local=null
    atlas.open(map,current,paths)
  }
  function hide(){
    cancel()
    atlas.hide()
    map=current=local=knownBeforeWin=null
  }

  // Retain the unlock boundary while the player reads or reopens the
  // conclusion. Resolve fresh geometry only when they choose to leave.
  function win(before){
    build()
    scene()
    knownBeforeWin=before.first?before.known:null
    if(before.first&&current===map.root.sections.at(-1))ending()
    else summary()
  }
  function proceed(){
    if(traveling||!knownBeforeWin||!topDialog())return
    closeAll()
    lockTravel(true)
    const s=scene(),from=current
    const {target,paths}=destinations(from,knownBeforeWin)
    if(!paths.length){
      knownBeforeWin=null
      return open(paths)
    }
    const outgoing=paths.map(p=>connection(s.center,p.to,p.edges,map.phone))
    const first=outgoing[0].start.arms[0]
    if(first)focusCard($('node-'+first.card.id),false)
    refresh()
    signal(outgoing,'depart',580,()=>{
      knownBeforeWin=null
      if(target){
        const edges=target.inputs.filter(e=>e.from===from)
        switchTo(target,'win',()=>{
          signal([connection(from,local.center,edges,map.phone)],'arrive',440,introduce)
        })
      }else if(paths.length>1)open(paths)
    })
  }

  function blocked(){
    return topDialog()||document.hidden||session.busy||workspace.gesture||workspace.port||workspace.moveTarget
  }
  function cancel(){
    gate.cancel()
    atlas.cancel()
    pan.cancel()
    exit=wheel=null
    hint.hidden=true
  }
  function release(){
    if(pan.active())return pan.release()
    if(!exit||blocked())return
    hint.textContent='正在打开地图…'
    gate.wait(()=>{
      exit=wheel=null
      if(!blocked())open()
    })
  }
  function zoom(base,factor){
    if(atlas.browsing()||workspace.port||workspace.moveTarget||session.busy)return
    const intent=zoomIntent(base,factor,workspace.gesture?null:wheel)
    gate.cancel()
    hint.hidden=true
    exit=null
    wheel=workspace.gesture?null:intent
    if(!intent||!zoomExit(intent.z,fit))return
    hint.textContent='松开浏览地图'
    hint.hidden=false
    exit=true
    if(!workspace.gesture)release()
  }
  function leave(){if(!traveling)cancel()}
  function visibility(){
    // Preserve a confirmed trip through rotation and backgrounding.
    // An unfinished gesture still cancels when the screen goes away.
    if(unavailable())return leave()
    refresh()
    const next=pending
    pending=null
    next?.()
  }
  window.addEventListener('blur',leave)
  document.addEventListener('visibilitychange',visibility)
  document.addEventListener('pointerdown',()=>{if(!workspace.gesture)leave()},true)
  return {get browsing(){return atlas.browsing()},action:atlas.action,keyboard:atlas.keyboard,
    get traveling(){return traveling},
    get canContinue(){return !!knownBeforeWin},proceed,
    open,hide,record,sampleFor,preview,invalidate:refresh,panelsChanged,cancel,visibility,pan:pan.move,release,zoom,snapshot,win,task,
    fitted(z){fit=z;home={...workspace.camera};local=null}}
}
