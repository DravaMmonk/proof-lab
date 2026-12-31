import {icon} from '../assets/art.js'
import {soundSettings,audible,cue} from '../assets/sound.js'
import {$,all,clamp} from '../ui/dom.js'
import {session} from '../course/session.js'
import {workspace} from './workspace.js'
import {header} from '../ui/map.js'
import {positionTray,inspectPart,inspectTray} from '../ui/tray.js'
import {boundY,position,boundX,applyView,canvasArea} from './layout.js'
import {isIn,nodeOf,renderBoard,refresh,zoom} from './render.js'
import {point,draw} from './wire-layer.js'
import {beginPreview} from './drop-preview.js'
import {traySwipe,edgeSpeed} from './drag.js'
import {history,pick,add,remove,move,stopRun} from './board.js'
import {controls} from '../ui/toolbar.js'
import {submit} from './run.js'
import {topDialog} from '../ui/dialogs.js'
import {closeSlots} from '../ui/slots.js'
import {action} from '../ui/actions.js'
import {bindCases} from '../ui/case-picker.js'
import {tooltipTarget,hideTooltip,showTooltip,showCardTypes} from '../ui/tooltip.js'

bindCases(document)

const localXY=(x,y)=>{
  const r=$('board').getBoundingClientRect()
  return [(x-r.left-workspace.size.cx-workspace.camera.x)/workspace.camera.z,(y-r.top-workspace.size.cy-workspace.camera.y)/workspace.camera.z]
}
const canDrop=over=>!!over?.closest('#board')
function near(x,y,over=document.elementFromPoint(x,y)){
  if(!canDrop(over))return
  const socket=over.closest('.port')
  if(socket&&isIn(socket.dataset.port)===isIn(workspace.port))return
  const [u,v]=localXY(x,y),{z}=workspace.camera
  let best=workspace.phone?37:26,target
  for(const el of $('ports').children){
    if(isIn(el.dataset.port)===isIn(workspace.port))continue
    // An intentional drop on an incompatible socket still gives feedback.
    // A nearby incompatible socket should never pull the wire out of the air.
    if(el.classList.contains('unmatched')&&!el.contains(over))continue
    const [px,py]=point(el.dataset.port),dx=(px-u)*z,dy=(py-v)*z
    const d=Math.hypot(dx,dy)
    // A socket behind a panel must not attract a wire at its edge.
    if(d<best&&el.contains(document.elementFromPoint(x+dx,y+dy))){best=d;target=el.dataset.port}
  }
  return target
}
function previewWire(e){
  if(workspace.phone||workspace.gesture||!workspace.port)return false
  const k=e.target.closest('.port')?.dataset.port
  if(k&&isIn(k)!==isIn(workspace.port))draw(point(k),k)
  else draw(localXY(e.clientX,e.clientY))
  return true
}
$('board').addEventListener('pointermove',previewWire)
$('board').addEventListener('pointerleave',()=>{
  if(!workspace.phone&&!workspace.gesture&&workspace.port)draw()
})
const points=new Map()
function pinchState(){
  const [[x,y],[u,v]]=points.values(),r=$('board').getBoundingClientRect()
  return {distance:Math.max(1,Math.hypot(x-u,y-v)),cx:(x+u)/2-r.left-workspace.size.cx,cy:(y+v)/2-r.top-workspace.size.cy}
}
// Waiting for a hold never captures the pointer, so a normal drag or scroll can win.
let hold
function clearHold(){
  clearTimeout(hold?.timer)
  hold=null
}
const holdSelector='#pieces .node,[data-piece],[data-choice]'
const partSelector='.node,[data-piece],[data-choice],#floating,#selection .choice,.part-detail,.part-copy code,h1,h2,h3,h4,h5,h6,summary,.course-switch,.objective b,.intro-target b,.maprow,.wb-strip-head b,[role=heading]'
for(const event of ['contextmenu','selectstart','dragstart']){
  document.addEventListener(event,e=>{
    const target=e.target.nodeType===Node.TEXT_NODE?e.target.parentElement:e.target
    if(target?.closest?.(partSelector)||event==='contextmenu'&&tooltipTarget(target))e.preventDefault()
  },true)
}
function openHeld(el){
  if(el.matches('#pieces .node')){
    workspace.sel=el.dataset.id
    workspace.port=null
    action('inspect',el)
    return
  }
  const picker=el.closest('.picker')
  if(picker)inspectPart(picker,el.dataset.choice)
  else inspectTray(el.dataset.piece)
}
document.addEventListener('pointerdown',e=>{
  clearHold()
  hideTooltip()
  if(!e.target.closest('.board-corner'))closeSlots()
  if(!e.isPrimary||e.button!==0||points.size||e.target.closest('.watch-frame'))return
  const jack=e.target.closest('.port')
  const card=workspace.phone&&(e.target.closest('#pieces .node')||
    (jack?.dataset.port&&$('node-'+nodeOf(jack.dataset.port))))
  if(card&&!card.querySelector('[data-type-tip]'))return
  const tip=!card&&e.pointerType!=='mouse'&&tooltipTarget(e.target)
  const el=card||tip||(!jack&&e.target.closest(holdSelector))
  if(!el)return
  hold={pointer:e.pointerId,x:e.clientX,y:e.clientY,timer:setTimeout(()=>{
    clearHold()
    if(!el.isConnected||workspace.gesture?.moved||(topDialog()&&topDialog()!==el.closest('dialog')))return
    // A phone tooltip is passive. The same finger can still start a drag.
    if(!tip&&!card)stopDrag()
    workspace.ignoreClick=Infinity
    if(card){showCardTypes(card);return}
    if(tip){showTooltip(el);return}
    openHeld(el)
  },460)}
},true)
document.addEventListener('pointermove',e=>{
  if(hold&&hold.pointer===e.pointerId&&Math.hypot(e.clientX-hold.x,e.clientY-hold.y)>=6)clearHold()
},true)
for(const type of ['pointerup','pointercancel'])window.addEventListener(type,clearHold,true)
document.addEventListener('keydown',e=>{
  const el=e.target.closest('.port,.watch-frame')?null:e.target.closest(holdSelector)
  if(el&&!workspace.gesture&&e.shiftKey&&e.key==='Enter'){
    e.stopImmediatePropagation()
    e.preventDefault()
    if(!e.repeat)openHeld(el)
  }
})

function endGesture(g){
  if(g.scroll)cancelAnimationFrame(g.scroll.frame)
  workspace.gesture=null
  points.clear()
  $('board').classList.remove('moving-part')
  if(g.resize)queueMicrotask(g.resize)
}
function restoreView(g){
  workspace.camera=g.camera
  if(!$('screen-notice').open)applyView(g.camera.y)
}
function stopDrag(){
  const g=workspace.gesture
  clearHold()
  if(!g)return
  g.preview?.stop()
  workspace.ignoreClick=Infinity
  endGesture(g)
  $('shelf').classList.remove('drop','dragging')
  $('floating')?.remove()
  if(g.type==='tray')positionTray(g.previous)
  else if(g.moved){
    if(g.before)Object.assign(workspace,g.before)
    if(document.hidden||$('screen-notice').open||!$('board').clientWidth||!$('board').clientHeight){
      workspace.camera=g.camera
      workspace.needsRestore=true
      return
    }
    restoreView(g)
    renderBoard()
  }
}
document.addEventListener('pointerdown',e=>{
  if(points.size>=2)return
  if(!points.size)workspace.ignoreClick=0
  if(topDialog()||e.button>0||e.target.closest('.watch-frame'))return
  const t=e.target,card=t.closest('.node'),jack=t.closest('.port'),tray=t.closest('[data-piece]'),inside=t.closest('#board')
  if(workspace.gesture?.type==='tray')return
  const handle=t.closest('.tray-handle')
  // The trace can finish and replace the board while a finger is still
  // down. Give a new workbench gesture exclusive ownership before it starts.
  if(session.busy&&(inside||tray||handle)){stopRun();controls()}
  if(handle){
    if(points.size)return
    const shelf=$('shelf')
    handle.setPointerCapture(e.pointerId)
    points.set(e.pointerId,[e.clientX,e.clientY])
    workspace.gesture={type:'tray',pointer:e.pointerId,x:e.clientX,y:e.clientY,previous:workspace.trayPosition,
      left:shelf.offsetLeft,top:shelf.offsetTop,target:handle}
    return
  }
  const type=jack?'wire':tray?'add':card?'move':inside&&!t.closest('button')?'pan':null
  if(!type)return
  // A second finger must not turn a live wire or a moving part into navigation.
  if(points.size&&workspace.gesture?.moved&&['wire','move','add'].includes(workspace.gesture.type))return
  const x=e.clientX,y=e.clientY
  points.set(e.pointerId,[x,y])
  if(points.size===2){
    workspace.map.cancel()
    workspace.gesture={type:'pinch',...pinchState(),camera:{...workspace.camera},before:{port:workspace.port},moved:true}
    workspace.port=null
    renderBoard()
    return
  }
  const id=card?.dataset.id
  workspace.gesture={type,x,y,id,camera:{...workspace.camera},loc:id?[parseFloat(card.style.left),parseFloat(card.style.top)]:null,jack:jack?.dataset.port,
    kind:tray?.dataset.piece,pointer:e.pointerId,target:t.closest('button,.node')||t}
})
document.addEventListener('pointermove',e=>{
  if(!workspace.gesture||!points.has(e.pointerId))return
  const g=workspace.gesture,x=e.clientX,y=e.clientY,dx=x-g.x,dy=y-g.y
  points.set(e.pointerId,[x,y])
  if(g.type==='pinch'){
    if(points.size===2){
      const p=pinchState()
      zoom(p.distance/g.distance,p.cx,p.cy,g.camera,g.cx,g.cy)
    }
    return
  }
  if(g.pointer!==e.pointerId||(!g.moved&&Math.hypot(dx,dy)<6))return
  if(!g.moved&&g.type==='add'&&workspace.phone&&e.pointerType==='touch'){
    if(g.swipe==='scroll')return
    g.swipe=traySwipe(dx,dy)
    if(g.swipe!=='drag')return
  }
  if(g.type==='tray'){
    g.moved=true
    $('shelf').classList.add('dragging')
    positionTray({x:g.left+dx,y:g.top+dy})
    return
  }
  if(!g.moved){
    g.moved=true
    hideTooltip()
    // Touch already captured the original label or SVG. Transferring its
    // capture to the parent would fire lostpointercapture and cancel the drag.
    if(!e.target.hasPointerCapture?.(e.pointerId)){
      try{(g.type==='pan'?$('board'):g.target).setPointerCapture(e.pointerId)}catch{}
    }
    if(g.type==='move'||g.type==='add'){
      $('board').classList.add('moving-part')
      g.preview=beginPreview(g.id,g.kind)
    }
    if(g.type==='wire'){
      const {port,sel,moveTarget}=workspace
      g.before={port,sel,moveTarget}
      workspace.port=g.jack
      workspace.sel=null
      refresh()
    }
  }
  if(g.type==='pan')workspace.map.pan(g,dx,dy)
  else previewDrag(g,x,y)
})
function previewDrag(g,x,y){
  const over=document.elementFromPoint(x,y),allowed=canDrop(over)
  let snapped
  if(g.type==='move'){
    const n=$('node-'+g.id)
    const dx=x-g.x,dy=y-g.y+g.camera.y-workspace.camera.y
    const u=boundX(g.loc[0]+dx/workspace.camera.z,n.offsetWidth),v=boundY(g.loc[1]+dy/workspace.camera.z,n.offsetHeight)
    n.classList.add('moving')
    g.deleting=g.id.startsWith('p')&&!!over?.closest('#shelf')
    $('shelf').classList.toggle('drop',g.deleting&&session.lesson.deletable)
    g.preview.show([u,v],allowed)
  }else if(g.type==='add'){
    g.preview.show(localXY(x,y),allowed)
  }else if(g.type==='wire'){
    snapped=near(x,y,over)
    draw(snapped?point(snapped):localXY(x,y),snapped)
  }
  if(workspace.phone)followEdge(g,x,y,allowed&&!snapped?edgeSpeed(y,canvasArea()):0)
}
// Scroll only the active page. A quick pass over the edge, a snapped wire
// or a drop on the tray must never start navigation.
function followEdge(g,x,y,speed){
  if(g.scroll?.speed*speed>0){
    Object.assign(g.scroll,{x,y,speed})
    return
  }
  if(g.scroll)cancelAnimationFrame(g.scroll.frame)
  g.scroll=null
  if(!speed)return
  const scroll=g.scroll={x,y,speed}
  let last=performance.now()+180
  function tick(now){
    if(now>last){
      const origin=workspace.camera.y
      workspace.camera.y+=scroll.speed*Math.min(now-last,40)
      applyView(origin)
      if(workspace.camera.y===origin){g.scroll=null;return}
      last=now
      previewDrag(g,scroll.x,scroll.y)
    }
    if(g.scroll===scroll)scroll.frame=requestAnimationFrame(tick)
  }
  scroll.frame=requestAnimationFrame(tick)
}
document.addEventListener('pointerup',e=>{
  const g=workspace.gesture
  if(!g||!points.has(e.pointerId))return
  if(topDialog())return cancelGesture()
  if(g.type==='pinch'){
    points.delete(e.pointerId)
    if(points.size)return
    workspace.ignoreClick=Infinity
    endGesture(g)
    workspace.map.release()
    return
  }
  // Check the drop while the contextual actions are still out of the way.
  const x=e.clientX,y=e.clientY,over=g.moved&&document.elementFromPoint(x,y)
  const layout=g.preview?.finish()
  endGesture(g)
  // At a scroll boundary the browser may still synthesize a click.
  if(g.moved||g.swipe)workspace.ignoreClick=performance.now()+300
  if(!g.moved)return
  if(g.type==='pan'){workspace.map.release();return}
  if(g.type==='tray'){
    $('shelf').classList.remove('dragging')
    positionTray({x:g.left+e.clientX-g.x,y:g.top+e.clientY-g.y})
    return
  }
  $('floating')?.remove();$('shelf').classList.remove('drop')
  if(g.type==='wire'){
    const k=near(x,y,over)
    if(!k){
      Object.assign(workspace,g.before)
      restoreView(g)
      return refresh()
    }
    pick(k)
    if(workspace.port){workspace.port=null;refresh()}
    return
  }
  if(g.deleting&&over?.closest('#shelf'))return remove(g.id)
  if(!layout||!canDrop(over)){
    restoreView(g)
    return renderBoard()
  }
  if(g.type==='move')move(g.id,{layout})
  else add(g.kind,layout)
})
function cancelGesture(){
  workspace.map.cancel()
  stopDrag()
}
document.addEventListener('pointercancel',e=>{
  if(points.has(e.pointerId))cancelGesture()
})
document.addEventListener('lostpointercapture',e=>{
  if(points.has(e.pointerId)&&workspace.gesture?.type!=='pinch')cancelGesture()
})
document.addEventListener('visibilitychange',()=>{if(document.hidden)stopDrag()})
window.addEventListener('blur',stopDrag)
$('shelf').addEventListener('dblclick',e=>{
  if(e.target.closest('.tray-handle'))positionTray(null)
})
document.addEventListener('click',e=>{
  if(workspace.gesture||$('screen-notice').open||performance.now()<workspace.ignoreClick&&e.detail)return
  const t=e.target,el=t.closest('[data-do]'),jack=t.closest('.port'),card=t.closest('.node')
  const dialog=topDialog()
  if(dialog?.classList.contains('tray-browser')&&!dialog.contains(t)){
    if(el?.dataset.piece){inspectPart(dialog,el.dataset.piece);return}
    dialog.close()
    if(el?.dataset.do!=='parts')return
  }
  if(el){action(el.dataset.do,el);return}
  if(dialog)return
  if(jack){
    pick(jack.dataset.port)
    if(e.detail&&workspace.port&&isIn(jack.dataset.port))previewWire(e)
    return
  }
  if(workspace.moveTarget&&workspace.sel===workspace.moveTarget&&t.closest('#board')){
    move(workspace.sel,{point:localXY(e.clientX,e.clientY)})
    return
  }
  if(card){
    const id=card.dataset.id
    if(workspace.sel===id)return
    workspace.port=null;workspace.sel=id;refresh()
  }else if(t.closest('#board')){workspace.port=workspace.sel=null;refresh()}
})
$('board').addEventListener('wheel',e=>{
  e.preventDefault()
  if(workspace.gesture||!e.deltaY)return
  const r=$('board').getBoundingClientRect()
  const delta=e.deltaY*(e.deltaMode===1?18:e.deltaMode===2?r.height:1)
  if(workspace.phone&&!e.ctrlKey){
    workspace.map.cancel()
    const origin=workspace.camera.y
    workspace.camera.y-=delta
    applyView(origin)
    return
  }
  zoom(Math.exp(-clamp(delta,-180,180)*.0016),e.clientX-r.left-workspace.size.cx,e.clientY-r.top-workspace.size.cy)
},{passive:false})
$('board').addEventListener('pointerover',e=>{if(!workspace.gesture&&e.target.classList.contains('port')&&!previewWire(e))draw(null,e.target.dataset.port)})
$('board').addEventListener('pointerout',e=>{if(!workspace.gesture&&e.target.classList.contains('port'))draw()})
$('board').addEventListener('focusin',e=>{if(e.target.dataset.port)draw(null,e.target.dataset.port)})
$('board').addEventListener('focusout',e=>{
  // A board rebuild removes the focused socket before mounting its replacement.
  if(e.target.dataset.port)queueMicrotask(()=>{if(e.target.isConnected&&!workspace.gesture)draw()})
})
document.addEventListener('input',e=>{
  if(e.target.id==='volume')soundSettings.set({volume:+e.target.value,muted:false})
})
document.addEventListener('change',async e=>{
  if(e.target.id==='upload'){
    const f=e.target.files[0]
    if(!f)return
    if(f.size>80000)return topDialog().querySelector('.form-error').textContent='文件过大。'
    const value=await f.text()
    if($('transfer'))$('transfer').value=value
  }
  if(e.target.id==='volume')cue('connect')
})
document.addEventListener('keydown',e=>{
  if(!workspace.map||e.isComposing||e.keyCode===229)return
  if(workspace.map.traveling){
    if(e.key==='Escape')workspace.map.cancel()
    if(!e.ctrlKey&&!e.metaKey&&!e.altKey)e.preventDefault()
    return
  }
  if(topDialog()){
    if(e.key==='Escape'&&topDialog().classList.contains('tray-browser'))topDialog().close()
    if(e.key==='Enter'&&(e.target.id==='name'||e.repeat)){
      e.preventDefault()
      if(!e.repeat)topDialog().querySelector('.is-primary').click()
    }
    return
  }
  if(workspace.map.browsing)return workspace.map.keyboard(e)
  if(workspace.gesture){
    if(e.key==='Escape')cancelGesture()
    if(['Enter',' ','Backspace','Delete','Escape'].includes(e.key))e.preventDefault()
    return
  }
  workspace.map.cancel()
  const menu=$('slot-menu')
  if(menu&&!menu.hidden){
    if(e.key==='Escape'){e.preventDefault();closeSlots(true)}
    if(['ArrowDown','ArrowUp','Home','End'].includes(e.key)){
      e.preventDefault()
      const items=all('button',menu),i=items.indexOf(e.target)
      const index=e.key==='Home'?0:e.key==='End'?items.length-1:e.key==='ArrowUp'?(i<=0?items.length-1:i-1):(i+1)%items.length
      items[index].focus()
    }
    return
  }
  const mod=e.ctrlKey||e.metaKey
  if(!mod&&!e.altKey&&e.key==='-'){
    e.preventDefault()
    if(!e.repeat)workspace.map.open()
    return
  }
  if(workspace.casesOpen&&e.target.closest('#case-panel,[data-do="cases"]')){
    const buttons=all('#case-panel button[data-do^="sample:"]')
    const index={ArrowLeft:session.caseIndex-1,ArrowRight:session.caseIndex+1,Home:0,End:buttons.length-1}[e.key]
    if(Number.isInteger(index)&&buttons.length){
      e.preventDefault()
      const button=buttons[clamp(index,0,buttons.length-1)]
      button.focus({preventScroll:true})
      button.click()
      return
    }
  }
  if(e.key==='Escape'){stopDrag();workspace.port=workspace.sel=null;refresh();return}
  if(mod&&e.key.toLowerCase()==='z'){e.preventDefault();history(!e.shiftKey);return}
  if(mod&&e.key==='Enter'){e.preventDefault();submit();return}
  if(workspace.selectedPart&&['Backspace','Delete'].includes(e.key)){e.preventDefault();remove(workspace.sel);return}
  const moves={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]},id=e.target.dataset.id
  if(e.target.closest('.tray-handle')&&(moves[e.key]||e.key==='Home')){
    e.preventDefault()
    const tray=$('shelf'),delta=moves[e.key],step=e.shiftKey?40:12
    positionTray(delta?{x:tray.offsetLeft+delta[0]*step,y:tray.offsetTop+delta[1]*step}:null)
    return
  }
  if(e.target.closest('.play-stops')&&moves[e.key]){
    const buttons=all('.play-stops button')
    buttons[clamp(buttons.indexOf(e.target)+moves[e.key].reduce((a,b)=>a+b),0,buttons.length-1)].focus()
  }
  if(id){
    if(['Enter',' '].includes(e.key)){e.preventDefault();e.target.click()}
    else if(moves[e.key]){
      e.preventDefault()
      const xy=position(id).map((v,i)=>v+moves[e.key][i]*(e.shiftKey?30:10))
      move(id,{point:xy})
      $('node-'+id).focus({preventScroll:true})
    }
  }
})
soundSettings.subscribe(()=>{
  if(session.lesson)header()
  if($('vol')){
    const s=soundSettings.read()
    $('vol').textContent=s.volume+'%'
    $('volume').value=s.volume
    topDialog()?.querySelector('.volume-btn')?.replaceChildren()
    const b=document.querySelector('.volume-btn')
    if(b)b.innerHTML=icon(audible(s)?'sound':'mute')
  }
})

export {stopDrag}
