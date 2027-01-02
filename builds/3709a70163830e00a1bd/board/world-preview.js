import {data,lessons,session,hardMode} from '../course/session.js'
import {savedSubmission,withLibrary} from '../course/library.js'
import {$,all} from '../ui/dom.js'
import {circuitFaces} from './faces.js'
import {mountFaces,showReadings} from './face-layout.js'
import {drawPortFormulas} from './port-glyphs.js'
import {assess,assessTask} from '../core/proof.js'
import {sameCircuit} from './submission.js'
import {workspace} from './workspace.js'
import {cardBox,minZoom,resolveLayout} from './layout.js'
import {briefText} from '../ui/mission.js'
import {diagramWires,wirePaint} from './wire-shape.js'

// A saved board can be visible before its first visit in this session.
// Use the same face builder as the editor, without installing a second editor.
function previewLesson(part){
  return withLibrary(lessons[part.index].tasks[part.step],data,session.library)
}

function faceLayer(part,html){
  const root=document.createElement('div')
  root.className='board-layer circuit map-preview'+(lessons[part.index].tasks[part.step].presentation.mode==='match'?' intro':'')
  root.dataset.task=part.number
  if(!html)return root
  root.innerHTML=html
  // Never duplicate live editor IDs, controls, focus targets or actions.
  for(const frame of all('.watch-frame',root)){
    const mark=document.createElement('span')
    mark.className='watch-frame'
    mark.append(...frame.children)
    frame.replaceWith(mark)
  }
  for(const el of all('button,.port-anchor',root))el.remove()
  for(const el of all('[id]',root))el.removeAttribute('id')
  for(const el of all('[tabindex]',root))el.removeAttribute('tabindex')
  for(const el of all('.node',root)){
    el.classList.remove('selected')
    el.dataset.preview=el.dataset.id
    el.removeAttribute('data-id')
  }
  return root
}

function preparePart(item,compact,zoom){
  const {part,root}=item
  const {board}=part,lesson=previewLesson(part),task=lesson.cases[0]
  const saved=savedSubmission(data,lessons[part.index],lesson)
  const submitted=saved&&sameCircuit(saved.board,board)
  const report=submitted?assessTask(board,lesson):assess(board,task)
  if(workspace.phone)root.style.setProperty('--page-width',Math.floor((workspace.size.w-18)/zoom)+'px')
  $('neighbors').append(root)
  const state={lesson,board,task,report,checked:submitted&&report.pass}
  const {view}=mountFaces(root,state,{compact,hard:hardMode(),preview:true})
  if(!workspace.phone){
    if(lesson.hasCases)showReadings(root,lesson,report,0)
    drawPortFormulas(root)
  }
  if(workspace.phone&&part.diagram.cards.some(c=>!board.pos.phone?.[c.id])){
    const brief=item.brief=document.createElement('section')
    brief.inert=true
    brief.className='play-mission shut'
    brief.innerHTML='<div class="mission-copy">'+briefText(part.index,part.step,lesson,task,view.full)+'</div>'
    $('sidebar').append(brief)
    item.tray=lesson.tray.length>0&&!lesson.presentation.trayClosed
  }
}

function measurePart(world,item,zoom){
  const {root,part}=item
  const cards=Array.from(root.children,el=>cardBox(el,el.dataset.id,0,0,zoom))
  const pos=resolveLayout(cards,part.board,item)
  if(!pos)return
  const boxes=new Map()
  for(const {id,w,h,el} of cards){
    const [x,y]=pos.get(id),ports={}
    const card=el.getBoundingClientRect()
    for(const anchor of all('.port-anchor',el)){
      const r=anchor.getBoundingClientRect(),index=anchor.dataset.socket.split('.')[1]??-1
      ports[index]=[(r.left-card.left+(r.width-card.width)/2)/workspace.camera.z,
        (r.top-card.top+(r.height-card.height)/2)/workspace.camera.z]
    }
    boxes.set(id,{x,y,w,h,ports})
  }
  world.sizePreview(part,{html:root.innerHTML,boxes})
}

// Measure restored layouts once, near the active board. Batch the inserts
// before reading the boxes, especially on small phones with many branches.
export function sizeNeighbors(world,scene){
  const compact=world.phone&&document.body.clientHeight<610
  const {anchor,frame}=scene,pending=[]
  for(const t of scene.tiles){
    if(t===anchor||Math.abs(t.x)>(anchor.w+t.w)/2+frame.w||Math.abs(t.y)>(anchor.h+t.h)/2+frame.h)continue
    const part=t.sections[0].source
    if(part.sample||part.status==='locked')continue
    const task=lessons[part.index].tasks[part.step]
    if(part.board===task.start&&!compact&&task.presentation.mode!=='match'&&(world.phone||!task.hasCases))continue
    pending.push({part,root:faceLayer(part)})
  }
  if(!pending.length)return false
  const zoom=minZoom()
  try{
    for(const item of pending)preparePart(item,compact,zoom)
    for(const item of pending)measurePart(world,item,zoom)
    return pending.some(({part})=>part.sample)
  }finally{
    for(const {root,brief} of pending){root.remove();brief?.remove()}
  }
}

function preview(part,phone,left,top,live){
  let html=live||part.sample?.html
  if(!html){
    const lesson=previewLesson(part)
    html=circuitFaces(lesson,part.board,lesson.cases[0],undefined,false,hardMode()).html
  }
  const root=faceLayer(part,html)
  const {byId}=part.diagram
  // Keep the editor's coordinates on the cards and sockets. Only the
  // parent translates by the (possibly fractional) distance to the editor.
  const {pins,paths}=diagramWires(part.diagram,phone,left,top)
  const connected=new Map()
  const curves=paths.map(({input,output,d})=>{
    const color=wirePaint(output)
    connected.set(output,color)
    connected.set(input,color)
    return '<path class="halo" d="'+d+'"/><path class="lead" style="color:'+color+'" d="'+d+'"/>'
  })
  for(const el of all('.node',root)){
    const c=byId.get(el.dataset.preview)
    if(!c){el.remove();continue}
    Object.assign(el.style,{left:c.x-left+'px',top:c.y-top+'px',width:c.w+'px',height:c.h+'px',
      minWidth:0,maxWidth:'none',minHeight:0})
  }
  const sockets=Array.from(pins,([key,[x,y]])=>{
    const color=connected.get(key)||(key.includes('.')?'var(--play-ink)':wirePaint(key))
    return '<span class="port '+(connected.has(key)?'connected':'')+'" style="--wire:'+color+';left:'+x+'px;top:'+y+'px"></span>'
  })
  root.insertAdjacentHTML('beforeend','<svg class="board-wires">'+curves.join('')+'</svg>'+sockets.join(''))
  return root
}

// Keep only nearby artwork mounted. A pan moves the parent transform, never
// the individual faces, and never replays the player's edits on each frame.
export function neighborViews(){
  const mounted=new Map(),groups=new Map()
  function levelGroup(host,tile){
    if(!groups.has(tile)){
      const group=document.createElement('div')
      group.className='map-level'
      group.dataset.level=tile.number
      host.append(group)
      groups.set(tile,group)
    }
    return groups.get(tile)
  }
  return (scene,parts,view,middle)=>{
    const host=$(middle?'map-faces':'neighbors')
    const shown=new Set()
    if(scene.anchor||middle){
      const {x,y,z}=view
      host.style.transform=middle?
        'translate('+(middle.width/2-x*z)+'px,'+(middle.height/2-y*z)+'px) scale('+z+')':
        'translate('+scene.center.u+'px,'+scene.center.v+'px)'
      for(const part of parts)if(part!==scene.center&&part.status!=='locked')shown.add(part)
    }
    // A local edit creates a new ring of projections. Keep the neighboring
    // faces when only their distance from the editor has changed.
    const visibleDiagrams=new Set()
    for(const part of shown){
      const key=middle?part.diagram:part.source.diagram
      visibleDiagrams.add(key)
      const left=part.x-part.u,top=part.y-part.v
      let el=mounted.get(key)
      if(!el){
        el=preview(part,scene.phone,left,top,part===middle?.current&&middle.html)
        mounted.set(key,el)
      }
      const parent=middle?levelGroup(host,part.tile):host
      if(el.parentElement!==parent)parent.append(el)
      el.style.transform='translate('+left+'px,'+top+'px)'
    }
    for(const [key,el] of mounted)if(!visibleDiagrams.has(key)){
      el.remove()
      mounted.delete(key)
    }
    // A task drawing never receives focus on its own in the atlas.
    for(const [tile,group] of groups){
      if(!middle||!group.childElementCount){
        group.remove()
        groups.delete(tile)
      }else{
        group.classList.toggle('focused',tile===middle.focus)
        group.classList.toggle('hovered',tile===middle.hover)
      }
    }
    return shown
  }
}
