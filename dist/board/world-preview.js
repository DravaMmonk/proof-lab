import {data,lessons,session,hardMode} from '../course/session.js'
import {withLibrary} from '../course/library.js'
import {$,all} from '../ui/dom.js'
import {circuitFaces} from './faces.js'
import {terminalColumns} from './flow.js'
import {minZoom,phoneOpening} from './layout.js'
import {briefText} from '../ui/mission.js'
import {port,handles} from './wire-shape.js'

// A saved board can be visible before its first visit in this session.
// Use the same face builder as the editor, without installing a second editor.
function faces(part){
  const base=lessons[part.index].tasks[part.step]
  const lesson=withLibrary(base,data,session.library)
  const {html,view}=circuitFaces(lesson,part.board,lesson.cases[0],undefined,false,hardMode())
  return {lesson,html,view}
}

function faceLayer(part,html){
  const root=document.createElement('div')
  root.className='board-layer circuit map-preview'+(lessons[part.index].tasks[part.step].presentation.mode==='match'?' intro':'')
  root.dataset.task=part.number
  root.innerHTML=html
  // Never duplicate live editor IDs, controls, focus targets or actions.
  for(const el of all('button,.port-anchor',root))el.remove()
  for(const el of all('.node',root)){
    el.removeAttribute('id')
    el.removeAttribute('tabindex')
    el.dataset.preview=el.dataset.id
    el.removeAttribute('data-id')
  }
  return root
}

// The reference opening is measured at 390px. Intro cards track the
// phone width, and short screens also reclaim the hidden reading row.
// Measure these faces together once, before attaching the local leads.
export function sizeOpenings(world,scene){
  const compact=document.body.clientHeight<610
  const pending=[]
  // Only the first ring is reachable from the workbench in a single pan.
  const {anchor,frame}=scene
  for(const t of scene.tiles){
    if(t===anchor||Math.abs(t.x)>(anchor.w+t.w)/2+frame.w||Math.abs(t.y)>(anchor.h+t.h)/2+frame.h)continue
    const part=t.sections[0].source
    if(part.sample||part.status==='locked')continue
    const task=lessons[part.index].tasks[part.step]
    if(!compact&&task.presentation.mode!=='match')continue
    const {html,view,lesson}=faces(part),root=faceLayer(part,html)
    const {inputs,outputs}=terminalColumns(task.cases[0])
    root.style.setProperty('--inputs',inputs)
    root.style.setProperty('--outputs',outputs)
    $('neighbors').append(root)
    const brief=document.createElement('section')
    brief.inert=true
    brief.className='play-mission shut'
    brief.innerHTML='<div class="mission-copy">'+briefText(part.index,part.step,lesson,lesson.cases[0],view.full)+'</div>'
    $('sidebar').append(brief)
    pending.push({part,root,html,brief,lesson})
  }
  if(!pending.length)return
  for(const {part,root,html,brief,lesson} of pending){
    const cards=Array.from(root.children,el=>{
      const id=el.dataset.preview,style=getComputedStyle(el)
      const w=Math.ceil(parseFloat(style.width)),h=compact?Math.ceil(parseFloat(style.height)):part.diagram.byId.get(id).h
      return {id,w,h}
    })
    const tray=lesson.tray.length>0&&!lesson.presentation.trayClosed
    const pos=phoneOpening(cards,part.board.links,minZoom(),brief,tray)
    if(!pos)continue
    const boxes=new Map()
    for(const {id,w,h} of cards){
      const [x,y]=part.board.pos.phone?.[id]??pos[id]
      boxes.set(id,{x,y,w,h,ports:{}})
    }
    world.sizePreview(part,{html,boxes})
  }
  for(const {root,brief} of pending){root.remove();brief.remove()}
  return true
}

function preview(part,phone,left,top){
  const root=faceLayer(part,part.sample?.html??faces(part).html)
  const {byId,wires}=part.diagram
  // Keep the editor's coordinates on the cards and sockets. Only the
  // parent translates by the (possibly fractional) distance to the editor.
  function pin(card,index){
    const [x,y]=port(card,index,phone)
    return [x-left,y-top]
  }
  const pins=[],connected=new Set()
  const curves=wires.map(edge=>{
    const a=pin(edge.from,-1),b=pin(edge.to,edge.port)
    connected.add(edge.from.id)
    connected.add(edge.to.id+'.'+edge.port)
    const d='M'+a.join(' ')+' C'+[...handles(...a,...b,phone),...b].join(' ')
    return '<path class="halo" d="'+d+'"/><path class="lead" d="'+d+'"/>'
  })
  for(const el of all('.node',root)){
    const c=byId.get(el.dataset.preview)
    if(!c){el.remove();continue}
    Object.assign(el.style,{left:c.x-left+'px',top:c.y-top+'px',width:c.w+'px',height:c.h+'px',
      minWidth:0,maxWidth:'none',minHeight:0})
    for(let i=c.id[0]==='t'?0:-1;i<c.inputs;i++){
      const [x,y]=pin(c,i)
      const key=i<0?c.id:c.id+'.'+i
      pins.push('<span class="port '+(connected.has(key)?'connected':'')+'" style="left:'+x+'px;top:'+y+'px"></span>')
    }
  }
  root.insertAdjacentHTML('beforeend','<svg class="board-wires">'+curves.join('')+'</svg>'+pins.join(''))
  return root
}

// Keep only nearby artwork mounted. A pan moves the parent transform, never
// the individual faces, and never replays the player's edits on each frame.
export function neighborViews(){
  const host=$('neighbors'),mounted=new Map()
  return (scene,visible,z)=>{
    const shown=new Set()
    if(scene.anchor&&z>=.18){
      host.style.transform='translate('+scene.center.u+'px,'+scene.center.v+'px)'
      for(const t of visible)for(const part of t.sections){
        if(part===scene.center||part.status==='locked')continue
        shown.add(part)
      }
    }
    // A local edit creates a new ring of projections. Keep the neighboring
    // faces when only their distance from the editor has changed.
    for(const part of shown){
      const key=part.source.diagram
      const left=part.x-part.u,top=part.y-part.v
      let el=mounted.get(key)
      if(!el){
        el=preview(part,scene.phone,left,top)
        host.append(el)
        mounted.set(key,el)
      }
      el.style.transform='translate('+left+'px,'+top+'px)'
    }
    const visibleDiagrams=new Set(Array.from(shown,p=>p.source.diagram))
    for(const [key,el] of mounted)if(!visibleDiagrams.has(key)){
      el.remove()
      mounted.delete(key)
    }
    return shown
  }
}
