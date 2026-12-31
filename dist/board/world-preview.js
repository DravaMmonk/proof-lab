import {data,lessons,session,hardMode} from '../course/session.js'
import {withLibrary} from '../course/library.js'
import {$,all} from '../ui/dom.js'
import {circuitFaces} from './faces.js'
import {port,handles} from './wire-shape.js'

// A saved board can be visible before its first visit in this session.
// Use the same face builder as the editor, without installing a second editor.
function artwork(part){
  if(part.sample?.html)return part.sample.html
  const base=lessons[part.index].tasks[part.step]
  const lesson=withLibrary(base,data,session.library)
  return circuitFaces(lesson,part.board,lesson.cases[0],undefined,false,hardMode()).html
}

function preview(part,phone){
  const root=document.createElement('div')
  root.className='board-layer circuit map-preview'+(lessons[part.index].tasks[part.step].presentation.mode==='match'?' intro':'')
  root.dataset.task=part.number
  root.innerHTML=artwork(part)
  // Never duplicate live editor IDs, controls, focus targets or actions.
  for(const el of all('button',root))el.remove()
  const {byId,wires}=part.diagram
  const pins=[],connected=new Set()
  const curves=wires.map(edge=>{
    const a=port(edge.from,-1,phone),b=port(edge.to,edge.port,phone)
    connected.add(edge.from.id)
    connected.add(edge.to.id+'.'+edge.port)
    const d='M'+a.join(' ')+' C'+[...handles(...a,...b,phone),...b].join(' ')
    return '<path class="halo" d="'+d+'"/><path class="lead" d="'+d+'"/>'
  })
  for(const el of all('.node',root)){
    const c=byId.get(el.dataset.id)
    if(!c){el.remove();continue}
    el.removeAttribute('id')
    el.removeAttribute('tabindex')
    el.removeAttribute('data-id')
    Object.assign(el.style,{left:c.x+'px',top:c.y+'px',width:c.w+'px',height:c.h+'px',
      minWidth:0,maxWidth:'none',minHeight:0})
    for(let i=c.id[0]==='t'?0:-1;i<c.inputs;i++){
      const [x,y]=port(c,i,phone)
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
    for(const [part,el] of mounted)if(!shown.has(part)){
      el.remove()
      mounted.delete(part)
    }
    for(const part of shown)if(!mounted.has(part)){
      const el=preview(part,scene.phone)
      host.append(el)
      mounted.set(part,el)
    }
    return shown
  }
}
