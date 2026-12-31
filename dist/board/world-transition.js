import {$} from '../ui/dom.js'
import {travelView} from './world-camera.js'
import {workspace} from './workspace.js'
import {applyView} from './layout.js'

// The outgoing editor must never own an editor ID,
// receive a click or take part in the next board's measurements.
function copy(el){
  const clone=el.cloneNode(true)
  clone.inert=true
  clone.removeAttribute('id')
  clone.setAttribute('aria-hidden','true')
  for(const node of clone.querySelectorAll('[id]')){
    if(node.id==='ports')node.classList.add('travel-ports')
    node.removeAttribute('id')
  }
  for(const g of clone.querySelectorAll('[mask]'))g.removeAttribute('mask')
  for(const mask of clone.querySelectorAll('mask'))mask.remove()
  return clone
}

// Keep the outgoing seams, leads and neighbors in the same camera as
// their cards until the new region takes over. The dots stay on the board.
function snapshot(layers){
  const canvas=document.createElement('canvas')
  canvas.className='travel-paper'
  canvas.setAttribute('aria-hidden','true')
  canvas.width=layers[0].width
  canvas.height=layers[0].height
  const ctx=canvas.getContext('2d')
  for(const layer of layers)ctx.drawImage(layer,0,0)
  return canvas
}

// The two maps arrange distant boards differently. Keep the selected
// circuit registered while the surrounding paper changes under the camera.
export function mapBlend(panel,from,inward){
  const layer=document.createElement('div')
  const sheet=snapshot([$('proof-map'),$('proof-light')])
  const width=panel.clientWidth,height=panel.clientHeight
  layer.className='atlas-blend'
  layer.append(sheet)
  if(!inward)layer.append(copy($('atlas-art')))
  // Reuse both end frames. Fitting the whole atlas must not temporarily
  // mount every detailed circuit in a large neighborhood.
  function transform(base,view){
    const z=view.z/base.z
    const x=width/2*(1-z)+(base.x-view.x)*view.z
    const y=height/2*(1-z)+(base.y-view.y)*view.z
    return 'translate('+x+'px,'+y+'px) scale('+z+')'
  }
  return {
    frame(view,p,to){
      if(!layer.isConnected)panel.append(layer)
      const k=Math.min(1,Math.max(0,(p-(inward?.5:.1))/.4))
      const opacity=k*k*(3-2*k)
      layer.style.transform=transform(from,view)
      layer.style.opacity=1-opacity
      panel.style.setProperty('--map-transform',transform(to,view))
      panel.style.setProperty('--map-ink',opacity)
    },
    dispose(){
      layer.remove()
      sheet.width=0
      panel.style.removeProperty('--map-transform')
      panel.style.removeProperty('--map-ink')
    }
  }
}

function midpoint(el){
  const {left,top,width,height}=el.getBoundingClientRect()
  return {x:left+width/2,y:top+height/2}
}

// Match the card closest to the player's focus, including when entering
// the bottom of a page whose first row is several screens away.
function previewAnchor(board,to){
  const center=midpoint(board)
  let nearest,distance=Infinity
  for(const el of $('neighbors').querySelectorAll('[data-task="'+to.number+'"] [data-preview]')){
    const {x,y}=midpoint(el),d=Math.hypot(x-center.x,y-center.y)
    if(d>=distance)continue
    distance=d
    nearest={id:el.dataset.preview,x,y,z:workspace.camera.z}
  }
  return nearest
}

export function handoff({to,dx,dy,change,redraw,reduced,mode}){
  const board=$('board'),world=$('world')
  const dragging=mode==='drag'
  const anchor=previewAnchor(board,to)
  function arrive(){
    change()
    world.style.translate=''
    const target=anchor&&$('node-'+anchor.id)
    if(target&&dragging&&workspace.phone){
      workspace.camera.y+=anchor.y-midpoint(target).y
      applyView()
    }
    redraw()
    return target
  }
  if(reduced){arrive();return}
  const layers=[$('proof-map'),$('proof-light')]
  const sheet=snapshot(layers),old=copy(world)
  old.classList.add('travel-layer')
  const [ox,oy=0]=(old.style.translate||'0px').split(' ').map(parseFloat)
  const grid=board.style.backgroundPosition.split(' ').map(parseFloat)
  const spacing=parseFloat(board.style.backgroundSize)
  const target=arrive()
  const area=board.getBoundingClientRect()
  let ratio=1
  if(target){
    const end=midpoint(target)
    const scale=anchor.z/workspace.camera.z
    const x=anchor.x-area.left-(end.x-area.left)*scale
    const y=anchor.y-area.top-(end.y-area.top)*scale
    if(dragging||Math.abs(x)<=area.width&&Math.abs(y)<=area.height){
      ratio=scale;dx=x;dy=y
    }
  }
  const duration=dragging?360:480
  const incoming=[...layers,world]
  const start={x:-dx/ratio,y:-dy/ratio,z:ratio},end={x:0,y:0,z:1}
  const {backgroundPosition,backgroundSize}=board.style
  // Align the grid to its closest repeat to avoid a jump as the camera settles.
  const phase=backgroundPosition.split(' ').map((value,i)=>{
    const shift=(parseFloat(value)*ratio+(i?dy:dx)-grid[i])/spacing
    return (shift-Math.round(shift))*spacing
  })
  board.append(old,sheet)
  function plane(el,x,y,z,opacity){
    el.style.translate=x+'px '+y+'px'
    el.style.scale=z
    el.style.opacity=opacity
  }
  // Each board is one plane. Derive both transforms from the same camera
  // so the visible destination, its leads and its sockets stay registered.
  function frame(p){
    const {x,y,z}=travelView(start,end,p),scale=z/ratio
    const tx=-x*z,ty=-y*z,sx=tx-dx*scale,sy=ty-dy*scale
    const k=p*p*(3-2*p)
    plane(old,sx+ox*scale,sy+oy*scale,scale,1-k)
    plane(sheet,sx,sy,scale,1-k)
    for(const layer of incoming)plane(layer,tx,ty,z,k)
    board.style.backgroundPosition=(sx+(grid[0]+phase[0]*k)*scale)+'px '+(sy+(grid[1]+phase[1]*k)*scale)+'px'
    board.style.backgroundSize=spacing*scale+'px '+spacing*scale+'px'
  }
  frame(0)
  return {duration,frame,
    dispose(){
      for(const layer of incoming)Object.assign(layer.style,{translate:'',scale:'',opacity:''})
      Object.assign(board.style,{backgroundPosition,backgroundSize})
      sheet.remove()
      sheet.width=0
      old.remove()
    }
  }
}
