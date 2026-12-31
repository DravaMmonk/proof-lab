import {$} from '../ui/dom.js'
import {sharedCards} from './world-wires.js'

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
  return clone
}

function floating(el){
  const node=copy(el),rect=el.getBoundingClientRect()
  const width=el.offsetWidth,height=el.offsetHeight
  Object.assign(node.style,{width:width+'px',height:height+'px',left:'0',top:'0',transformOrigin:'0 0'})
  return {node,rect,width,height}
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

export function handoff(from,to,dx,dy,change,reduced,mode,finish){
  if(reduced){change();return}
  const board=$('board'),world=$('world')
  const layers=[$('proof-map'),$('proof-light')]
  const sheet=snapshot(layers),old=copy(world)
  old.classList.add('travel-layer')
  const carry=[]
  for(const [a,b] of sharedCards(from,to)){
    const first=floating($('node-'+a))
    old.querySelector('[data-id="'+a+'"]').style.visibility='hidden'
    carry.push({first,id:b})
  }
  change()
  world.style.translate=''
  const area=board.getBoundingClientRect()
  const duration={drag:400,task:440,win:560}[mode]
  const timing={duration,easing:'cubic-bezier(.38,.04,.26,1)',fill:'both'}
  const animations=[]
  function animate(el,frames){animations.push(el.animate(frames,timing))}
  for(const item of carry){
    item.el=$('node-'+item.id)
    item.last=floating(item.el)
    item.el.style.visibility='hidden'
  }
  board.append(old,sheet)
  const shift=(x,y)=>x+'px '+y+'px'
  const start=old.style.translate||'0px 0px'
  const [ox,oy]=start.split(' ').map(parseFloat)
  animate(old,[{opacity:1,translate:start},{opacity:0,translate:shift(ox-dx,(oy||0)-dy)}])
  animate(sheet,[{opacity:1,translate:'0px 0px'},{opacity:0,translate:shift(-dx,-dy)}])
  const incoming=[{opacity:0,translate:shift(dx,dy)},{opacity:1,translate:'0px 0px'}]
  for(const layer of [...layers,world])animate(layer,incoming)
  for(const item of carry){
    const {first,last}=item
    const layer=item.layer=document.createElement('div')
    layer.className='travel-card'
    layer.append(first.node,last.node)
    board.append(layer)
    // The two faces share one moving rectangle. The old face stays opaque
    // until its replacement has completely covered it.
    last.node.style.transform='scale('+first.width/last.width+','+first.height/last.height+')'
    const transform=r=>'translate('+(r.left-area.left)+'px,'+(r.top-area.top)+'px) scale('+r.width/first.width+','+r.height/first.height+')'
    animate(layer,[{transform:transform(first.rect)},{transform:transform(last.rect)}])
    animate(last.node,[{opacity:0},{opacity:0,offset:.22},{opacity:1,offset:.75},{opacity:1}])
    animate(first.node,[{opacity:1,offset:.74},{opacity:0}])
  }
  const arrival=animations.at(-1)
  arrival.onfinish=finish
  return ()=>{
    arrival.onfinish=null
    for(const a of animations)a.cancel()
    sheet.remove()
    sheet.width=0
    old.remove()
    for(const {el,layer} of carry){el.style.visibility='';layer.remove()}
  }
}
