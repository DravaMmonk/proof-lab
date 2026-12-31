import {$} from '../ui/dom.js'
import {workspace} from './workspace.js'
import {wirePath} from './wire-shape.js'
import {shareGeometry} from './layout.js'

// Each link keeps a single pair of paths for the lifetime of the board.
// Move those paths between layers only when the player picks up a card.
const centers=new Map()
export const point=key=>centers.get(key)
let sockets,edges,artwork,selection
export function mountWires(ports,links,color,html){
  sockets=ports
  artwork=html
  centers.clear()
  const outputs=new Set(Object.values(links))
  for(const {button,key} of sockets){
    const input=key.includes('.'),src=input?links[key]:key
    button.style.setProperty('--wire',src?color(src):'var(--w0)')
    button.classList.toggle('connected',input?!!src:outputs.has(key))
  }
  const layer=$('wires')
  $('moving-wires').replaceChildren()
  edges=Object.entries(links).map(([input,output])=>({input,output,id:input.split('.')[0]}))
  layer.innerHTML=edges.map(()=>'<g class="wire"><path class="halo"/><path class="lead"/></g>').join('')
  edges.forEach((edge,i)=>{
    const {input,output}=edge
    edge.el=layer.children[i]
    edge.el.style.color=color(output)
    Object.assign(edge.el.dataset,{input,output})
  })
  selection=null
}

function place({button,key},x,y){
  const old=point(key)
  if(old&&x===old[0]&&y===old[1])return false
  centers.set(key,[x,y])
  button.style.left=x+'px'
  button.style.top=y+'px'
  return true
}
export function placePorts(){
  const origin=$('world').getBoundingClientRect(),{z}=workspace.camera
  for(const p of sockets){
    const r=p.anchor.getBoundingClientRect()
    p.x=(r.left+r.width/2-origin.left)/z
    p.y=(r.top+r.height/2-origin.top)/z
    p.dx=p.x-parseFloat(p.owner.style.left)
    p.dy=p.y-parseFloat(p.owner.style.top)
  }
  let changed=false
  for(const p of sockets)if(place(p,p.x,p.y))changed=true
  shareGeometry(centers,artwork)
  if(changed)routeLinks()
  draw()
}
export function movePorts(cards){
  for(const p of sockets){
    const card=cards.get(p.owner.dataset.id)
    place(p,card.x+p.dx,card.y+p.dy)
  }
  routeLinks(true)
  draw()
}

function routeLinks(dragging=false){
  for(const edge of edges){
    const start=point(edge.output),end=point(edge.input)
    // A card floating over a stationary lead should not pull it along.
    if(dragging&&edge.start===start&&edge.end===end)continue
    edge.start=start
    edge.end=end
    route(edge.el,wirePath(start,end,workspace.phone,centers.values()))
  }
}
function route(group,d){
  for(const path of group.children)path.setAttribute('d',d)
}
function focus(hover){
  const {gesture}=workspace
  const moving=gesture?.moved&&gesture.type==='move'?gesture.id:null
  const sel=moving??workspace.sel,port=moving?null:workspace.port
  if(moving)hover=''
  if(selection&&selection.hover===hover&&selection.port===port&&selection.sel===sel&&selection.moving===moving)return
  selection={port,sel,hover,moving}
  const layer=$('wires'),lit=new Set(),plain=[],raised=[]
  for(const {input,output,id,el} of edges){
    const highlight=(!port&&sel&&(sel===output||sel===id))||hover===output||hover===input||port===output||port===input
    el.classList.toggle('lit',highlight)
    if(highlight){
      lit.add(input);lit.add(output)
      raised.push(el)
    }else plain.push(el)
  }
  // Hover reorders crossings. A drag also lifts the attached leads above
  // the moving card, leaving every unrelated lead on the workbench.
  if(moving)$('moving-wires').append(...raised)
  else plain.push(...raised)
  for(const [i,el] of plain.entries()){
    if(layer.children[i]!==el)layer.insertBefore(el,layer.children[i]??null)
  }
  layer.classList.toggle('focus-wires',lit.size>0)
  for(const {key,button,owner} of sockets){
    button.classList.toggle('moving',owner.dataset.id===moving)
    button.classList.toggle('lifted',!!moving&&lit.has(key))
    button.classList.toggle('armed',key===port)
    button.classList.toggle('snapped',!!port&&key===hover)
    button.classList.toggle('lit',lit.has(key)&&!button.classList.contains('unmatched'))
    button.setAttribute('aria-pressed',String(key===port))
  }
}
export function draw(ghost=null,hover=''){
  const {port}=workspace,trail=$('wire-preview')
  focus(hover)
  if(!ghost||!port){
    for(const path of trail.children)path.removeAttribute('d')
    return
  }
  const start=point(port)
  route(trail,port.includes('.')?wirePath(ghost,start,workspace.phone):wirePath(start,ghost,workspace.phone))
}
