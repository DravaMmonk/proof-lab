import {$} from '../ui/dom.js'
import {workspace} from './workspace.js'
import {handles} from './wire-shape.js'
import {shareGeometry} from './layout.js'

function curve([x,y],[u,v]){
  const [a,b,c,d]=handles(x,y,u,v,workspace.phone)
  // Reverse wires bend past both sockets. Include the halo in the mask.
  const left=Math.min(x,c)-6,top=Math.min(y,d)-6
  const right=Math.max(u,a)+6,bottom=Math.max(v,b)+6
  const bounds=`x="${left}" y="${top}" width="${right-left}" height="${bottom-top}"`
  return {d:'M'+x+' '+y+' C'+[a,b,c,d,u,v].join(' '),bounds}
}
// Cut out only the 22px sockets this wire actually connects to.
function maskedWire(index,[x,y],[u,v],bounds,content,snapped=true){
  const id='wire-mask-'+index
  const hole=(cx,cy)=>`<circle cx="${cx}" cy="${cy}" r="11" fill="black"/>`
  return `<mask id="${id}" maskUnits="userSpaceOnUse" ${bounds}><rect ${bounds} fill="white"/>${hole(x,y)}${snapped?hole(u,v):''}</mask>`+
    `<g mask="url(#${id})">${content}</g>`
}

// The editor owns one pair of SVG layers. Reuse every stationary wire,
// including its endpoint mask, until a new board is mounted.
const centers=new Map()
export const point=key=>centers.get(key)
let sockets,edges,artwork,focus,trail,selection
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
  edges=Object.entries(links).map(([input,output])=>({input,output,id:input.split('.')[0],color:color(output)}))
  layer.innerHTML=edges.map(()=>'<g></g>').join('')
  edges.forEach((edge,i)=>{
    const {input,output}=edge
    edge.el=layer.children[i]
    Object.assign(edge.el.dataset,{input,output})
  })
  const overlay=$('wire-focus')
  overlay.innerHTML='<g></g><g></g>'
  ;[focus,trail]=overlay.children
  selection=null
}

function place({button,key},x,y){
  const old=point(key)
  if(old&&x===old[0]&&y===old[1])return
  centers.set(key,[x,y])
  button.style.left=x+'px'
  button.style.top=y+'px'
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
  for(const p of sockets)place(p,p.x,p.y)
  shareGeometry(centers,artwork)
  draw()
}
export function movePorts(cards){
  for(const p of sockets){
    const card=cards.get(p.owner.dataset.id)
    p.button.classList.toggle('moving',p.owner.classList.contains('moving'))
    place(p,card.x+p.dx,card.y+p.dy)
  }
  draw()
}

function paint(hover){
  const {port,sel}=workspace
  const changed=!selection||selection.hover!==hover||selection.port!==port||selection.sel!==sel
  const lit=new Set(),active=[]
  let update=changed
  for(const [i,edge] of edges.entries()){
    const {input,output,id,color}=edge
    const highlight=!!((!port&&sel&&(sel===output||sel===id))||hover===output||hover===input||port===output||port===input)
    const start=point(output),end=point(input)
    if(edge.start!==start||edge.end!==end||edge.highlight!==highlight){
      const {d,bounds}=curve(start,end)
      const line='<g class="wire '+(highlight?'lit':'')+'" style="color:'+color+'"><path class="halo" d="'+d+'"/><path class="lead" d="'+d+'"/></g>'
      edge.el.innerHTML=maskedWire(i,start,end,bounds,line)
      edge.focus=highlight?maskedWire('focus-'+i,start,end,bounds,line):''
      Object.assign(edge,{start,end,highlight})
      if(highlight)update=true
    }
    if(highlight){
      lit.add(input);lit.add(output)
      active.push(edge.focus)
    }
  }
  if(update)focus.innerHTML=active.join('')
  if(!changed)return
  selection={port,sel,hover}
  $('wires').classList.toggle('focus-wires',lit.size>0)
  for(const {key,button} of sockets){
    button.classList.toggle('armed',key===port)
    button.classList.toggle('lit',lit.has(key)&&!button.classList.contains('unmatched'))
    button.setAttribute('aria-pressed',String(key===port))
  }
}
export function draw(ghost=null,hover=''){
  const {port}=workspace
  if(!ghost||selection?.hover!==hover||selection?.port!==port)paint(hover)
  if(!ghost||!port){
    if(trail.firstChild)trail.replaceChildren()
    return
  }
  const start=point(port)
  const {d,bounds}=port.includes('.')?curve(ghost,start):curve(start,ghost)
  trail.innerHTML=maskedWire('ghost',start,ghost,bounds,'<path class="ghost" d="'+d+'"/>',!!hover)
}
