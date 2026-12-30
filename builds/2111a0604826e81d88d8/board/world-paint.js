import {mathText} from './math-text.js'

// Only the current workbench needs editable DOM. The surrounding world and
// overview share a clipped canvas, with one bounded bitmap for distant views.
function palette(){
  const css=getComputedStyle(document.documentElement)
  const read=name=>css.getPropertyValue('--play-'+name).trim()
  const dark=document.documentElement.dataset.theme==='night'
  return {ink:read('ink'),panel:read('panel'),paper:read('paper'),mint:read('mint'),key:read('link'),
    blue:dark?read('blue'):'#a3cede',gold:read('gold'),onGold:read('on-gold'),
    fog:dark?'#788183':'#7a8285',gray:dark?'#a3a6a8':'#676f73',dim:dark?'#222425':'#e3e5e4',
    tunnel:dark?'#c5ade7':'#8367a5',font:read('font')}
}

function port(card,i,phone){
  const side=i<0?1:-1
  const k=i<0?0:(i+1)/(card.inputs+1)-.5
  return phone?[card.x+card.w*k,card.y+side*card.h/2]:[card.x+side*card.w/2,card.y+card.h*k]
}
function connect(ctx,[x,y],[u,v],phone){
  const dx=phone?0:Math.abs(u-x)*.49,dy=phone?Math.abs(v-y)*.49:0
  ctx.beginPath()
  ctx.moveTo(x,y)
  ctx.bezierCurveTo(x+dx,y+dy,u-dx,v-dy,u,v)
  ctx.stroke()
}
function disc(ctx,x,y,r,fill){
  ctx.beginPath()
  ctx.arc(x,y,r,0,Math.PI*2)
  if(fill){ctx.fillStyle=fill;ctx.fill()}
  ctx.stroke()
}
function drawTile(ctx,map,tile,color,z,muted){
  const {cards,wires}=map.diagram(tile)
  const locked=tile.status==='locked',gray=locked||muted
  const line=locked?color.fog:muted?color.gray:color.ink
  const small=z<.36
  ctx.strokeStyle=gray?line:color.key
  ctx.lineWidth=Math.max(locked?1.7:2.6,.85/z)
  if(locked)ctx.globalAlpha=.64
  for(const edge of wires)connect(ctx,port(edge.from,-1,map.phone),port(edge.to,edge.port,map.phone),map.phone)
  ctx.strokeStyle=line
  ctx.lineWidth=Math.max(locked?1.45:2,.74/z)
  for(const card of cards){
    const {x,y,w,h,id,inputs}=card
    const target=id[0]==='t',source=id[0]==='s'
    const fill=target?color.gold:source?color.panel:color.mint
    ctx.beginPath()
    ctx.roundRect(x-w/2,y-h/2,w,h,h*.2)
    if(!locked){ctx.fillStyle=muted?color.dim:fill;ctx.fill()}
    ctx.stroke()
    if(small)continue
    const r=Math.min(h*.104,5)
    for(let i=target?0:-1;i<inputs;i++){
      const [u,v]=port(card,i,map.phone)
      disc(ctx,u,v,r,locked?null:muted?color.gray:source?color.blue:color.panel)
    }
    if(gray)continue
    if(card.origins.length||target&&tile.uses.length){
      ctx.strokeStyle=color.tunnel
      disc(ctx,x+w*.39,y-h*.46,r*1.4,color.panel)
      disc(ctx,x+w*.39,y-h*.46,r*.52,color.tunnel)
      ctx.strokeStyle=line
    }
    if(w*z<24||h*z<11)continue
    const size=Math.min(h*.49,16/z)
    const chars=card.chars??=[...mathText(card.label)]
    const label=chars.length>6?chars.slice(0,5).join('')+'…':chars.join('')
    ctx.font='700 '+size+'px "QED Math",'+color.font
    ctx.fillStyle=target?color.onGold:color.ink
    ctx.fillText(label,x,y,w*.79)
  }
  ctx.globalAlpha=1
  if(!muted&&(!locked||tile.root)&&!small){
    const size=Math.min(22,14/z)
    ctx.fillStyle=locked?color.gray:tile.status==='done'?color.key:color.ink
    ctx.font='750 '+size+'px '+color.font
    const name=tile.root?'黎曼猜想':tile.number+'  '+tile.name+(tile.parts>1?' · '+(tile.step+1):'')
    const args=[(tile.status==='done'?'✓  ':'')+name,tile.x,tile.y-tile.h/2+16,tile.w-66]
    if(!locked){
      ctx.lineWidth=4/z
      ctx.strokeStyle=color.paper
      ctx.strokeText(...args)
    }
    ctx.fillText(...args)
  }
}
function bridge(ctx,map,edge){
  const goal=map.diagram(edge.from).byId.get(edge.goal)
  connect(ctx,[goal.x,goal.y],[edge.card.x,edge.card.y],map.phone)
}
function trail(ctx,a,b,color,z){
  const gray=a.status!=='done'||b.status==='locked'
  const x=b.x-a.x,y=b.y-a.y
  const reach=Math.max(Math.abs(x)/a.w,Math.abs(y)/a.h)
  const start=.4/reach,end=1-.4/Math.max(Math.abs(x)/b.w,Math.abs(y)/b.h)
  const u=a.x+x*start,v=a.y+y*start,s=a.x+x*end,t=a.y+y*end
  ctx.strokeStyle=gray?color.fog:color.key
  ctx.globalAlpha=gray?.42:.82
  ctx.lineWidth=Math.max(2.2,.85/z)
  ctx.setLineDash([2/z,5/z])
  const vertical=Math.abs(y)>Math.abs(x)
  const reverse=(vertical?y:x)<0
  connect(ctx,reverse?[s,t]:[u,v],reverse?[u,v]:[s,t],vertical)
  ctx.setLineDash([])
  ctx.globalAlpha=1
}
function layer(ctx,map,list,color,z,active){
  ctx.textAlign='center'
  ctx.textBaseline='middle'
  ctx.lineCap='round'
  if(!active){
    // Fade the gray paper around each discovery, without framing each task.
    for(const tile of list){
      if(tile.status==='locked')continue
      const {x,y,w,h}=tile
      ctx.save()
      ctx.translate(x,y)
      ctx.scale(w,h)
      const light=ctx.createRadialGradient(0,0,.52,0,0,.82)
      ctx.fillStyle=color.paper
      light.addColorStop(0,color.paper)
      light.addColorStop(1,ctx.fillStyle+'00')
      ctx.fillStyle=light
      ctx.fillRect(-.82,-.82,1.64,1.64)
      ctx.restore()
    }
    for(const tile of list)for(const p of tile.paths)trail(ctx,p,tile,color,z)
    ctx.strokeStyle=color.tunnel
    ctx.globalAlpha=.42
    ctx.lineWidth=Math.max(1.8,.8/z)
    for(const tile of list)for(const edge of tile.inputs){
      if(Math.abs(edge.from.x-tile.x)<=map.w*1.5&&Math.abs(edge.from.y-tile.y)<=map.h*1.5)bridge(ctx,map,edge)
    }
    ctx.globalAlpha=1
  }
  for(const t of list)if(t!==active)drawTile(ctx,map,t,color,z,!!active)
}
function mark(ctx,tile,color,z){
  const {x,y,w,h}=tile
  const dx=w*.48,dy=h*.47,len=Math.min(w*.075,18/z)
  ctx.strokeStyle=tile.status==='locked'?color.gray:color.key
  ctx.lineWidth=Math.max(2.6/z,1.8)
  ctx.lineCap='round'
  ctx.beginPath()
  for(const u of [-1,1])for(const v of [-1,1]){
    ctx.moveTo(x+u*(dx-len),y+v*dy)
    ctx.lineTo(x+u*dx,y+v*dy)
    ctx.lineTo(x+u*dx,y+v*(dy-len))
  }
  ctx.stroke()
}

export function worldPainter(canvas){
  const ctx=canvas.getContext('2d')
  let lastTheme,color,cache
  function overview(map){
    if(cache?.map===map)return cache
    const scale=Math.min(2400/map.width,2400/map.height)
    const image=document.createElement('canvas')
    map.discover()
    image.width=Math.ceil(map.width*scale)
    image.height=Math.ceil(map.height*scale)
    const buffer=image.getContext('2d')
    buffer.scale(scale,scale)
    layer(buffer,map,map.tiles,color,scale)
    cache={map,image,scale}
    return cache
  }
  return (map,view,active,selected,trace)=>{
    const theme=document.documentElement.dataset.theme
    if(cache&&cache.map!==map)cache=null
    if(theme!==lastTheme){
      lastTheme=theme
      color=palette()
      cache=null
    }
    const {x,y,z}=view,w=canvas.clientWidth,h=canvas.clientHeight
    const dpr=Math.min(devicePixelRatio,2,Math.sqrt(4e6/(w*h)))
    if(!w||!h)return
    if(canvas.width!==Math.round(w*dpr))canvas.width=Math.round(w*dpr)
    if(canvas.height!==Math.round(h*dpr))canvas.height=Math.round(h*dpr)
    ctx.resetTransform()
    ctx.clearRect(0,0,canvas.width,canvas.height)
    ctx.setTransform(z*dpr,0,0,z*dpr,(w/2-x*z)*dpr,(h/2-y*z)*dpr)
    if(!active&&z<.34){
      const {image,scale}=overview(map)
      ctx.drawImage(image,0,0,image.width/scale,image.height/scale)
    }else{
      const list=map.visible(x,y,w/(2*z)+(active?0:map.w),h/(2*z)+(active?0:map.h))
      layer(ctx,map,list,color,z,active)
    }
    if(trace){
      ctx.strokeStyle=color.tunnel
      ctx.lineWidth=3/z
      ctx.setLineDash([8/z,5/z])
      bridge(ctx,map,trace)
      ctx.setLineDash([])
    }
    if(selected)mark(ctx,selected,color,z)
  }
}
