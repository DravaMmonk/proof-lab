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
function drawTile(ctx,map,tile,color,z,muted,covered){
  const {cards,wires}=map.diagram(tile)
  const locked=covered||tile.status==='locked',gray=locked||muted
  const line=locked?color.fog:muted?color.gray:color.ink
  const small=z<.34
  ctx.strokeStyle=gray?line:color.key
  ctx.lineWidth=Math.max(locked?1.7:2.6,.85/z)
  if(locked)ctx.globalAlpha=(tile.frontier||tile.root||covered)?.8:small?.72:.41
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
    if(card.portal){
      const radius=Math.min(h*.45,Math.max(4.4/z,r*1.5))
      ctx.strokeStyle=color.tunnel
      ctx.lineWidth=Math.max(1.7,1.35/z)
      disc(ctx,x+w*.39,y-h*.46,radius,color.panel)
      disc(ctx,x+w*.39,y-h*.46,radius*.32,color.tunnel)
      ctx.lineWidth=Math.max(2,.74/z)
      ctx.strokeStyle=line
    }
    if(w*z<16||h*z<8)continue
    const size=Math.round(Math.min(h*.64,15/z))
    const chars=card.chars??=[...mathText(card.label)]
    if(w*z<26&&chars.length>3)continue
    const label=card.short??=chars.length>6?chars.slice(0,5).join('')+'…':chars.join('')
    ctx.font='700 '+size+'px "QED Math",'+color.font
    ctx.fillStyle=target?color.onGold:color.ink
    ctx.fillText(label,x,y,w*.79)
  }
  ctx.globalAlpha=1
  if(!muted&&(!locked||tile.root)&&!small){
    const size=Math.round(Math.min(28,14/z))
    ctx.fillStyle=locked?color.gray:tile.status==='done'?color.key:color.ink
    ctx.font='750 '+size+'px '+color.font
    const number=tile.number+(tile.parts>1?'·'+(tile.step+1):'')
    const marker=tile.landmark?'⚑ ':tile.origin?'↻ ':tile.paired?'◇ ':tile.status==='done'?'✓ ':''
    const room=tile.w-48,header=marker+(tile.root?'':number+' ')
    const name=tile.root?'黎曼猜想':tile.name
    const budget=Math.max(3,Math.floor(room/size-header.length*.58))
    const short=name.length>budget?name.slice(0,budget-1)+'…':name
    const args=[header+short,tile.x,tile.y-tile.h/2+14,room]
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
  if(gray&&!a.frontier&&a.status==='locked')return
  const x=b.x-a.x,y=b.y-a.y
  const reach=Math.max(Math.abs(x)/a.w,Math.abs(y)/a.h)
  const start=.31/reach,end=1-.31/Math.max(Math.abs(x)/b.w,Math.abs(y)/b.h)
  const u=a.x+x*start,v=a.y+y*start,s=a.x+x*end,t=a.y+y*end
  ctx.strokeStyle=gray?color.fog:color.key
  ctx.globalAlpha=gray?.32:.82
  ctx.lineWidth=Math.max(2.2,.85/z)
  ctx.setLineDash([2/z,5/z])
  const vertical=Math.abs(y)>Math.abs(x)
  const reverse=(vertical?y:x)<0
  connect(ctx,reverse?[s,t]:[u,v],reverse?[u,v]:[s,t],vertical)
  ctx.setLineDash([])
  ctx.globalAlpha=1
}
// A short pulse follows each exit once. Long-distance exits leave the field
// in the direction of the matching sign without crossing the whole atlas.
function pulse(ctx,map,tile,color,z,wave){
  const {from,progress:p}=wave
  const out=map.diagram(from).byId.get('t0')
  const input=map.diagram(tile).cards[0]
  const clip=Math.min(1,1.45/map.distance(tile,from))
  const dx=(input.x-out.x)*clip,dy=(input.y-out.y)*clip
  const t=Math.min(1,p/.64)
  ctx.save()
  ctx.globalAlpha=Math.min(1,(1-p)*3)
  ctx.strokeStyle=color.key
  ctx.lineWidth=1.8/z
  ctx.setLineDash([2/z,5/z])
  ctx.beginPath()
  ctx.moveTo(out.x,out.y)
  ctx.lineTo(out.x+dx*t,out.y+dy*t)
  ctx.stroke()
  ctx.setLineDash([])
  disc(ctx,out.x+dx*t,out.y+dy*t,4/z,color.gold)
  ctx.restore()
}
function layer(ctx,map,list,color,z,active,wave){
  ctx.textAlign='center'
  ctx.textBaseline='middle'
  ctx.lineCap='round'
  if(!active){
    // Fade the gray paper around each discovery, without framing each task.
    for(const tile of list){
      if(tile.status==='locked')continue
      const {x,y,w,h}=tile
      ctx.save()
      if(wave?.targets.has(tile))ctx.globalAlpha=Math.min(1,Math.max(0,(wave.progress-.27)*1.9))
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
    for(const tile of list){
      if(wave?.targets.has(tile)&&wave.progress<.54)continue
      for(const p of tile.paths)trail(ctx,p,tile,color,z)
    }
    ctx.strokeStyle=color.tunnel
    ctx.globalAlpha=.42
    ctx.lineWidth=Math.max(1.8,.8/z)
    for(const tile of list)for(const edge of tile.inputs){
      if(Math.abs(edge.from.x-tile.x)<=map.w*1.5&&Math.abs(edge.from.y-tile.y)<=map.h*1.5)bridge(ctx,map,edge)
    }
    ctx.globalAlpha=1
  }
  for(const t of list)if(t!==active)drawTile(ctx,map,t,color,z,!!active,wave?.targets.has(t)&&wave.progress<.54)
  if(wave)for(const t of wave.targets)pulse(ctx,map,t,color,z,wave)
}

// Keep the destination and discovered landmarks readable even when the full
// map fits in a phone screen. The underlying circuits remain in the bitmap.
function waypoints(ctx,map,color,z){
  ctx.save()
  ctx.lineWidth=1.35/z
  for(const t of map.tiles){
    if(t.status!=='done'||!t.landmark||t.root)continue
    ctx.strokeStyle=color.key
    disc(ctx,t.x,t.y,Math.min(t.w*.16,4/z),color.gold)
  }
  const {x,y,status}=map.root
  ctx.textAlign='center'
  ctx.textBaseline='middle'
  ctx.fillStyle=status==='locked'?color.gray:color.key
  ctx.strokeStyle=color.paper
  ctx.lineWidth=4/z
  ctx.font='800 '+(map.phone?12:14)/z+'px '+color.font
  ctx.strokeText('黎曼猜想',x,y-18/z)
  ctx.fillText('黎曼猜想',x,y-18/z)
  ctx.restore()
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
  let lastTheme,color,cache,underlay
  function overview(map){
    if(cache?.map===map)return cache
    const scale=Math.min(2400/map.width,2400/map.height)
    const image=document.createElement('canvas')
    map.discover()
    image.width=Math.ceil(map.width*scale)
    image.height=Math.ceil(map.height*scale)
    const buffer=image.getContext('2d')
    buffer.scale(scale,scale)
    // Keep a subpixel stroke at the smallest zoom instead of scaling the
    // thin full-resolution outlines all the way down to a hairline.
    layer(buffer,map,map.tiles,color,Math.min(.16,scale))
    cache={map,image,scale}
    return cache
  }
  return (map,view,active,selected,trace,wave)=>{
    const theme=document.documentElement.dataset.theme
    if(cache&&cache.map!==map)cache=null
    if(theme!==lastTheme){
      lastTheme=theme
      color=palette()
      cache=underlay=null
    }
    const {x,y,z}=view,w=canvas.clientWidth,h=canvas.clientHeight
    const dpr=Math.min(devicePixelRatio,2,Math.sqrt(4e6/(w*h)))
    if(!w||!h)return
    // An edit inside the workbench changes only the foreground. Its muted
    // neighbors can stay put until the fitted board or viewport moves.
    if(active&&underlay?.active===active&&underlay.w===w&&underlay.h===h&&
      underlay.x===x&&underlay.y===y&&underlay.z===z&&underlay.dpr===dpr)return
    underlay=active&&{active,x,y,z,w,h,dpr}
    if(canvas.width!==Math.round(w*dpr))canvas.width=Math.round(w*dpr)
    if(canvas.height!==Math.round(h*dpr))canvas.height=Math.round(h*dpr)
    ctx.resetTransform()
    ctx.clearRect(0,0,canvas.width,canvas.height)
    ctx.setTransform(z*dpr,0,0,z*dpr,(w/2-x*z)*dpr,(h/2-y*z)*dpr)
    if(!active&&z<.34){
      const {image,scale}=overview(map)
      ctx.drawImage(image,0,0,image.width/scale,image.height/scale)
      waypoints(ctx,map,color,z)
    }else{
      const pad=active?0:.34
      const list=map.visible(x,y,w/(2*z)+map.w*pad,h/(2*z)+map.h*pad)
      layer(ctx,map,list,color,z,active,wave)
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
