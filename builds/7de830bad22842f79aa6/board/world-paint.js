import {mathText} from './math-text.js'
import {handles,port} from './wire-shape.js'
import {paintPulse} from './world-pulse.js'
import {taskLabelZoom} from './world-camera.js'
import {neighborViews} from './world-preview.js'

function palette(){
  const css=getComputedStyle(document.documentElement)
  const read=name=>css.getPropertyValue('--play-'+name).trim()
  const dark=document.documentElement.dataset.theme==='night'
  return {ink:read('ink'),panel:read('panel'),paper:read('paper'),mint:read('mint'),key:read('link'),
    blue:dark?read('blue'):'#b2d7e4',gold:read('gold'),onGold:read('on-gold'),
    haze:getComputedStyle(document.getElementById('atlas')).backgroundColor,
    fog:dark?'#929c9d':'#7c898c',gray:dark?'#a5afb2':'#606f74',dim:dark?'#232b2e':'#e0e4e2',
    bridge:dark?'#c5ade7':'#775699',font:read('font')}
}
function disc(ctx,point,r,fill){
  ctx.beginPath()
  ctx.arc(...point,r,0,Math.PI*2)
  ctx.fillStyle=fill;ctx.fill()
}
function trace(ctx,points){
  ctx.moveTo(...points[0])
  for(let i=1;i<points.length;i++)ctx.lineTo(...points[i])
}
function border(ctx,t){
  ctx.beginPath();trace(ctx,t.border);ctx.closePath()
}

function circuit(ctx,part,c,z,phone,muted){
  const {cards,wires}=part.diagram,locked=part.status==='locked'
  const line=locked?c.fog:muted?c.gray:c.ink
  ctx.globalAlpha=(locked?(muted?.6:z<.17?.79:.56):muted?.65:1)
  ctx.strokeStyle=line
  ctx.lineWidth=Math.max(locked?1.6:2,(z<.17?.94:.63)/z)
  for(const card of cards){
    const {x,y,w,h,id}=card,target=id[0]==='t',source=id[0]==='s'
    ctx.beginPath()
    ctx.roundRect(x-w/2,y-h/2,w,h,Math.min(h*.2,15))
    if(!locked){
      ctx.fillStyle=muted?c.dim:target?c.gold:source?c.panel:c.mint
      ctx.fill()
    }
    ctx.stroke()
    if(z<.18)continue
    if(locked||w*z<28||h*z<12)continue
    const size=Math.min(h*.42,18/z,22)
    const chars=card.chars??=[...mathText(card.label)]
    const length=Math.max(2,Math.floor(w*.79/size))
    const label=chars.length>length?chars.slice(0,length-1).join('')+'…':chars.join('')
    ctx.font='700 '+size+'px "QED Math",'+c.font
    ctx.fillStyle=muted?line:target?c.onGold:c.ink
    ctx.fillText(label,x,y,w*.84)
  }
  ctx.strokeStyle=locked||muted?line:c.key
  ctx.lineWidth=Math.max(locked?1.8:3,.61/z)
  ctx.beginPath()
  for(const edge of wires){
    const a=port(edge.from,-1,phone),b=port(edge.to,edge.port,phone)
    ctx.moveTo(...a)
    ctx.bezierCurveTo(...handles(...a,...b,phone),...b)
  }
  ctx.stroke()
  if(z>=.18){
    ctx.strokeStyle=line
    ctx.lineWidth=Math.max(locked?1.6:2,.63/z)
    for(const card of cards){
      const r=Math.min(card.h*.104,5)
      for(let i=card.id[0]==='t'?0:-1;i<card.inputs;i++){
        disc(ctx,port(card,i,phone),r,locked?c.dim:muted?c.gray:card.id[0]==='s'?c.blue:c.panel)
        ctx.stroke()
      }
    }
  }
  ctx.globalAlpha=1
}

// Use the same cut for the washed-out locked area, breathing and reveal.
// A later task in a partially finished region stays in the fog.
function clipOpen(ctx,t){
  const end=t.sections.findIndex(p=>p.status==='locked')
  if(end<=0)return
  const {left,top,right}=t.extent
  ctx.beginPath()
  ctx.rect(left-100,top-100,right-left+200,t.sections[end].extent.top-top+100)
  ctx.clip()
}

function paper(ctx,t,c,active,local){
  const locked=t.status==='locked',ready=!local&&t.status==='ready'
  ctx.save()
  if(ready)clipOpen(ctx,t)
  if(!active){
    border(ctx,t)
    ctx.globalAlpha=ready?.057:locked?.07:local?.11:.38
    ctx.fillStyle=ready?c.key:locked||local?c.fog:c.paper
    ctx.fill()
  }
  ctx.restore()
}

function serial(ctx,t,c,z,anchor){
  if(t.w*z<38||t.h*z<32)return
  const size=Math.min(40,Math.max(13,11/z)),active=t===anchor
  ctx.save()
  ctx.font='700 '+size+'px '+c.font
  ctx.textAlign='left'
  ctx.lineWidth=size*.32
  function label(part,left,y,width){
    const locked=part.status==='locked'
    const args=[part.number,left,y,width*.38]
    ctx.globalAlpha=1
    ctx.strokeStyle=locked?c.haze:c.paper
    ctx.strokeText(...args)
    ctx.globalAlpha=locked?t.frontier?.9:.68:anchor&&!active?.78:.94
    ctx.fillStyle=active||!anchor&&part.status==='ready'?c.key:locked?c.fog:c.gray
    ctx.fillText(...args)
  }
  if(anchor){
    // Use the circuit's own corner. The surrounding free space changes
    // owners when a gray preview becomes the active task.
    label(t,t.left+size*.6,t.top+size*1.06,t.w)
  }else if(t.sections.length>1&&z>=taskLabelZoom){
    for(const p of t.sections)label(p,p.left+size*.55,p.top+size,p.w)
  }else{
    const y=t.extent.top+size*1.06
    const {left,right}=t.strips.find(strip=>strip.bottom>y)
    const inset=Math.max(size*.86,Math.min(size*2.2,(t.left-left)*.65+size*.7))
    label(t,left+inset,y,right-left)
  }
  ctx.restore()
}

// Prefer the upper cut, and shorten to the number when the full title
// would cover a card or a socket. Work in pixels so small boards stay legible.
function localLabel(ctx,t,c,z,active,focus,cards){
  if(t.w*z<36||t.h*z<30)return
  const locked=t.status==='locked'
  const size=Math.min(13,Math.max(10,t.w*z/19)),h=size+7
  ctx.save()
  ctx.scale(1/z,1/z)
  ctx.font='700 '+size+'px '+c.font
  ctx.textAlign='left'
  const number=ctx.measureText(t.number).width
  // On short screens the first sockets can sit closer to the cut than
  // the height of the number. Let the tag straddle the edge in that case.
  const top=t.extent.top*z
  const first=Math.min(...t.diagram.cards.map(p=>p.y-p.h/2-18))*z
  const y=Math.max(top-h*.6,Math.min(first-h-1,Math.max(top+4,t.top*z-h-4)))
  let left=t.left*z+4,right=t.right*z-4
  if(active){
    // Use spare space in the cut for a title on a narrow phone.
    const bands=t.strips.filter(b=>b.top*z<y+h&&b.bottom*z>y)
    left=Math.max(...bands.map(b=>b.left))*z+5
    right=Math.min(...bands.map(b=>b.right))*z-5
  }
  for(const title of t.title&&(active||t.w*z>145)?[t.title,'']:['']){
    const w=number+(title?ctx.measureText(title).width+8:0)+12
    if(w>right-left)continue
    const mid=Math.max(left,Math.min(right-w,t.x*z-w/2))
    const positions=active?[mid,left,right-w]:[left,mid,right-w]
    const x=positions.find(x=>!cards.some(card=>
      (card.x+card.w/2+13)*z>x&&(card.x-card.w/2-13)*z<x+w&&
      (card.y+card.h/2+13)*z>y&&(card.y-card.h/2-18)*z<y+h))
    if(x==null)continue
    ctx.beginPath()
    ctx.roundRect(x,y,w,h,5)
    ctx.fillStyle=active||focus?c.key:locked?c.haze:c.paper
    ctx.fill()
    ctx.fillStyle=active||focus?c.paper:locked?c.fog:c.key
    ctx.fillText(t.number,x+6,y+h/2)
    if(title){
      if(!active&&!focus)ctx.fillStyle=c.ink
      ctx.fillText(title,x+14+number,y+h/2)
    }
    break
  }
  ctx.restore()
}

// The focused circuit owns exactly its hit area. A locked next step
// of the same level must stay dim even while the first step is selected.
function selection(ctx,part,c,z,hover){
  ctx.save()
  const locked=part.status==='locked'
  border(ctx,part)
  ctx.fillStyle=locked?c.dim:c.paper
  ctx.globalAlpha=hover?.54:1
  ctx.fill()
  ctx.strokeStyle=locked?c.gray:c.key
  ctx.lineWidth=(hover?1.6:2.4)/z
  ctx.stroke()
  ctx.restore()
}

// At world scale the final output is still identifiable by its double rim.
// It keeps the same neutral ink as other locked cards until it opens.
function destination(ctx,scene,c,z){
  const part=scene.root.sections.at(-1),goal=part.diagram.byId.get('t0')
  const pad=Math.max(7,3/z)
  ctx.save()
  ctx.strokeStyle=part.status==='locked'?c.gray:c.key
  ctx.globalAlpha=.82
  ctx.lineWidth=Math.max(2,1.35/z)
  for(const gap of [pad,pad*2]){
    const w=goal.w+gap*2,h=goal.h+gap*2
    ctx.beginPath()
    ctx.roundRect(goal.x-w/2,goal.y-h/2,w,h,Math.min(w/2,h/2,14+gap))
    ctx.stroke()
  }
  ctx.restore()
}

// Keep the editor's location visible when its number no longer fits.
function locator(ctx,part,c,z){
  if(z>=.13)return
  ctx.save()
  ctx.globalAlpha=Math.min(1,(.13-z)/.06)
  const point=[part.x,part.y]
  disc(ctx,point,7/z,c.paper)
  ctx.strokeStyle=c.key
  ctx.lineWidth=2/z
  ctx.stroke()
  disc(ctx,point,4/z,c.key)
  ctx.restore()
}

// A compound path follows the actual outside edges of the level regions.
// Shared edges cancel, including on steps and inlets between columns.
const paths=new WeakMap()
function regionPaths({tiles,seams,anchor},view,visible){
  // Dashing the entire atlas at close range is costly even outside the
  // canvas. Preserve the original dash phase by keeping each segment whole.
  if(view.detail||!anchor&&visible.length<tiles.length){
    const {x,y,dx,dy}=view,cuts=new Path2D()
    for(const line of seams){
      const [a,b]=line
      if(a[0]<=x+dx&&b[0]>=x-dx&&a[1]<=y+dy&&b[1]>=y-dy)trace(cuts,line)
    }
    if(view.detail)return {cuts}
    const area=new Path2D()
    for(const t of visible){trace(area,t.border);area.closePath()}
    return {cuts,area}
  }
  if(!paths.has(seams)){
    const cuts=new Path2D(),area=anchor?null:new Path2D()
    for(const points of seams)trace(cuts,points)
    if(area)for(const t of tiles){
      trace(area,t.border)
      area.closePath()
    }
    paths.set(seams,{cuts,area})
  }
  return paths.get(seams)
}

function drawCuts(ctx,path,c,z,local){
  const step=Math.max(8,3.6/z)
  ctx.save()
  ctx.setLineDash([step,step*.79])
  ctx.globalAlpha=local?.55:.46
  ctx.strokeStyle=c.gray
  ctx.lineWidth=Math.max(local?1.65:1.4,(local?1.32:.76)/z)
  ctx.stroke(path)
  ctx.restore()
}

// Route and compile a wire only once per arrangement. Skip entire branches
// outside the viewport before adding them to a single path per ink.
function ink(scene,w){
  if(w.ink)return w.ink
  const path=new Path2D(),pins=[]
  let left=Infinity,right=-Infinity,top=Infinity,bottom=-Infinity
  function add(points){
    trace(path,points)
    for(const [x,y] of points){
      left=Math.min(x,left);right=Math.max(x,right)
      top=Math.min(y,top);bottom=Math.max(y,bottom)
    }
  }
  add(scene.route(w))
  for(const fan of [w.start,w.end]){
    for(const {line,pin} of fan.arms){
      add(line)
      pins.push(pin)
    }
    if(fan.arms.length!==1||fan.shared)pins.push(fan.joint)
  }
  return w.ink={path,pins,left,right,top,bottom}
}

function lines(ctx,scene,links,c,view,strong=false,reveal=1,opacity=1){
  const {x,y,z,dx,dy}=view
  // The paper already covers exactly the occupied regions. Composite
  // leads onto it without clipping every stroke to the whole atlas.
  const mask=!scene.anchor&&!view.detail
  if(mask)ctx.globalCompositeOperation='source-atop'
  // A fine overview stroke keeps dense bundles distinct. Increase its
  // weight smoothly as individual sockets come into view.
  const weight=scene.anchor?1.32:Math.max(.9,Math.min(1.32,8*z))
  const batches=new Map()
  for(const w of links){
    const line=ink(scene,w)
    if(line.left>x+dx||line.right<x-dx||line.top>y+dy||line.bottom<y-dy)continue
    const locked=w.to.status==='locked'
    const group=strong&&!locked?4:w.from.status==='locked'?0:locked?1:w.to.status==='ready'?3:2
    // Long connections overlap many unrelated proofs. Keep their path
    // legible behind short leads and restore the full ink on selection.
    const distant=!strong&&!scene.anchor&&
      Math.hypot((w.to.x-w.from.x)/scene.width,(w.to.y-w.from.y)/scene.height)>.32
    const index=group*4+Number(w.solid)*2+Number(!distant)
    if(!batches.has(index))batches.set(index,{path:new Path2D(),pins:new Map(),entries:new Map()})
    const {path,pins,entries}=batches.get(index)
    path.addPath(line.path)
    if(z>.08)for(const p of line.pins)pins.set(p.join(','),p)
    if(!w.end.arms.length&&reveal&&z>=.18)entries.set(w.to,w.end.joint)
  }
  for(const [i,{path,pins,entries}] of [...batches].sort(([a],[b])=>a-b)){
    const solid=!!(i&2),rank=i>>2
    const stroke=rank<2?c.gray:solid?c.bridge:c.key
    const full=Math.max(strong?5:rank<2?2.6:3.6,(strong?2.25:rank<2?.68:weight)/z)
    const width=full*reveal+Math.min(.9/z,full)*(1-reveal)
    ctx.globalAlpha=[.26,.57,.72,.92,1][rank]*(.2+.8*reveal)*opacity*(i&1?1:.38)
    if(rank>1&&z>.085&&reveal){
      ctx.strokeStyle=c.paper;ctx.lineWidth=width+Math.max(2,1.3/z)*reveal;ctx.stroke(path)
    }
    const step=Math.max(10,4/z)
    ctx.setLineDash(solid?[]:[step*1.24,step*.76])
    ctx.strokeStyle=stroke;ctx.lineWidth=width;ctx.stroke(path)
    ctx.setLineDash([])
    for(const p of pins.values()){
      const radius=Math.max(5,1.9/z)*reveal+1.5/z*(1-reveal)
      if(reveal)disc(ctx,p,radius+Math.max(2,.75/z)*reveal,c.paper)
      disc(ctx,p,radius,stroke)
    }
    // An empty context has no premise to wire into. Mark the task entrance
    // explicitly so its endpoint is distinct from a local variable.
    for(const p of entries.values()){
      const radius=Math.max(10,5/z)*reveal
      disc(ctx,p,radius,stroke)
      ctx.save()
      ctx.translate(...p)
      if(!scene.phone)ctx.rotate(-Math.PI/2)
      ctx.scale(radius,radius)
      ctx.beginPath()
      trace(ctx,[[-.42,-.18],[0,.24],[.42,-.18]])
      ctx.strokeStyle=c.paper;ctx.lineWidth=.24;ctx.stroke()
      ctx.restore()
    }
  }
  if(mask)ctx.globalCompositeOperation='source-over'
  ctx.globalAlpha=1
}

function frame(ctx,view,width,height,scale){
  const {x,y,z}=view
  ctx.setTransform(scale,0,0,scale,0,0)
  ctx.clearRect(0,0,width,height)
  ctx.translate(width/2-x*z,height/2-y*z)
  ctx.scale(z,z)
  ctx.lineCap=ctx.lineJoin='round'
  ctx.textAlign='center';ctx.textBaseline='middle'
}

// Keep new routes traceable without bringing unrelated long-distance
// crossings into the detailed view. Hover isolates a particular lead.
function nearbyLines(ctx,scene,parts,middle,c,view){
  const seen=new Set(parts),{focus,hover}=middle
  const nearby=[],active=[],remote=[],pointed=[]
  for(const w of scene.links){
    const other=w.from===focus?w.to:w.to===focus?w.from:null
    if(other){
      if(other===hover&&other.status!=='locked')pointed.push(w)
      else (seen.has(other)?active:remote).push(w)
    }else if(seen.has(w.from)&&seen.has(w.to))nearby.push(w)
  }
  lines(ctx,scene,nearby,c,view,false,1,.27)
  selection(ctx,focus,c,view.z,false)
  if(hover&&hover!==focus)selection(ctx,hover,c,view.z,true)
  if(remote.length)lines(ctx,scene,remote,c,view,false,1,Math.min(.32,1/remote.length))
  lines(ctx,scene,active,c,view,false,1,pointed.length?.4:1)
  if(pointed.length)lines(ctx,scene,pointed,c,view,true)
}

function draw(ctx,scene,view,c,visible,accent,previews,middle,parts){
  const {z}=view,local=!!scene.anchor||!!middle
  const {cuts,area}=regionPaths(scene,view,visible)
  if(area){
    ctx.globalAlpha=.93
    ctx.fillStyle=c.paper
    ctx.fill(area)
    ctx.globalAlpha=1
  }
  for(const t of visible)paper(ctx,t,c,t.index===scene.anchor?.index,local)
  drawCuts(ctx,cuts,c,z,local)
  if(middle)nearbyLines(ctx,scene,parts,middle,c,view)
  else if(!local){
    const near=new Set(visible)
    const links=visible===scene.tiles?scene.links:scene.links.filter(w=>near.has(w.from.tile)&&near.has(w.to.tile))
    lines(ctx,scene,links,c,view,false,1,Math.min(.56,.18+z*5))
  }
  if(middle){
    for(const p of parts)if(!previews.has(p))circuit(ctx,p,c,z,scene.phone,true)
  }else for(const t of visible)if(t!==scene.anchor){
    for(const part of t.sections)if(!previews?.has(part))circuit(ctx,part,c,z,scene.phone,local)
  }
  if(accent.length)lines(ctx,scene,accent,c,view,true)
  if(!local)for(const t of visible)serial(ctx,t,c,z)
}

// Only the current circuit uses editable DOM. The static scene and the
// low-frequency breathing layer have independent redraw schedules.
export function worldPainter(canvas,light){
  const ctx=canvas.getContext('2d'),fx=light.getContext('2d')
  const bitmap=document.createElement('canvas')
  const neighbors=neighborViews()
  let cached,theme,c
  function paint(scene,view,accent=[],middle,current,mix){
    const width=canvas.clientWidth,height=canvas.clientHeight,scale=Math.min(devicePixelRatio,2,Math.sqrt(4e6/(width*height)))
    if(!width||!height)return
    for(const el of [canvas,light]){
      const w=Math.round(width*scale),h=Math.round(height*scale)
      if(el.width!==w||el.height!==h){el.width=w;el.height=h}
    }
    const nextTheme=document.documentElement.dataset.theme
    if(!c||theme!==nextTheme){
      c=palette();theme=nextTheme;cached=null
    }
    frame(ctx,view,width,height,scale)
    const {x,y,z}=view
    const blending=mix>0&&mix<1
    const camera={...view,dx:width/2/z+24,dy:height/2/z+24,detail:!!middle&&!blending}
    const visible=scene.visible(x,y,camera.dx,camera.dy)
    // A level can run across many screens. Mount only the sections
    // crossing the viewport, with a small margin for labels and ports.
    const parts=middle?visible.flatMap(t=>t.sections).filter(p=>
      Math.abs(p.x-x)<camera.dx+p.w/2+20/z&&Math.abs(p.y-y)<camera.dy+p.h/2+20/z):
      scene.anchor?visible.map(t=>t.sections[0]):[]
    const previews=neighbors(scene,parts,view,middle)
    const edge=Math.min(2560,Math.max(1536,1.5*Math.max(canvas.width,canvas.height)))
    const raster=scene.anchor?0:Math.min(.18,edge/Math.max(scene.width,scene.height))
    // Prepare the wide view before the camera starts moving. Building the
    // first full bitmap at the crossover would stall the last few frames.
    if(mix!=null||!middle&&z<=raster){
      if(cached!==scene.seams||bitmap.width!==Math.ceil(scene.width*raster)){
        bitmap.width=Math.ceil(scene.width*raster)
        bitmap.height=Math.ceil(scene.height*raster)
        const off=bitmap.getContext('2d')
        const fit={x:scene.width/2,y:scene.height/2,dx:scene.width/2,dy:scene.height/2,z:raster}
        frame(off,fit,bitmap.width,bitmap.height,1)
        draw(off,scene,fit,c,scene.tiles,[])
        cached=scene.seams
      }
    }
    if(!middle&&z<=raster){
      ctx.drawImage(bitmap,0,0,scene.width,scene.height)
      if(accent.length)lines(ctx,scene,accent,c,camera,true)
    }else if(blending)draw(ctx,scene,camera,c,visible,accent)
    else draw(ctx,scene,camera,c,visible,accent,previews,middle,parts)
    if(!scene.anchor&&!camera.detail){
      if(visible.includes(scene.root))destination(ctx,scene,c,z)
      if(visible.includes(current.tile))locator(ctx,current,c,z)
    }
    const ready=scene.anchor?[]:(middle?parts:visible).filter(t=>t.status==='ready'&&t!==middle?.focus)
    // Reveal the leads when a neighbor enters the usable window. Ordinary
    // scrolling within a long proof and slivers behind controls do not count.
    const labels=scene.anchor?visible.filter(t=>t===scene.anchor||
      (t.right-x)*z>=50-width/2&&(t.left-x)*z<=width/2-50&&
      (t.bottom-y)*z>=scene.frame.top+50-height/2&&(t.top-y)*z<=scene.frame.bottom-50-height/2):[]
    const cards=middle&&parts.flatMap(p=>p.diagram.cards)
    // A widely used proof can have a hundred exits. Only reveal the
    // ones that reach a neighboring board in the workbench viewport.
    const ends=scene.expanded&&new Set(visible.map(t=>t.sections[0]))
    const other=w=>w.from===scene.center?w.to:w.from
    const leads=ends?scene.links.filter(w=>ends.has(other(w))):scene.links
    function glow(phase,reveal){
      frame(fx,view,width,height,scale)
      if(blending)draw(fx,scene,{...camera,detail:true},c,visible,[],previews,middle,parts)
      if(scene.anchor){
        const opacity=7/Math.max(7,leads.length)
        lines(fx,scene,leads,c,camera,false,reveal,opacity)
        for(const t of labels)serial(fx,t,c,z,scene.anchor)
      }
      for(const t of ready){
        fx.save()
        if(!middle)clipOpen(fx,t)
        border(fx,t)
        fx.globalAlpha=middle ? .012+.048*phase : .018+.095*phase
        fx.fillStyle=c.key;fx.fill()
        fx.strokeStyle=c.key
        fx.lineWidth=(.86+phase*(middle ? .68 : 1.2))/z
        const dash=Math.max(8,3.6/z)
        fx.setLineDash([dash,dash*.79])
        fx.globalAlpha=.35+.45*phase;fx.stroke()
        fx.restore()
      }
      fx.globalAlpha=1
      if(middle){
        if(middle.pulse)paintPulse(fx,scene,middle.pulse,z,c)
        for(const p of parts)localLabel(fx,p,c,z,p===middle.focus,p===middle.hover&&p.status!=='locked',cards)
      }
    }
    return {glow,breathing:!blending&&!!ready.length,exploring:labels.some(t=>t!==scene.anchor)}
  }
  return paint
}
