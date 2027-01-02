import {mathText} from './math-text.js'
import {diagramWires,port} from './wire-shape.js'
import {paintPulse} from './world-pulse.js'
import {traceRoute} from './world-wires.js'
import {neighborViews} from './world-preview.js'

function palette(){
  const css=getComputedStyle(document.documentElement)
  const read=name=>css.getPropertyValue('--play-'+name).trim()
  const dark=document.documentElement.dataset.theme==='night'
  return {ink:read('ink'),panel:read('panel'),paper:read('paper'),mint:read('mint'),key:read('link'),
    blue:dark?read('blue'):'#b2d7e4',gold:read('gold'),onGold:read('on-gold'),arrow:read(dark?'paper':'gold'),
    haze:getComputedStyle(document.getElementById('atlas')).backgroundColor,
    fog:dark?'#929c9d':'#7c898c',gray:dark?'#a5afb2':'#606f74',dim:dark?'#232b2e':'#e0e4e2',
    bridge:dark?'#c5ade7':'#775699',trail:dark?read('gold'):'#b97213',font:read('font')}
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
  // Let the routes read first at overview scale. Zooming in brings
  // back the actual circuit without mounting each individual face.
  const detail=muted?1:Math.max(.19,Math.min(1,(z-.045)*8))
  ctx.globalAlpha=(locked?(muted?.6:.56):muted?.65:1)*detail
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
  if(wires.length){
    const ink=part.diagram.ink??=new Path2D(diagramWires(part.diagram,phone).paths.map(p=>p.d).join(' '))
    ctx.save()
    ctx.strokeStyle=locked||muted?line:c.key
    ctx.lineWidth=Math.max(locked?1.8:3,.61/z)
    ctx.stroke(ink)
    ctx.restore()
  }
  if(z>=.18){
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

const mapNumber=t=>t.number+(t.starred?' ★':'')

function paper(ctx,t,c,active,local){
  const locked=t.status==='locked',ready=t.status==='ready'
  ctx.save()
  if(!active){
    border(ctx,t)
    ctx.globalAlpha=ready?.84:locked?.07:local?.11:.38
    ctx.fillStyle=ready?c.mint:locked||local?c.fog:c.paper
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
    const args=[anchor?part.number:mapNumber(part),left,y,width*.38]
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
  }else{
    const y=t.extent.top+size*1.06
    const {left,right}=t.strips.find(strip=>strip.bottom>y)
    const inset=Math.max(size*.86,Math.min(size*2.2,(t.left-left)*.65+size*.7))
    label(t,left+inset,y,right-left)
  }
  ctx.restore()
}

// Plan labels once per camera position. A short phone may leave no room
// above a circuit, or put that space behind the toolbar. Try both ends,
// reserving the cards, ports, door knots and higher priority labels.
function localLabels(ctx,tiles,parts,c,view,middle){
  const {z}=view,occupied=[],tags=[]
  const {focus,hover}=middle
  const exits=focus.exits.filter(w=>w.to.status==='ready').map(w=>w.to)
  for(const box of [middle.tools,middle.hint])if(box){
    const x=view.x*z-middle.width/2,y=view.y*z-middle.height/2
    occupied.push([x+box.left-3,y+box.top-3,x+box.right+3,y+box.bottom+6])
  }
  for(const p of parts){
    for(const {x,y,w,h} of p.diagram.cards)
      occupied.push([(x-w/2-13)*z,(y-h/2-18)*z,(x+w/2+13)*z,(y+h/2+13)*z])
  }
  for(const t of tiles)for(const {knot:[x,y]} of t.entries){
    const r=Math.max(8,14*z)
    occupied.push([x*z-r,y*z-r,x*z+r,y*z+r])
  }
  const priority=t=>t===focus?0:t===hover||exits.includes(t)?1:t.status==='ready'?2:t.status==='done'?3:4
  ctx.save()
  for(const t of tiles.slice().sort((a,b)=>priority(a)-priority(b))){
    const important=priority(t)<=2
    if(!important&&(t.w*z<36||t.h*z<30))continue
    const active=t===focus,locked=t.status==='locked'
    const compact=t.w*z<76,pad=compact?2:4
    const size=Math.min(13,Math.max(10,t.w*z/19)),h=size+(compact?2:7)
    ctx.font='700 '+size+'px '+c.font
    const label=mapNumber(t),number=ctx.measureText(label).width
    const top=t.extent.top*z,bottom=t.extent.bottom*z
    const first=Math.min(...t.sections[0].diagram.cards.map(p=>p.y-p.h/2-18))*z
    const upper=Math.max(top-h*.6,Math.min(first-h-1,Math.max(top+4,t.top*z-h-4)))
    const last=Math.max(...t.sections.at(-1).diagram.cards.map(p=>p.y+p.h/2+13))*z
    // A measured phone board can fill its own frame. The shared
    // outline often still has a clear strip below its last socket.
    const lower=Math.min(bottom-h*.65,Math.max(last+1,t.bottom*z-h-3))
    // Keep route information on the level's one label, with a compact
    // fallback when a tall proof leaves only a narrow column.
    const branch=exits.length>1&&exits.includes(t)&&(t.optional?'支线':'主线')
    const titles=branch?[branch+' · '+t.title,branch,'']:t.title&&(active||t.w*z>145)?[t.title,'']:['']
    // A long level can have both ends off screen. The clear space
    // between boards is still part of its single label and hit area.
    function* rows(){
      yield upper
      for(const p of t.sections.slice(1))yield p.extent.top*z-h/2
      yield lower
      if(!important)return
      // At a fork, also try the spaces immediately above and below
      // each obstruction. Even a small ledge can hold a short number.
      yield top+3
      yield bottom-h-3
      for(const [l,a,r,b] of occupied){
        if(r<t.extent.left*z||l>t.extent.right*z)continue
        if(b>=top&&b+h<=bottom)yield b
        if(a<=bottom&&a-h>=top)yield a-h
      }
    }
    position:for(const y of rows()){
      if(Math.abs(y+h/2-view.y*z)>(middle.height-h)/2)continue
      const bands=t.strips.filter(b=>b.top*z<y+h&&b.bottom*z>y)
      if(!bands.length)continue
      const left=Math.max(view.x*z-middle.width/2,...bands.map(b=>b.left*z))+pad-1
      const right=Math.min(view.x*z+middle.width/2,...bands.map(b=>b.right*z))-pad+1
      for(const title of titles){
        const w=number+(title?ctx.measureText(title).width+(compact?10:20):2*pad)
        if(w>right-left)continue
        const mid=Math.max(left,Math.min(right-w,t.x*z-w/2))
        const positions=active?[mid,left,right-w]:[left,mid,right-w]
        const x=positions.find(x=>!occupied.some(([l,a,r,b])=>r>x&&l<x+w&&b>y&&a<y+h))
        if(x==null)continue
        occupied.push([x-2,y-2,x+w+2,y+h+2])
        tags.push({x,y,w,h,label,title,number,compact,font:ctx.font,accent:!locked&&(active||t===hover||t.status==='ready'),locked})
        break position
      }
    }
  }
  ctx.restore()
  return tags
}

function paintLabels(ctx,tags,c,z){
  ctx.save()
  ctx.scale(1/z,1/z)
  ctx.textAlign='left'
  for(const {x,y,w,h,label,title,number,compact,font,accent,locked} of tags){
    ctx.font=font
    ctx.beginPath()
    ctx.roundRect(x,y,w,h,5)
    ctx.fillStyle=accent?c.key:locked?c.haze:c.paper
    ctx.fill()
    ctx.fillStyle=accent?c.paper:locked?c.fog:c.key
    ctx.fillText(label,x+(title?compact?3:6:(w-number)/2),y+h/2)
    if(title){
      if(!accent)ctx.fillStyle=c.ink
      ctx.fillText(title,x+(compact?7:14)+number,y+h/2)
    }
  }
  ctx.restore()
}

function selection(ctx,tile,c,z,hover){
  ctx.save()
  const locked=tile.status==='locked'
  border(ctx,tile)
  ctx.fillStyle=locked?c.dim:tile.status==='ready'?c.mint:c.paper
  ctx.globalAlpha=hover?.54:1
  ctx.fill()
  ctx.strokeStyle=locked?c.gray:c.key
  ctx.lineWidth=(hover?1.6:2.4)/z
  ctx.stroke()
  ctx.restore()
}

// Milestones belong to levels. Draw them after the atlas bitmap so their
// labels stay legible even on a narrow phone. Give the center first choice
// of space, keeping every other name clear of the pins and the locator.
function milestones(ctx,scene,visible,current,c,view){
  const {z}=view
  const pins=visible.filter(t=>t.landmark).sort((a,b)=>+(b===scene.root)-+(a===scene.root))
  const taken=[current,...pins].map(t=>[t.x*z,t.y*z,10,10])
  ctx.save()
  ctx.scale(1/z,1/z)
  ctx.globalAlpha=Math.min(1,(.16-z)/.055)
  for(const t of pins){
    const final=t===scene.root,x=t.x*z,y=t.y*z,r=final?7:5
    const color=t.status==='locked'?c.gray:c.key
    ctx.lineWidth=1.5
    ctx.strokeStyle=color
    if(current!==t){
      disc(ctx,[x,y],r+2,c.paper)
      ctx.stroke()
      ctx.beginPath()
      trace(ctx,[[x,y-r],[x+r,y],[x,y+r],[x-r,y]])
      ctx.closePath()
      ctx.fillStyle=final?c.gold:color
      ctx.fill()
      if(final)ctx.stroke()
    }
    ctx.font='700 '+(final?13:11)+'px '+c.font
    const w=Math.ceil(ctx.measureText(t.landmark).width)+10,h=final?21:18
    const dy=h/2+11,dx=w/2+13
    // On a very short screen a pair of targets may be closer together
    // than their names. Keep the pin next to its title in every position.
    const offsets=[[0,-dy],[0,dy],[-dx,0],[dx,0],[-w/3,-dy],[w/3,-dy],[-w/3,dy],[w/3,dy]]
    const label=offsets.map(([a,b])=>[x+a,y+b]).find(([u,v])=>
      Math.abs(u-view.x*z)+w/2+4<=(view.dx-24)*z&&Math.abs(v-view.y*z)+h/2+4<=(view.dy-24)*z&&
      taken.every(([tx,ty,b,d])=>Math.abs(u-tx)>b+w/2+2||Math.abs(v-ty)>=d+h/2+1))
    if(!label)continue
    const [u,v]=label
    taken.push([u,v,w/2,h/2])
    ctx.beginPath()
    ctx.roundRect(u-w/2,v-h/2,w,h,5)
    ctx.fillStyle=final?c.gold:c.paper
    ctx.fill()
    ctx.lineWidth=1
    ctx.stroke()
    ctx.fillStyle=final?c.onGold:color
    ctx.fillText(t.landmark,u,v)
  }
  ctx.restore()
}

// At reading scale keep a double rim around the actual final output.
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
function locator(ctx,tile,c,z){
  if(z>=.13)return
  ctx.save()
  ctx.globalAlpha=Math.min(1,(.13-z)/.06)
  const point=[tile.x,tile.y]
  disc(ctx,point,7/z,c.paper)
  ctx.strokeStyle=c.key
  ctx.lineWidth=2/z
  ctx.stroke()
  disc(ctx,point,4/z,tile.status==='ready'?c.trail:c.key)
  ctx.restore()
}

// Keep a solid, visible rim even at the dimmest point of the animation
// and with reduced motion. The overview keeps the paths and pins on top.
function highlight(ctx,ready,c,z,phase){
  const local=phase!=null
  ctx.save()
  for(const t of ready){
    border(ctx,t)
    ctx.globalAlpha=local?.035+.055*phase:.07
    ctx.fillStyle=c.key;ctx.fill()
    ctx.strokeStyle=c.key
    ctx.lineWidth=(local?5+phase*3:5)/z
    ctx.globalAlpha=local?.11+.12*phase:.14;ctx.stroke()
    ctx.lineWidth=(local?2.2+phase*.65:1.65)/z
    ctx.globalAlpha=local?.82+.18*phase:.87;ctx.stroke()
  }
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
  ctx.globalAlpha=local?.55:Math.min(.46,.13+z*2)
  ctx.strokeStyle=c.gray
  ctx.lineWidth=Math.max(local?1.65:1.4,(local?1.32:.76)/z)
  ctx.stroke(path)
  ctx.restore()
}

// Draw the network separately from the atlas bitmap so the fine strokes
// survive downsampling. A repack or a change of progress replaces routes.
const networks=new WeakMap()
function network(ctx,scene,c,z,selected){
  let groups=networks.get(scene.routes)
  if(!groups){
    groups={locked:new Path2D(),done:new Path2D(),ready:new Path2D()}
    for(const route of scene.routes)traceRoute(groups[route.to.status],route)
    networks.set(scene.routes,groups)
  }
  ctx.save()
  const strength=Math.max(.28,Math.min(1,(.17-z)/.092))
  function stroke(path,color,width,opacity){
    ctx.strokeStyle=color
    ctx.lineWidth=width/z
    ctx.globalAlpha=opacity*strength
    ctx.stroke(path)
  }
  stroke(groups.locked,c.gray,1.15,.5)
  stroke(groups.done,c.key,1.7,.82)
  stroke(groups.ready,c.trail,2.3,.96)
  if(selected){
    border(ctx,selected)
    ctx.lineWidth=1.7/z
    ctx.globalAlpha=.9
    ctx.strokeStyle=selected.status==='locked'?c.gray:c.key
    ctx.stroke()
    for(const route of [...selected.entries,...selected.exits]){
      const path=new Path2D()
      traceRoute(path,route)
      const state=route.to.status
      stroke(path,state==='locked'?c.gray:state==='ready'?c.trail:c.key,2.6,1)
    }
  }
  if(z<.16){
    const nodes={locked:new Path2D(),done:new Path2D(),ready:new Path2D()}
    for(const {x,y,status} of scene.tiles){
      const r=(status==='locked'?1.7:status==='done'?2.2:3.5)/z
      nodes[status].moveTo(x+r,y)
      nodes[status].arc(x,y,r,0,Math.PI*2)
    }
    for(const [status,color] of [['locked',c.gray],['done',c.key],['ready',c.trail]]){
      ctx.globalAlpha=(status==='locked'?.62:1)*strength
      ctx.fillStyle=color
      ctx.fill(nodes[status])
    }
  }
  ctx.restore()
}

// Each transition has one directional knot on the actual shared cut.
function knots(ctx,links,c,view,strong=false,reveal=1,opacity=1){
  if(!reveal)return
  const {x,y,z,dx,dy}=view
  ctx.save()
  for(const {knot,direction,span,to,solid} of links){
    if(!knot)continue
    const [u,v]=knot
    if(Math.abs(u-x)>dx+24/z||Math.abs(v-y)>dy+24/z)continue
    const locked=to.status==='locked'
    // The arrow on the way back stays gray, even if the focused level
    // is still in progress or this crossing carries a cited result.
    const back=to===view.focus
    const ready=to.status==='ready'&&!back
    const radius=Math.min(span*.36,Math.max(10,(ready?6:5)/z))*(strong?1.18:1)*reveal
    if(radius*z<.6)continue
    const [a,b]=direction
    const point=(t,h)=>[u+(t*a-h*b)*radius,v+(t*b+h*a)*radius]
    if(back){
      // Leave the shared edge intact. A bare chevron on the approach
      // side points at the cut without competing with the exits.
      ctx.globalAlpha=(strong?.8:.57)*opacity
      ctx.strokeStyle=c.gray
      ctx.lineWidth=radius*.27
      ctx.beginPath()
      trace(ctx,[point(-1.14,-.65),point(-.49,0),point(-1.14,.65)])
      ctx.stroke()
      continue
    }
    ctx.globalAlpha=(strong?1:locked?.5:ready?1:.82)*opacity
    disc(ctx,knot,radius+Math.max(.9/z,radius*.19),c.paper)
    disc(ctx,knot,radius,locked?c.fog:solid?c.bridge:c.key)
    if(radius*z<3.5)continue
    ctx.beginPath()
    trace(ctx,[point(-.22,-.45),point(.25,0),point(-.22,.45)])
    ctx.lineWidth=radius*.24
    ctx.strokeStyle=ready?c.arrow:c.paper
    ctx.stroke()
  }
  ctx.restore()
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

// Group crossings once per camera position. Paint them above the bright
// rims so the chevrons remain legible throughout the animation.
function planEntrances(ctx,scene,tiles,middle,c,view){
  const seen=new Set(tiles),{focus,hover}=middle
  const nearby=[],active=[],remote=[],pointed=[]
  for(const w of scene.routes){
    const other=w.from===focus?w.to:w.to===focus?w.from:null
    if(other){
      if(other===hover&&other.status!=='locked')pointed.push(w)
      else (seen.has(other)?active:remote).push(w)
    }else if(seen.has(w.from)&&seen.has(w.to))nearby.push(w)
  }
  return ()=>{
    knots(ctx,nearby,c,view,false,1,.27)
    if(remote.length)knots(ctx,remote,c,view,false,1,Math.min(.32,1/remote.length))
    knots(ctx,active,c,view,false,1,pointed.length?.4:1)
    if(pointed.length)knots(ctx,pointed,c,view,true)
  }
}

function draw(ctx,scene,view,c,visible,previews,middle,parts){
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
  if(middle){
    const {focus,hover}=middle
    selection(ctx,focus,c,z,false)
    if(hover&&hover!==focus)selection(ctx,hover,c,z,true)
    for(const p of parts)if(!previews.has(p))circuit(ctx,p,c,z,scene.phone,true)
  }else for(const t of visible)if(t!==scene.anchor){
    for(const part of t.sections)if(!previews?.has(part))circuit(ctx,part,c,z,scene.phone,local)
  }
  if(!local)for(const t of visible)serial(ctx,t,c,z)
}

// Only the current circuit uses editable DOM. The static scene and the
// low-frequency breathing layer have independent redraw schedules.
export function worldPainter(canvas,light){
  const ctx=canvas.getContext('2d'),fx=light.getContext('2d')
  const bitmap=document.createElement('canvas')
  const neighbors=neighborViews()
  let cached,theme,c
  function paint(scene,view,selected,middle,current,mix){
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
    const camera={...view,dx:width/2/z+24,dy:height/2/z+24,detail:!!middle&&!blending,
      focus:middle?.focus??scene.center??selected??current}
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
        draw(off,scene,fit,c,scene.tiles)
        cached=scene.seams
      }
    }
    if(!middle&&z<=raster){
      ctx.drawImage(bitmap,0,0,scene.width,scene.height)
    }else if(blending)draw(ctx,scene,camera,c,visible)
    else draw(ctx,scene,camera,c,visible,previews,middle,parts)
    const ready=scene.anchor?[]:visible.filter(t=>t.status==='ready')
    if(!scene.anchor&&!camera.detail){
      highlight(ctx,ready,c,z)
      network(ctx,scene,c,z,selected)
      if(z>=.16)knots(ctx,scene.routes,c,camera,false,1,.56)
      if(selected&&z>=.16)knots(ctx,[...selected.entries,...selected.exits],c,camera,true)
      if(z<.16)milestones(ctx,scene,visible,current,c,camera)
      else if(visible.includes(scene.root))destination(ctx,scene,c,z)
      if(visible.includes(current))locator(ctx,current,c,z)
    }
    // Reveal the entrance marks when a neighbor enters the usable window. Ordinary
    // scrolling within a long proof and slivers behind controls do not count.
    const labels=scene.anchor?visible.filter(t=>t===scene.anchor||
      (t.right-x)*z>=50-width/2&&(t.left-x)*z<=width/2-50&&
      (t.bottom-y)*z>=scene.frame.top+50-height/2&&(t.top-y)*z<=scene.frame.bottom-50-height/2):[]
    const tags=middle&&localLabels(fx,visible,parts,c,camera,middle)
    const entrances=middle&&planEntrances(fx,scene,visible,middle,c,camera)
    function glow(phase,reveal){
      frame(fx,view,width,height,scale)
      if(blending)draw(fx,scene,{...camera,detail:true},c,visible,previews,middle,parts)
      if(scene.anchor){
        knots(fx,scene.links,c,camera,false,reveal)
        for(const t of labels)serial(fx,t,c,z,scene.anchor)
      }
      if(middle){
        highlight(fx,ready,c,z,phase)
        entrances()
        if(middle.pulse)paintPulse(fx,scene,middle.pulse,z,c)
        paintLabels(fx,tags,c,z)
      }
    }
    return {glow,breathing:!!middle&&!blending&&!!ready.length,exploring:labels.some(t=>t!==scene.anchor)}
  }
  return paint
}
