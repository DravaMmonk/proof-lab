import {position} from './world-layout.js'
import {partition,covers} from './world-regions.js'
import {connection,installRoutes,sharedCards} from './world-wires.js'

// A workbench is a one-hop projection of the atlas. Keep the scale and
// port geometry; only the bearing and distance of a neighboring board change.
function copyPart(source){
  const cards=source.diagram.cards.map(c=>({...c}))
  const byId=new Map(cards.map(c=>[c.id,c]))
  const wires=source.diagram.wires.map(({from,to,port})=>({from:byId.get(from.id),to:byId.get(to.id),port}))
  const number=source.tile.number+(source.tile.sections.length>1?'.'+(source.step+1):'')
  return {...source,source,number,diagram:{cards,byId,wires}}
}

function place(part,x,y){
  position(part,x,y)
  const {index,number,status,tile:{frontier},left,right,top,bottom,w,h}=part
  return {index,number,status,frontier,x,y,w,h,left,right,top,bottom,sections:[part]}
}

function relatedTask(part,level){
  const before=part.entries.filter(l=>l.from.tile===level)
  const after=part.exits.filter(l=>l.to.tile===level)
  return before.find(l=>l.solid)?.from||after.find(l=>l.solid)?.to||
    before[0]?.from||after[0]?.to||level.active
}

// Give the selection 95% of the unobscured workbench. A long circuit can
// extend beyond this window, without rescaling any of its cards.
function frameSelection(part,view,phone){
  const cards=part.diagram.cards
  function extent(axis,size,mid,span,margin){
    let lo=mid-span*.475,hi=mid+span*.475
    for(const c of cards){
      const center=part[axis]+c['d'+(axis==='u'?'x':'y')]
      lo=Math.min(lo,center-c[size]/2-margin)
      hi=Math.max(hi,center+c[size]/2+margin)
    }
    const half=Math.ceil((hi-lo)/2)
    return [(lo+hi)/2,half*2]
  }
  const [u,w]=extent('u','w',view.x,view.w,phone?6:16)
  const [v,h]=extent('v','h',view.y,view.h,20)
  for(const c of cards){c.dx+=part.u-u;c.dy+=part.v-v}
  Object.assign(part,{u,v,w,h})
}

// A neighboring region extends up to the active cut. A pair of neighbors
// shares the midpoint of the free space between them.
function cutRing(tiles){
  const anchor=tiles[0]
  for(const t of tiles){
    t.north=t.top;t.south=t.bottom
    if(t===anchor)continue
    let above,below
    for(const u of tiles){
      if(u.right<=t.left||u.left>=t.right)continue
      if(u.bottom<=t.top&&(!above||u.bottom>above.bottom))above=u
      if(u.top>=t.bottom&&(!below||u.top<below.top))below=u
    }
    if(above)t.north=above===anchor?above.bottom:(above.bottom+t.top)/2
    if(below)t.south=below===anchor?below.top:(below.top+t.bottom)/2
  }
  return partition(tiles)
}

export function neighborhood(world,current,view){
  const {phone}=world
  const center=copyPart(current)
  if(view)frameSelection(center,view,phone)
  const anchor=place(center,0,0),tiles=[anchor],links=[]
  // Reserve the incoming and outgoing axes for consecutive tasks before
  // placing other neighbors. A local task has its own board and hit area.
  const siblings=[...current.entries.map(w=>w.from),...current.exits.map(w=>w.to)]
    .filter(p=>p.tile===current.tile)
    .sort((a,b)=>Math.abs(a.step-current.step)-Math.abs(b.step-current.step))
  const directions=siblings.map(source=>{
    const forward=source.step>current.step
    return {source,angle:phone?(forward?1:-1)*Math.PI/2:forward?0:Math.PI}
  })
  const others=[...current.tile.related].map(tile=>{
    const source=relatedTask(current,tile)
    const dx=(source.x-current.x)/world.w,dy=(source.y-current.y)/world.h
    return {source,angle:Math.atan2(dy,dx),distance:Math.hypot(dx,dy)}
  })
  directions.push(...others.sort((a,b)=>a.distance-b.distance))
  for(const {source,angle} of directions){
    const part=copyPart(source)
    const {x,y}=ringPosition(tiles,part,angle)
    const neighbor=place(part,x,y)
    const forward=center.index===part.index?center.step<part.step:center.index<part.index
    const [from,to]=forward?[center,part]:[part,center]
    // Keep one physical card in the workbench. The other circuit runs up
    // to its socket, while the atlas retains both independent terminals.
    for(const [,id] of sharedCards(current,source))part.diagram.byId.get(id).shared=true
    const edges=to.inputs.filter(e=>e.from===from.source)
    links.push(connection(from,to,edges,phone))
    tiles.push(neighbor)
  }
  const seams=cutRing(tiles)
  const scene={phone,tiles,anchor,center,seams,frame:view,
    visible:(x,y,dx,dy)=>tiles.filter(t=>covers(t,x,y,dx,dy))}
  installRoutes(scene,links)
  return scene
}

// Pack a rectangular ring. Try the preferred ray, then the edges of
// occupied slots. High fan-out boards can grow along any of the four sides.
function ringPosition(tiles,part,angle){
  const gap=52,base=tiles[0]
  const w=(base.w+part.w)/2+gap,h=(base.h+part.h)/2+gap
  const dx=Math.cos(angle),dy=Math.sin(angle)
  const length=1/Math.max(Math.abs(dx),Math.abs(dy))
  let best=Infinity,slot
  function offer(x,y){
    x=Math.round(x);y=Math.round(y)
    const u=x/w,v=y/h,d=Math.hypot(u,v)
    const direction=(dx*u+dy*v)/d
    if(direction<=0)return
    const cost=d+(1-direction)*7
    if(cost>=best)return
    if(tiles.some(t=>Math.abs(t.x-x)<(t.w+part.w)/2+gap&&Math.abs(t.y-y)<(t.h+part.h)/2+gap))return
    if(!tiles.some(t=>Math.abs(t.x-x)<(t.w+part.w)/2-24||Math.abs(t.y-y)<(t.h+part.h)/2-24))return
    best=cost;slot={x,y}
  }
  for(const s of [-1,1]){
    offer(s*w,dy*length*(h-gap-70));offer(dx*length*(w-gap-70),s*h)
    offer(s*w,0);offer(0,s*h)
    for(const t of tiles)for(const k of [-1,1]){
      offer(s*w,t.y+k*((t.h+part.h)/2+gap))
      offer(t.x+k*((t.w+part.w)/2+gap),s*h)
    }
  }
  return slot
}

// The focus must penetrate the neighboring contour. Large or very tall
// puzzles can be entered at their near edge without a screen-long drag.
export function sliceTarget(scene,x,y,width,height){
  for(const t of scene.tiles){
    if(t===scene.anchor||t.status==='locked')continue
    const dx=Math.min(t.w*.18,width*.07),dy=Math.min(t.h*.18,height*.07)
    if(covers(t,x-dx,y)&&covers(t,x+dx,y)&&covers(t,x,y-dy)&&covers(t,x,y+dy))return t.sections[0].source
  }
}
