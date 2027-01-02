import {position,frameSelection} from './world-layout.js'
import {partition,covers} from './world-regions.js'
import {connection,installRoutes} from './world-wires.js'

// Keep the scale and port geometry of each board in the local projection.
function copyPart(source){
  const cards=source.diagram.cards.map(c=>({...c}))
  const byId=new Map(cards.map(c=>[c.id,c]))
  const wires=source.diagram.wires.map(({from,to,port})=>({from:byId.get(from.id),to:byId.get(to.id),port}))
  return {...source,source,diagram:{cards,byId,wires}}
}

function place(part,x,y){
  position(part,x,y)
  const {index,number,status,tile:{frontier},left,right,top,bottom,w,h}=part
  const region={index,number,status,frontier,starred:part.tile.starred,x,y,w,h,left,right,top,bottom,sections:[part]}
  part.region=region
  return region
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
  return partition(tiles,{anchor})
}

const directions=[[1,0],[0,1],[-1,0],[0,-1],[1,1],[-1,1],[-1,-1],[1,-1]]

// Reserve bearings for real connections first. A nearby level occupies
// at most one remaining slot and never contributes a prerequisite wire.
function fillRing(world,current,neighbors){
  const slots=directions.map(([x,y])=>({x,y,angle:Math.atan2(y,x)}))
  const free=[...slots]
  function take(item,direct=false){
    const choices=direct&&free.some(s=>!s.x||!s.y)?free.filter(s=>!s.x||!s.y):free
    const best=choices.reduce((a,b)=>Math.cos(item.angle-a.angle)>=Math.cos(item.angle-b.angle)?a:b)
    free.splice(free.indexOf(best),1)
    best.item={...item,x:best.x,y:best.y}
  }
  for(const item of neighbors.slice(0,slots.length))take(item,true)
  const included=new Set(neighbors.map(n=>n.source.tile))
  const spare=[]
  // Keep the original direction wherever possible, then use spare
  // neighbors to cover bearings claimed by distant dependencies.
  for(const slot of slots){
    if(!free.length)break
    const tile=world.neighbor(current.tile,slot.x,slot.y)
    if(!tile||included.has(tile))continue
    const item={source:tile.active,angle:slot.angle}
    if(slot.item)spare.push(item)
    else take(item)
  }
  for(const item of spare.slice(0,free.length))take(item)
  return slots.map(slot=>slot.item).filter(Boolean)
}

export function neighborhood(world,current,view){
  const {phone}=world
  const center=copyPart(current)
  if(view&&!current.sample?.frame)frameSelection(center,view,phone)
  const anchor=place(center,0,0),tiles=[anchor],links=[]
  // Reserve the four shared sides for the previous and next steps.
  const neighbors=[...current.entries,...current.exits].map(wire=>{
    const source=wire.from===current?wire.to:wire.from
    if(source.tile===current.tile){
      const step=source.step-current.step
      const angle=phone?Math.sign(step)*Math.PI/2:step>0?0:Math.PI
      return {wire,source,angle,order:Math.abs(step),sibling:true}
    }
    // Use the same compass bearings as nearby vacant slots, even when
    // a tall task has shifted its column in the packed atlas.
    const [sx,sy]=source.tile.slot.map((v,i)=>v-current.tile.slot[i])
    const adjacent=Math.max(Math.abs(sx),Math.abs(sy))===1
    const dx=adjacent?sx:(source.x-current.x)/world.w
    const dy=adjacent?sy:(source.y-current.y)/world.h
    return {wire,source,angle:Math.atan2(dy,dx),order:Math.hypot(dx,dy),sibling:false}
  })
  // Consecutive tasks get the input and output axes first.
  neighbors.sort((a,b)=>b.sibling-a.sibling||a.order-b.order)
  const slots=fillRing(world,current,neighbors)
  // Keep the column through the editor clear. Even a large neighboring
  // draft can then touch the editor without pushing an exit to a corner.
  const gap=52
  const middle=Math.max(center.w,...slots.filter(s=>s.x===0).map(s=>s.source.w))
  for(const {source,x,y,wire} of slots){
    const part=copyPart(source)
    const sibling=slots.find(t=>t.x===x&&t.y===0)?.source
    const h=x&&sibling?sibling.h:center.h
    tiles.push(place(part,x*((middle+part.w)/2+gap),y*((h+part.h)/2+gap)))
    if(!wire)continue
    const [from,to]=wire.from===current?[center,part]:[part,center]
    links.push(connection(from,to,wire.edges))
  }
  const seams=cutRing(tiles)
  const scene={phone,tiles,anchor,center,seams,frame:view,expanded:neighbors.length>directions.length,
    visible:(x,y,dx,dy)=>tiles.filter(t=>covers(t,x,y,dx,dy))}
  installRoutes(scene,links)
  return scene
}

// The focus must penetrate the neighboring contour. Large or very tall
// puzzles can be entered at their near edge without a screen-long drag.
export function sliceAt(scene,x,y,width,height){
  for(const t of scene.tiles){
    if(t===scene.anchor)continue
    const dx=Math.min(t.w*.18,width*.07),dy=Math.min(t.h*.18,height*.07)
    if(covers(t,x-dx,y)&&covers(t,x+dx,y)&&covers(t,x,y-dy)&&covers(t,x,y+dy))return t
  }
}
