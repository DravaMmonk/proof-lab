import {partition,covers} from './world-regions.js'
import {flowPositions,openingWidth,phoneMinZoom} from './flow.js'

// A remount can shift the measured sockets by a fraction of a pixel.
// Reuse the packed world if the board has not actually moved.
export function sameGeometry(old,sample){
  if(old?.boxes.size!==sample.boxes.size)return false
  for(const [id,c] of sample.boxes){
    const b=old.boxes.get(id)
    if(!b||b.x!==c.x||b.y!==c.y||b.w!==c.w||b.h!==c.h)return false
    if(Object.keys(c.ports).length!==Object.keys(b.ports).length)return false
    for(const [pin,[x,y]] of Object.entries(c.ports)){
      const point=b.ports[pin]
      if(!point||Math.abs(point[0]-x)>.1||Math.abs(point[1]-y)>.1)return false
    }
  }
  return true
}

// Give the selection 95% of the unobscured workbench. A long circuit can
// extend beyond this window, without rescaling any of its cards.
export function frameSelection(part,view,phone){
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

// All distances are unscaled workbench pixels. Only the camera can zoom.
// A visited board supplies its measured boxes, including multiline formulas.
export function arrangeCards(cards,board,phone,screen,sample){
  const {width,starter,opening}=screen
  const saved=board.pos[phone?'phone':'desk']
  const zoom=Math.min(phoneMinZoom,Math.max(.74,screen.height/800))
  for(const c of cards){
    const box=sample?.boxes.get(c.id)
    if(box){
      Object.assign(c,box)
    }else if(starter){
      [c.x,c.y,c.w,c.h]=opening[c.id]
      if(saved?.[c.id])[c.x,c.y]=saved[c.id]
    }else if(opening[c.id]){
      c.w=opening[c.id][2];c.h=opening[c.id][3]
    }else{
      const unit=c.id[0]==='p'
      c.w=phone?unit?140:82:unit?172:138
      c.h=unit?phone?98:Math.max(94,54+36*c.inputs):phone?62:78
    }
  }
  // An unmeasured draft can contain new components and arbitrary placements.
  const span=phone?282:Math.min(openingWidth,Math.max(520,width-384))
  const coords=cards.every(c=>c.x!=null)?null:cards.every(c=>saved?.[c.id])?saved:
    flowPositions(cards,board.links,phone,phone?(width-32)/zoom+32:width,0,span,468,openingWidth)
  let left=Infinity,right=-Infinity,top=Infinity,bottom=-Infinity
  for(const c of cards){
    if(c.x==null)[c.x,c.y]=saved?.[c.id]??coords[c.id]
    left=Math.min(left,c.x-c.w/2);right=Math.max(right,c.x+c.w/2)
    top=Math.min(top,c.y-c.h/2);bottom=Math.max(bottom,c.y+c.h/2)
  }
  const u=(left+right)/2,v=(top+bottom)/2
  // An unvisited page occupies the same lane as a measured working page.
  const w=phone?Math.max(width*.95/zoom,right-left+32):Math.max(456,right-left+148)
  const h=Math.max(phone?356:264,bottom-top+(phone?154:112))
  return {u,v,w:Math.ceil(w/2)*2,h:Math.ceil(h/2)*2}
}

const gutter=52

// Keep the centers aligned perpendicular to a shared doorway. A run of
// horizontal neighbors moves as a single row, a vertical run as one column.
// Constraints are ordered by slot, so two sweeps suffice even for a very
// tall saved proof. Averaging feasible placements preserves every clearance.
function fit(tiles,root,axis,pitch){
  const vertical=axis===1,key=vertical?'y':'x',size=vertical?'h':'w'
  const groups=[],owner=new Map()
  for(const tile of tiles){
    if(owner.has(tile))continue
    const slot=tile.slot[axis],members=new Set([tile])
    const group={slot,members,before:[],after:[]}
    groups.push(group)
    for(const t of members){
      owner.set(t,group)
      for(const p of [...t.parents,...t.children])if(p.slot[axis]===slot)members.add(p)
    }
    const lane=tile.slot[1-axis]
    group.target=(slot-root.slot[axis]+(members.has(root)?0:.21*Math.sin(1.6*slot+2.3*lane)))*pitch
  }
  groups.sort((a,b)=>a.slot-b.slot)
  for(const [i,b] of groups.entries()){
    for(let j=0;j<i;j++){
      const a=groups[j]
      if(a.slot===b.slot)continue
      let gap=0
      for(const t of a.members)for(const u of b.members){
        if(vertical?t.slot[0]!==u.slot[0]:t.south<=u.north||t.north>=u.south)continue
        gap=Math.max(gap,(t[size]+u[size])/2+gutter)
      }
      if(!gap)continue
      a.after.push([b,gap])
      b.before.push([a,gap])
    }
    b.forward=b.target
    for(const [a,gap] of b.before)b.forward=Math.max(b.forward,a.forward+gap)
  }
  for(const a of groups.reverse()){
    a.back=a.target
    for(const [b,gap] of a.after)a.back=Math.min(a.back,b.back-gap)
    for(const tile of a.members)tile[key]=Math.round((a.forward+a.back)/2)
  }
  const origin=root[key]
  let low=0,high=0
  for(const t of tiles){
    t[key]-=origin
    low=Math.max(low,t[size]/2-t[key])
    high=Math.max(high,t[size]/2+t[key])
  }
  // Stretch only the shorter half. Center and card dimensions stay fixed.
  const side=Math.sign(low-high),extra=Math.abs(low-high)
  const reach=Math.max(1,...tiles.map(t=>side*t[key]))
  for(const t of tiles)if(side*t[key]>0)t[key]+=Math.round(t[key]/reach*extra)
  return Math.max(...tiles.map(t=>Math.abs(t[key])+t[size]/2))+gutter/2
}

function bands(tiles){
  const columns=new Map()
  for(const tile of tiles){
    const x=tile.slot[0]
    if(!columns.has(x))columns.set(x,[])
    columns.get(x).push(tile)
  }
  for(const row of columns.values()){
    row.sort((a,b)=>a.y-b.y)
    let north=row[0].y-row[0].h/2-gutter/2
    for(const [i,t] of row.entries()){
      const next=row[i+1],end=t.y+t.h/2
      t.north=north
      t.south=north=next?(end+next.y-next.h/2)/2:end+gutter/2
    }
  }
}

export function packWorld(tiles,root,phone){
  for(const tile of tiles){
    tile.w=Math.max(...tile.sections.map(t=>t.w))
    tile.h=tile.sections.reduce((sum,t)=>sum+t.h+gutter,-gutter)
  }
  const average=k=>tiles.reduce((sum,t)=>sum+t[k],0)/tiles.length
  const cols=Math.max(...tiles.map(t=>t.slot[0]))+1,rows=Math.max(...tiles.map(t=>t.slot[1]))+1
  const ry=fit(tiles,root,1,(average('h')+gutter)*1.03)
  bands(tiles)
  const pitch=average('w')+gutter
  const space=Math.max(pitch,2*ry*(phone?.48:1.55)/cols)
  const pad=Math.max(gutter/2,Math.round((space-pitch)*.4))
  const rx=fit(tiles,root,0,space)+pad-gutter/2
  const width=2*rx,height=2*ry,w=width/cols,h=height/rows
  for(const t of tiles){
    t.x+=rx;t.y+=ry
    t.north+=ry;t.south+=ry
    bounds(t)
    let top=t.top
    for(const p of t.sections){
      position(p,t.x,top+p.h/2)
      top+=p.h+gutter
    }
  }
  const seams=partition(tiles,{pad})
  // A long proof can span several bins. Emit it only once, even when the
  // viewport begins in the middle of its extent.
  const lanes=new Map()
  for(const t of tiles)for(let i=Math.floor(t.extent.left/w);i<=Math.floor(t.extent.right/w);i++){
    if(!lanes.has(i))lanes.set(i,[])
    lanes.get(i).push(t)
  }
  function visible(x,y,dx,dy){
    const found=[]
    const start=Math.max(0,Math.floor((x-dx)/w))
    const stop=Math.min(Math.floor(width/w),Math.floor((x+dx)/w))
    for(let i=start;i<=stop;i++)for(const t of lanes.get(i)||[]){
      if(i>start&&t.extent.left<i*w||!covers(t,x,y,dx,dy))continue
      found.push(t)
    }
    return found
  }
  const at=(x,y)=>lanes.get(Math.floor(x/w))?.find(t=>covers(t,x,y))
  return {w,h,width,height,visible,at,seams}
}
function bounds(t){
  t.left=t.x-t.w/2;t.right=t.left+t.w
  t.top=t.y-t.h/2;t.bottom=t.top+t.h
}

export function position(p,x,y){
  p.x=x;p.y=y
  bounds(p)
  p.diagram.ink=null
  for(const c of p.diagram.cards){c.x=x+c.dx;c.y=y+c.dy}
}
