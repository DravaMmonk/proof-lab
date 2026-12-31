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

// Pull nearby dependencies together within the slack left by the packing.
function nearer(t,axis){
  let sum=t[axis],count=1
  const vertical=axis==='y'
  for(const u of [...t.parents,...t.children]){
    const dx=t.slot[0]-u.slot[0],dy=t.slot[1]-u.slot[1]
    if(Math.abs(dx)>1||Math.abs(dy)>1)continue
    sum+=vertical?u.y+dy*((t.h+u.h)/2+gutter)*(dx?.5:1):u.x+dx*((t.w+u.w)/2+gutter)
    count++
  }
  return sum/count
}

// Place the columns on a common sheet. Pool overlapping rows at their
// mean displacement before tightening around neighboring dependencies.
function align(tiles){
  const rows=new Map()
  for(const t of tiles){
    if(!rows.has(t.x))rows.set(t.x,[])
    rows.get(t.x).push(t)
  }
  // Keep the first sockets of the opening fork aligned across columns.
  const first=tiles[0],startRow=first.slot[1]
  const load=row=>row.reduce((h,t)=>h+t.h+gutter,-gutter)
  const height=Math.max(...Array.from(rows.values(),load))
  const firstAxis=load(rows.get(first.x).filter(t=>t.slot[1]<startRow))+gutter+first.h/2
  const startY=Math.max(firstAxis,height*(startRow+.5)/(1+Math.max(...tiles.map(t=>t.slot[1]))))
  for(const row of rows.values()){
    const clusters=[]
    row.sort((a,b)=>a.y-b.y)
    const spare=height-load(row)
    let offset=0
    for(const [j,t] of row.entries()){
      const start=offset+t.h/2
      offset+=t.h+gutter
      const fork=t===first||t.parents.includes(first)
      let count=1,weight=fork?10000:1
      const target=!fork?(j+.5)*height/row.length:t.x===first.x?
        startY+start-firstAxis:startY+(t.h-t.sections[0].h)/2
      let shift=target-start
      t.y=start
      while(clusters.length&&clusters.at(-1).shift>shift){
        const c=clusters.pop()
        shift=(shift*weight+c.shift*c.weight)/(weight+c.weight)
        weight+=c.weight
        count+=c.count
      }
      clusters.push({shift,count,weight})
    }
    let i=0
    for(const c of clusters)for(let j=0;j<c.count;j++)row[i++].y+=Math.max(0,Math.min(spare,c.shift))
    for(const t of row)t.y=Math.round(t.y)
  }
  for(let k=0;k<2;k++)for(const row of rows.values()){
    for(let i=1;i<row.length-1;i++){
      const t=row[i],prev=row[i-1],next=row[i+1]
      if(t===first||t.parents.includes(first))continue
      const lo=prev.y+(prev.h+t.h)/2+gutter,hi=next.y-(next.h+t.h)/2-gutter
      const target=nearer(t,'y')
      t.y=Math.round(Math.max(lo,Math.min(hi,target)))
    }
  }
  for(const row of rows.values()){
    let north=-Infinity
    for(const [i,t] of row.entries()){
      const next=row[i+1]
      t.north=north
      t.south=north=next?(t.y+t.h/2+next.y-next.h/2)/2:Infinity
    }
  }
}

function separate(tiles){
  const list=tiles.slice().sort((a,b)=>a.x-b.x)
  const after=list.map(()=>[]),before=list.map(()=>[])
  const low=new Float64Array(list.length),high=new Float64Array(list.length)
  for(let i=0;i<list.length;i++){
    const t=list[i]
    let start=t.w/2
    for(let j=0;j<i;j++){
      const p=list[j]
      if(p.south<=t.north||p.north>=t.south)continue
      const room=(t.w+p.w)/2+gutter
      after[j].push(i);before[i].push(j)
      start=Math.max(start,low[j]+room)
    }
    low[i]=start
  }
  const width=Math.max(...list.map((t,i)=>low[i]+t.w/2))
  for(let i=list.length-1;i>=0;i--){
    const t=list[i]
    let stop=width-t.w/2
    for(const j of after[i])stop=Math.min(stop,high[j]-(t.w+list[j].w)/2-gutter)
    high[i]=stop
  }
  const last=Math.max(1,list.at(-1).slot[0])
  for(const [i,t] of list.entries())t.x=Math.round(low[i]+(high[i]-low[i])*t.slot[0]/last)
  // Use slack between columns to bring adjacent prerequisite circuits
  // closer, without moving the outer edge or inverting a shared cut.
  for(let k=0;k<2;k++)for(const [i,t] of list.entries()){
    if(!t.slot[0]||t.slot[0]===last)continue
    const target=nearer(t,'x')
    if(t.x===target)continue
    let a=low[i],b=high[i]
    for(const j of before[i])a=Math.max(a,list[j].x+(list[j].w+t.w)/2+gutter)
    for(const j of after[i])b=Math.min(b,list[j].x-(list[j].w+t.w)/2-gutter)
    t.x=Math.round(Math.max(a,Math.min(b,target)))
  }
}
const gutter=52
export function packWorld(tiles){
  for(const tile of tiles){
    tile.w=Math.max(...tile.sections.map(t=>t.w))
    tile.h=tile.sections.reduce((sum,t)=>sum+t.h+gutter,-gutter)
  }
  const average=k=>tiles.reduce((sum,t)=>sum+t[k],0)/tiles.length
  const w=Math.round(average('w'))+gutter,h=Math.round(average('h')*1.05)+gutter
  for(const tile of tiles){
    tile.x=(tile.slot[0]+.5)*w
    tile.y=(tile.slot[1]+.5)*h
  }
  align(tiles)
  separate(tiles)
  const x0=Math.min(...tiles.map(t=>t.x-t.w/2))-gutter
  const y0=Math.min(...tiles.map(t=>t.y-t.h/2))-gutter
  let width=0,height=0
  for(const t of tiles){
    t.x-=x0;t.y-=y0
    bounds(t)
    let top=t.top
    for(const p of t.sections){
      position(p,t.x,top+p.h/2)
      top+=p.h+gutter
    }
    width=Math.max(width,t.right+gutter)
    height=Math.max(height,t.bottom+gutter)
  }
  for(const t of tiles){
    t.north=Math.max(0,t.north-y0)
    t.south=Math.min(height,t.south-y0)
  }
  const seams=partition(tiles,{left:0,right:width})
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
  for(const c of p.diagram.cards){c.x=x+c.dx;c.y=y+c.dy}
}
