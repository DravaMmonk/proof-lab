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

// Pool colliding cells at their mean displacement within each column.
// A large task can push its neighbors along the column in either direction.
function align(tiles,root,pitch){
  const columns=new Map()
  for(const t of tiles){
    const x=t.slot[0]
    if(!columns.has(x))columns.set(x,[])
    columns.get(x).push(t)
    t.sides=[...t.parents,...t.children].filter(p=>
      Math.abs(p.slot[0]-x)===1&&Math.abs(p.slot[1]-t.slot[1])<=1)
  }
  for(const row of columns.values())row.sort((a,b)=>a.slot[1]-b.slot[1])
  const first=tiles[0]
  const middle=Math.max(...tiles.map(t=>t.slot[1]))/2
  // A small, stable stagger breaks long straight rows. Pooling below
  // spends only the slack left after every board has its actual height.
  const targetY=({slot:[x,y]})=>(y-middle+.32*Math.sin(x*2.4+y*1.1))*pitch
  let start=targetY(first)
  // After the first fit, share the remaining slack with connected
  // columns. Refit both sides of a crowded diagonal before cutting it.
  for(let pass=0;pass<3;pass++)for(const row of columns.values()){
    const clusters=[]
    let offset=0
    for(const t of row){
      const fork=t===first||t.parents.includes(first)
      const end=t===row[0]||t===row.at(-1)
      let target=t===root?0:targetY(t)
      if(fork){
        const step=t.slot[1]-first.slot[1]
        target=start+(step?step*((first.h+t.h)/2+gutter):(t.h-t.sections[0].h)/2)
      }else if(end)target-=Math.sign(target)*Math.max(0,t.h-pitch)/2
      else if(pass&&t!==root&&t.sides.length){
        const nearby=t.sides.reduce((y,p)=>y+p.y,0)/t.sides.length
        target=(target+nearby)/2
      }
      t.y=offset+t.h/2
      offset+=t.h+gutter
      let count=1,weight=fork||t===root?10000:end?8:1,shift=target-t.y
      while(clusters.length&&clusters.at(-1).shift>shift){
        const c=clusters.pop()
        shift=(shift*weight+c.shift*c.weight)/(weight+c.weight)
        weight+=c.weight
        count+=c.count
      }
      clusters.push({shift,count,weight})
    }
    let i=0
    for(const c of clusters)for(let j=0;j<c.count;j++)row[i++].y+=Math.round(c.shift)
    // The first column is packed first. Use the actual entrance height
    // for its side exits when the central proof has displaced that column.
    if(row.includes(first))start=first.y
  }
  // Use vertical slack to bring diagonal prerequisites into contact.
  for(const row of columns.values()){
    for(let i=0;i<row.length;i++){
      const t=row[i],before=row[i-1],after=row[i+1]
      if(t===root||t===first||t.parents.includes(first))continue
      let count=before&&after?1:3,y=t.y*count
      for(const p of t.sides){
        count++
        y+=p.y
      }
      const lo=before?before.y+(before.h+t.h)/2+gutter:t.y
      const hi=after?after.y-(after.h+t.h)/2-gutter:t.y
      const follows=p=>p&&(t.parents.includes(p)||p.parents.includes(t))
      if(follows(before)&&y/count-lo>pitch*.75){y+=lo;count++}
      if(follows(after)&&hi-y/count>pitch*.75){y+=hi;count++}
      t.y=Math.round(Math.max(lo,Math.min(y/count,hi)))
    }
  }
  const origin=root.y
  for(const t of tiles)t.y-=origin
  // A long saved draft can displace a whole run of boards on one side.
  // Share that much extra room across the shorter half. Only the gaps
  // grow, so the central proof stays put and no card needs rescaling.
  const above=Math.max(...tiles.map(t=>t.h/2-t.y))
  const below=Math.max(...tiles.map(t=>t.h/2+t.y))
  const extra=above-below,side=Math.sign(extra)
  const reach=Math.max(1,...tiles.map(t=>side*t.y))
  for(const t of tiles)if(side*t.y>0)t.y+=Math.round(Math.abs(t.y)/reach*extra)
  for(const row of columns.values()){
    let north=row[0].y-row[0].h/2-gutter/2
    for(const [i,t] of row.entries()){
      const next=row[i+1],end=t.y+t.h/2
      t.north=north
      t.south=north=next?(end+next.y-next.h/2)/2:end+gutter/2
    }
  }
}

// Pack outward from the central proof. Only overlapping vertical bands
// constrain one another, allowing short boards to nest beside long ones.
function separate(tiles,root,pitch){
  const column=t=>t.slot[0]-root.slot[0]
  const placed=[]
  for(const t of [...tiles].sort((a,b)=>Math.abs(column(a))-Math.abs(column(b)))){
    const side=Math.sign(column(t))
    let x=Math.abs(column(t))*pitch*.7
    if(side)for(const p of placed){
      if(side*p.x<0||p.south<=t.north||p.north>=t.south)continue
      x=Math.max(x,Math.abs(p.x)+(t.w+p.w)/2+gutter)
    }
    t.x=side*x
    placed.push(t)
  }
  return placed.reverse()
}

// Share spare space between columns. Close prerequisites pull a board
// slightly in their direction without crossing an occupied band.
function spread(order,root,first,pitch){
  const placed=[]
  for(const t of order){
    const [col,row]=t.slot,step=col-root.slot[0]
    let left=step>0?t.x:-Infinity,right=step<0?t.x:Infinity
    for(const p of placed){
      if(p.south<=t.north||p.north>=t.south)continue
      const gap=(t.w+p.w)/2+gutter
      if(p.slot[0]<col)left=Math.max(left,p.x+gap)
      else right=Math.min(right,p.x-gap)
    }
    let x=step*pitch
    if(t.parents.includes(first)&&col!==first.slot[0]){
      x=first.x+Math.sign(col-first.slot[0])*((t.w+first.w)/2+gutter)
    }else if(t!==root&&t!==first&&!t.parents.includes(first)){
      let pull=0
      for(const p of t.sides)pull+=p.slot[0]-col
      x+=pitch*(.16*Math.sign(pull)+.3*Math.sin(row*2.1-col*1.4))
      // Leave a stagger, but avoid a whole empty board between
      // directly connected circuits when the outer column has room.
      if(step)for(const p of t.sides){
        if((p.slot[0]-col)*step<0)continue
        const edge=p.x-Math.sign(step)*((t.w+p.w)/2+gutter)
        if((edge-x)*Math.sign(step)>pitch*1.25)x+=(edge-x)*.75
      }
    }
    t.x=Math.max(left,Math.min(right,Math.round(x)))
    placed.push(t)
  }
}

export function packWorld(tiles,root,phone){
  for(const tile of tiles){
    tile.w=Math.max(...tile.sections.map(t=>t.w))
    tile.h=tile.sections.reduce((sum,t)=>sum+t.h+gutter,-gutter)
  }
  const average=k=>tiles.reduce((sum,t)=>sum+t[k],0)/tiles.length
  const pitch=Math.round(average('w'))+gutter
  align(tiles,root,Math.round(Math.max(pitch,average('h')+gutter)*1.18))
  const order=separate(tiles,root,pitch)
  const ry=Math.max(...tiles.map(t=>Math.max(-t.north,t.south)))
  const span=()=>Math.max(...tiles.map(t=>Math.abs(t.x)+t.w/2))
  const spacing=Math.max(span()+gutter/2,ry*(phone ? .5 : 1.65))/(root.slot[0]+.5)
  spread(order,root,tiles[0],spacing)
  const pad=Math.max(gutter/2,Math.round((spacing-pitch)*.4))
  const rx=span()+pad,width=2*rx,height=2*ry
  const w=width/(1+Math.max(...tiles.map(t=>t.slot[0]))),h=height/(1+Math.max(...tiles.map(t=>t.slot[1])))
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
