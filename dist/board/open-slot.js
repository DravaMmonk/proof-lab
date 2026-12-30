import {spacing,terminalDirection} from './flow.js'
import {cable,bezier} from './wire-shape.js'

// Sample the viewport and the exact boundaries of narrow gaps between cards.
function candidates(min,max,step,blocks,lo,hi){
  const values=new Set([min,max,Math.round((min+max)/2)])
  for(let v=min+step;v<max;v+=step)values.add(v)
  for(const b of blocks)for(const v of [Math.floor(b[lo]),Math.ceil(b[hi])]){
    if(v>min&&v<max)values.add(v)
  }
  return [...values]
}

// All coordinates are in the board's unscaled space. Keep clear of wires first,
// then balance breathing room against distance from the selected socket.
export function openSlot(part,others,view,wires,preferred,guide){
  const {w,h}=part,{z}=view
  const left=Math.max(part.left,Math.ceil(view.left+w/2))
  const right=Math.min(part.right,Math.floor(view.right-w/2))
  const top=Math.max(part.top,Math.ceil(view.top+h/2))
  const bottom=Math.min(part.bottom,Math.floor(view.bottom-h/2))
  if(left>right||top>bottom)return null
  const blocks=others.map(c=>{
    const [dx,dy]=spacing(part,c)
    return {l:c.x-dx,r:c.x+dx,t:c.y-dy,b:c.y+dy}
  }).filter(b=>b.r>left&&b.l<right&&b.t<bottom&&b.b>top)
  const step=Math.ceil(16/z)
  const xs=candidates(left,right,step,blocks,'l','r')
  const ys=candidates(top,bottom,step,blocks,'t','b')
  const [cx,cy]=preferred??[(left+right)/2,(top+bottom)/2]
  if(preferred){
    if(cx>=left&&cx<=right)xs.push(Math.round(cx))
    if(cy>=top&&cy<=bottom)ys.push(Math.round(cy))
  }
  const pad=8/z
  let best=null,score=-Infinity,hits=Infinity
  for(const y of ys){
    const row=wires.filter(p=>Math.abs(p.y-y)<h/2+pad)
    for(const x of xs){
      let space=Math.min(x-left,right-x,y-top,bottom-y,80/z)
      for(const b of blocks){
        space=Math.min(space,Math.max(b.l-x,x-b.r,b.t-y,y-b.b))
        if(space<0)break
      }
      if(space<0)continue
      let count=0
      for(const p of row)if(Math.abs(p.x-x)<w/2+pad&&++count>hits)break
      if(count>hits)continue
      const value=guide?space*.4-guide.cost(x,y):space-Math.hypot(x-cx,y-cy)*(preferred ? .18 : .05)
      if(count<hits||value>score){
        hits=count
        score=value
        best=[x,y]
      }
    }
  }
  return best
}

// A nearly wide enough gap is often better than routing around an entire
// desktop column. Only shift the intended neighbour, never a terminal.
export function deskSlot(part,others,view,wires,preferred,guide,target){
  const slot=openSlot(part,others,view,wires,preferred,guide)
  if(!target?.id.startsWith('p')||!guide)return {slot}
  const cost=([x,y])=>guide.cost(x,y)+obstruction(part,view,wires,[x,y])
  if(slot&&cost(slot)<part.gapX)return {slot}
  const rest=others.filter(c=>c!==target)
  const near=openSlot(part,rest,view,wires,preferred,guide)
  if(!near)return {slot}
  const sign=Math.sign(target.x-preferred[0])
  const x=near[0]+sign*spacing(part,target)[0]
  const shift=sign*(x-target.x)
  if(shift<=0||shift>part.gapX||slot&&cost(near)+2*shift>=cost(slot))return {slot}
  const moved={...target,left:x,right:x,top:target.y,bottom:target.y}
  if(!openSlot(moved,rest,view,[],null))return {slot}
  return {slot:near,move:{...target,x}}
}

function linkedCards(links){
  return new Set(Object.entries(links).flatMap(([key,id])=>[key.split('.')[0],id]))
}

// Only an unwired card may slide sideways to accommodate a wider neighbour.
export function phonePair(part,others,view,wires,links,preferred){
  const gates=others.filter(c=>c.id?.startsWith('p')&&c.x>=view.left&&c.x<=view.right)
  const mid=(view.left+view.right)/2
  const linked=linkedCards(links)
  let best=null,cost=Infinity
  function consider(slot,move,shift=0){
    const distance=placementCost(part,view,wires,preferred,slot)
    const value=distance+(move?shift+part.w/2:0)
    if(value<cost){
      best=move?{slot,move}:{slot}
      cost=value
    }
  }
  for(const peer of gates.reverse()){
    const {x,y}=peer
    if(y-part.h/2<view.top-1/view.z||y+part.h/2>view.bottom+1/view.z||y<part.top||y>part.bottom)continue
    const row={...view,top:y-part.h/2,bottom:y+part.h/2}
    const dx=spacing(part,peer)[0]
    const side=(preferred?.[0]??mid)>=x?1:-1
    const slot=openSlot(part,others,row,wires,[x+side*dx,y])
    if(slot)consider(slot)
    if(slot||linked.has(peer.id))continue
    // Any row can have a free slot. Only a single gate may be shifted to make one.
    if(gates.some(c=>c!==peer&&Math.abs(c.y-y)<(peer.h+c.h)/2))continue
    const left=Math.max(part.left,Math.ceil(view.left+part.w/2))
    const right=Math.min(part.right,Math.floor(view.right-part.w/2))
    const rest=others.filter(c=>c!==peer)
    for(const sign of x<=mid?[1,-1]:[-1,1]){
      const u=sign>0?right:left,v=u-sign*dx
      if(u<left||u>right||v<peer.left||v>peer.right||v-peer.w/2<view.left||v+peer.w/2>view.right)continue
      const clear=(c,cx)=>rest.every(b=>{
        const [sx,sy]=spacing(c,b)
        return Math.abs(cx-b.x)>=sx||Math.abs(y-b.y)>=sy
      })
      if(clear(peer,v)&&clear(part,u))consider([u,y],{...peer,x:v},Math.abs(x-v))
    }
  }
  return best
}

// Compare in board units so zoom does not change the relative penalties.
function placementCost(part,view,wires,preferred,[x,y]){
  const [cx,cy]=preferred??[(view.left+view.right)/2,(view.top+view.bottom)/2]
  return Math.hypot(x-cx,y-cy)+obstruction(part,view,wires,[x,y])
}

function coversWire(part,wires,[x,y]){
  return wires.some(p=>Math.abs(p.y-y)<part.h/2&&Math.abs(p.x-x)<part.w/2)
}

function obstruction(part,view,wires,[x,y]){
  const edge=Math.min(x-view.left,view.right-x)-part.w/2
  const overlap=coversWire(part,wires,[x,y])
  return Math.max(0,part.w/4-edge)+(overlap?part.w:0)
}

// Reserve both columns together so the next tap can leave this card in place.
export function phoneRow(part,others,view,wires,preferred,parallel=false){
  const dx=spacing(part,part)[0]
  const half=Math.ceil(dx/2)
  const pair={...part,w:part.w+2*half,left:part.left+half,right:part.right-half}
  const blocks=others.map(c=>c.id?.startsWith('p')&&c.x>=view.left&&c.x<=view.right
    ?{...c,w:Infinity}:c)
  const center=(view.left+view.right)/2
  const side=preferred?.[0]>center?1:-1
  const target=preferred&&[parallel?center:preferred[0]-side*half,preferred[1]]
  const slot=openSlot(pair,blocks,view,wires,target)
  if(!slot)return openSlot(part,blocks,view,wires,preferred)
  const [x,y]=slot
  // Score the occupied column alone so a wire can run through the gutter.
  if(wires.length){
    const margin=part.w/2+2*half
    for(const sign of [side,-side]){
      const column=sign<0?{right:Math.min(part.right,Math.floor(view.right-margin))}
        :{left:Math.max(part.left,Math.ceil(view.left+margin))}
      const candidate=openSlot({...part,...column,top:y,bottom:y},blocks,view,wires,[x+sign*half,y])
      if(candidate&&!coversWire(part,wires,candidate))return candidate
    }
  }
  return [x+side*half,y]
}

// Cards with overlapping vertical spans share a row. Preserve their offsets
// while borrowing slack from the gaps above and below the new card.
function flowRows(cards,view){
  const rows=[]
  for(const c of cards.filter(c=>c.x+c.w/2>view.left&&c.x-c.w/2<view.right)
    .sort((a,b)=>a.y-a.h/2-(b.y-b.h/2))){
    const top=c.y-c.h/2,bottom=c.y+c.h/2
    let row=rows.at(-1)
    if(!row||row.bottom<=top){
      row={top,bottom,cards:[],up:Infinity,down:Infinity}
      rows.push(row)
    }
    row.cards.push(c)
    row.bottom=Math.max(row.bottom,bottom)
    const dir=terminalDirection(c.id)
    row.up=Math.min(row.up,dir>0?0:Math.max(0,Math.floor(top-view.top)),c.y-c.top)
    row.down=Math.min(row.down,dir<0?0:Math.max(0,Math.floor(view.bottom-bottom)),c.bottom-c.y)
  }
  return rows
}

// Each row may move only as far as the next row can yield.
function slack(rows,sign,gap){
  const key=sign<0?'up':'down'
  let prev
  for(const row of rows){
    if(prev){
      const space=sign<0?row.top-prev.bottom:prev.top-row.bottom
      row[key]=Math.min(row[key],Math.max(0,Math.floor(space-gap))+prev[key])
    }
    prev=row
  }
}

function spread(rows,sign,edge,gap,layout){
  let prev,amount
  for(const row of rows){
    if(prev){
      const space=sign<0?prev.top-row.bottom:row.top-prev.bottom
      amount-=Math.max(0,Math.floor(space-gap))
    }else amount=Math.ceil(sign<0?row.bottom+gap-edge:edge+gap-row.top)
    if(amount<=0)break
    for(const c of row.cards)layout.set(c.id,[c.x,c.y+sign*amount])
    prev=row
  }
}

export function phoneSlot(part,others,view,wires,preferred,links,anchor,guide){
  const cards=others.filter(c=>c.id),fixed=others.filter(c=>!c.id)
  const rows=flowRows(cards,view),gap=part.gapY
  slack(rows,-1,gap)
  slack([...rows].reverse(),1,gap)
  const min=Math.max(part.top,Math.ceil(view.top+part.h/2))
  const max=Math.min(part.bottom,Math.floor(view.bottom-part.h/2))
  const first=rows.findIndex(r=>r.cards.some(c=>terminalDirection(c.id)<0))
  const last=rows.findLastIndex(r=>r.cards.some(c=>terminalDirection(c.id)>0))
  const target=rows.findIndex(r=>r.cards.some(c=>c.id===anchor?.id))
  const aim=preferred?.[1]??(min+max)/2
  const pair=phonePair(part,others,view,wires,links,preferred)
  const gaps=[]
  for(let i=0;i<=rows.length;i++){
    const a=rows[i-1],b=rows[i]
    const start=a?Math.ceil(a.bottom+gap+part.h/2):min
    const end=b?Math.floor(b.top-gap-part.h/2):max
    const top=Math.max(min,start-(a?.up??0)),bottom=Math.min(max,end+(b?.down??0))
    if(top>bottom)continue
    const adjacent=target>=0&&i===target+(anchor.before?0:1)
    const middle=i>first&&(last<0||i<=last)
    gaps.push({i,top,bottom,start,end,rank:adjacent?0:middle?1:2})
  }
  const linked=linkedCards(links)
  let best=null,score=Infinity,disrupted=false,shifted=false
  let freeRow=null,freeScore=Infinity
  const unit=part.h+gap
  const cost=([x,y])=>guide?guide.cost(x,y):Math.hypot(x-(preferred?.[0]??0),y-aim)
  for(const {i,top,bottom,start,end,rank} of gaps){
    const lo=Math.max(top,start),hi=Math.min(bottom,end)
    const desired=Math.max(end,Math.min(start,Math.round(aim)))
    const y=Math.max(top,Math.min(bottom,desired))
    const near=Math.max(lo,Math.min(hi,Math.round(aim)))
    const range=lo>hi?{top:y,bottom:y}:preferred?{top:near,bottom:near}:{top:lo,bottom:hi}
    // The wire layer still has the old coordinates. A wire crossing the
    // original gap will stretch into the row that opens here.
    const crossing=lo<=hi?wires:wires.filter(p=>p.y>(rows[i-1]?.bottom??view.top)
      &&p.y<(rows[i]?.top??view.bottom)).map(p=>({x:p.x,y}))
    const slot=phoneRow({...part,...range},fixed,view,crossing,preferred,guide?.parallel)
    if(!slot)continue
    const row={slot}
    if(lo>hi){
      const layout=new Map(cards.map(c=>[c.id,[c.x,c.y]]))
      layout.set(part.id,slot)
      spread(rows.slice(0,i).reverse(),-1,y-part.h/2,gap,layout)
      spread(rows.slice(i),1,y+part.h/2,gap,layout)
      row.layout=layout
    }
    const travel=row.layout?Math.max(0,...cards.filter(c=>linked.has(c.id))
      .map(c=>Math.abs(row.layout.get(c.id)[1]-c.y))):0
    const penalty=travel+obstruction(part,view,crossing,slot)
    const priority=rank*unit*(guide?.explicit?3:1)
    const value=cost(slot)+priority+penalty
    // Retain the best existing gap inside the proof even when the selected
    // port or recent edit would favour opening a new row elsewhere.
    if(!row.layout&&i>0&&i<rows.length&&value<freeScore&&!coversWire(part,wires,slot)){
      freeRow={...part,top:lo,bottom:hi}
      freeScore=value
    }
    if(value<score){
      best=row
      score=value
      shifted=travel>0
      disrupted=penalty>0||rank===1&&target>=0
    }
  }
  // Whole rows miss pockets beside givens and between staggered cards.
  // Even with a selected port, try free space before moving wired cards.
  const targeted=guide?.explicit??!!preferred
  const beside=pair&&!pair.move&&!coversWire(part,wires,pair.slot)
  const wouldMove=best?.layout&&(!targeted||shifted||freeRow)
  if(!best||wouldMove||coversWire(part,wires,best.slot)){
    if(beside&&Math.abs(pair.slot[1]-aim)<=gap)return pair
    // The preferred port was outside this gap. Centre the card in the
    // available space instead of pinning it against the nearest edge.
    if(freeRow){
      const slot=openSlot(freeRow,others,view,wires)
      if(slot&&!coversWire(part,wires,slot))return {slot}
    }
    if(beside&&!targeted)return pair
    const slot=openSlot(part,others,view,wires,preferred,guide)
    if(slot)return {slot}
    if(!best)return pair??{slot:null}
  }
  if(!beside||!preferred||Math.abs(pair.slot[1]-aim)>unit)return best
  // Sibling premises and separate goals can share a row without shifting
  // the first branch out of alignment with its socket.
  const aligned=guide?.parallel&&Math.abs(pair.slot[1]-aim)<=gap&&Math.abs(pair.slot[0]-preferred[0])<=part.w*.75
  const pairCost=cost(pair.slot)+obstruction(part,view,wires,pair.slot)
  if(aligned&&pairCost<=score+unit)return pair
  return disrupted&&pairCost+(shifted?gap:part.h)<score?pair:best
}

// Once a row moves, the old SVG still occupies the gap we just opened.
// Sample the curves at their proposed endpoints without changing the DOM.
function movedWires(leads,cards,moved,axis,z){
  const shift=new Map(cards.filter(c=>moved.has(c.id)).map(c=>[c.id,moved.get(c.id)[1]-c[axis]]))
  const position=p=>({...p,[axis]:p[axis]+(shift.get(p.key.split('.')[0])??0)})
  const points=[]
  const boxes=cards.map(c=>moved.has(c.id)?{...c,[axis]:moved.get(c.id)[1]}:c)
  for(const [source,sink] of leads){
    const {x,y}=position(source),{x:u,y:v}=position(sink)
    let start=[x,y]
    for(const h of cable(start,[u,v],axis==='y',boxes)){
      const end=h.slice(4)
      const distance=Math.hypot(end[0]-start[0],end[1]-start[1])+Math.hypot(h[0]-start[0],h[1]-start[1])
      const steps=Math.max(1,Math.ceil(distance*z/6))
      for(let i=0;i<=steps;i++){
        const [px,py]=bezier(start,h,end,i/steps)
        points.push({x:px,y:py})
      }
      start=end
    }
  }
  return points
}

// Look between the inferred endpoints first. Rotate the desktop onto the
// same axis so inserting a column uses the same spacing rules as a phone row.
export function directedSlot(part,others,view,wires,anchor,guide,phone){
  const {primary,matches,explicit}=anchor.intent
  if(!matches.length&&!others.some(c=>c.id?.startsWith('t')))return null
  const axis=phone?'y':'x',cross=phone?'x':'y'
  const lo=phone?'top':'left',hi=phone?'bottom':'right'
  const width=phone?'w':'h',height=phone?'h':'w'
  const gap=phone?part.gapY:part.gapX
  const half=part[height]/2
  const cards=others.filter(c=>c.id)
  const distance=c=>Math.ceil(half+c[height]/2)+gap
  const before=new Set(),after=new Set()
  for(const p of matches){
    // Do not let a second guess force the chosen port to wire backwards.
    const ordered=p.input===primary.input||(p.input?p.along>primary.along:p.along<primary.along)
    if(p===primary||ordered&&p.known&&p.visible&&!explicit&&p.node!==anchor.peer){
      const group=p.input?after:before
      group.add(p.node)
    }
  }
  for(const c of cards)if(c.id.startsWith('t'))after.add(c.id)
  const upstream=cards.filter(c=>before.has(c.id))
  const downstream=cards.filter(c=>after.has(c.id))
  const start=Math.max(part[lo],...upstream.map(c=>c[axis]+distance(c)))
  const end=Math.min(part[hi],...downstream.map(c=>c[axis]-distance(c)))
  const peer=cards.find(c=>c.id===anchor.peer)
  const lane={...part,[lo]:start,[hi]:end}
  if(peer){
    const edge=anchor.side<0?(phone?'right':'bottom'):(phone?'left':'top')
    const limit=anchor.side<0?(phone?'left':'top'):(phone?'right':'bottom')
    const boundary=peer[cross]+anchor.side
    if(anchor.side*(part[limit]-boundary)>=0)lane[edge]=boundary
  }
  const free=openSlot(lane,others,view,wires,guide.aim,guide)
  if(free&&!coversWire(part,wires,free))return {slot:free}

  // Open only the missing space. Borrow visible slack before extending
  // the page, stop at the first untouched row and preserve branch order.
  const extent={left:-Infinity,right:Infinity,top:view[lo],bottom:part[hi]}
  const rows=flowRows(cards.map(c=>({id:c.id,x:c[cross],y:c[axis],w:c[width],h:c[height],
    top:c[lo],bottom:c[hi]})),extent)
  // A new local parameter can share the abstraction's row. Keep the
  // parameter upstream while opening space in front of the chosen input.
  if(primary.input){
    const index=rows.findIndex(r=>r.cards.some(c=>c.id===primary.node))
    const row=rows[index]
    if(row?.cards.some(c=>terminalDirection(c.id)<0)){
      const inputs=row.cards.filter(c=>terminalDirection(c.id)<0)
      const rest=row.cards.filter(c=>terminalDirection(c.id)>=0)
      rows.splice(index,1,...flowRows(inputs,extent),...flowRows(rest,extent))
    }
  }
  slack(rows,-1,gap)
  // Count the available space on screen separately from the board limits.
  const visible=rows.map(r=>({...r,down:Math.min(r.down,Math.max(0,Math.floor(view[hi]-r.bottom)))}))
  slack([...visible].reverse(),1,gap)
  slack([...rows].reverse(),1,gap)
  const first=rows.findLastIndex(r=>r.cards.some(c=>before.has(c.id)))+1
  const last=rows.findIndex(r=>r.cards.some(c=>after.has(c.id)))
  const aim=guide.aim[phone?1:0]
  let best=null,score=Infinity
  for(let i=first;i<=(last<0?rows.length:last);i++){
    const a=rows[i-1],b=rows[i]
    const min=a?Math.ceil(a.bottom+half+gap):part[lo]
    const max=b?Math.floor(b.top-half-gap):part[hi]
    const low=Math.max(part[lo],min-(a?.up??0))
    const high=Math.min(part[hi],max+(b?.down??0))
    if(low>high)continue
    const near=Math.max(Math.min(min,max),Math.min(Math.max(min,max),aim))
    const inView=b?max+visible[i].down:view[hi]-half
    const y=Math.min(high,Math.max(low,Math.round(Math.min(near,inView))))
    const moved=new Map()
    spread(rows.slice(0,i).reverse(),-1,y-half,gap,moved)
    spread(rows.slice(i),1,y+half,gap,moved)
    const obstacles=others.map(c=>moved.has(c.id)?{...c,[axis]:moved.get(c.id)[1]}:c)
    const bounds={...view,[lo]:y-half,[hi]:y+half}
    const leads=anchor.intent.leads
    const samples=moved.size&&leads?.length?movedWires(leads,cards,moved,axis,view.z):wires
    const slot=openSlot({...lane,[lo]:y,[hi]:y},obstacles,bounds,samples,guide.aim,guide)
    if(!slot)continue
    const travel=Math.max(0,min-y,y-max)
    const scroll=Math.max(0,view[lo]+half-y,y+half-view[hi])
    const cost=guide.cost(...slot)+travel+scroll*2+(coversWire(part,samples,slot)?part[height]*2:0)
    if(cost>=score)continue
    const layout=new Map(obstacles.filter(c=>c.id).map(c=>[c.id,[c.x,c.y]]))
    layout.set(part.id,slot)
    best={slot,layout}
    score=cost
  }
  return best??(free?{slot:free}:null)
}
