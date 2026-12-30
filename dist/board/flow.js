import {openingSize} from '../ui/viewport.js'

// Both rendering and speculative placement use the same cubic handles.
export function wireBend(x,y,u,v,phone){
  return phone?[0,Math.abs(y-v)*.51]:[Math.abs(x-u)*.51,0]
}

// Only inspect wires the player has already drawn. Each layer is a set of
// independent cards, ordered by the input slots of the layer that uses them.
function flowOrder(cards,links){
  const map=new Map(cards.map(c=>[c.id,c]))
  const inputs=new Map(cards.map(c=>[c.id,[]]))
  for(const [key,source] of Object.entries(links)){
    const [to,i]=key.split('.')
    if(map.has(source)&&inputs.has(to))inputs.get(to)[+i]=source
  }
  const levels=new Map(),order=new Map()
  function visit(id,depth){
    if(!order.has(id))order.set(id,order.size)
    if((levels.get(id)??-1)>=depth)return
    levels.set(id,depth)
    inputs.get(id).forEach(src=>visit(src,depth+1))
  }
  for(const {id} of cards)if(id.startsWith('t'))visit(id,0)
  for(const {id} of cards)if(id.startsWith('p')&&!levels.has(id))visit(id,1)
  return {levels,order}
}
// Keep wire order. Among equally short wraps, balance the unused space
// across rows so a wide formula does not strand one card on a line.
function wrapLayer(layer,across,along,space,gap){
  const best=[{rows:[],cost:0}]
  for(let end=1;end<=layer.length;end++){
    let span=0,depth=0
    for(let start=end-1;start>=0;start--){
      span+=across(layer[start])+(start===end-1?0:gap)
      if(span>space&&start<end-1)break
      depth=Math.max(depth,along(layer[start]))
      const {rows,cost}=best[start]
      const score=cost+(space-span)**2
      const prev=best[end]
      if(prev&&(prev.rows.length<=rows.length||prev.rows.length===rows.length+1&&prev.cost<=score))continue
      best[end]={cost:score,rows:[...rows,{cards:layer.slice(start,end),span,depth}]}
    }
  }
  return best[layer.length].rows
}

// Only editable positions have a fixed coordinate limit. A miniature can
// scale down a long imported circuit before drawing it.
export function flowLayout(...options){
  const positions=flowPositions(...options)
  return Object.values(positions).some(p=>p.some(v=>Math.abs(v)>4800))?null:positions
}
export function flowPositions(cards,links,phone,width,top,span,height=520,maxSpan=Infinity){
  const {levels,order}=flowOrder(cards,links)
  const first=1+Math.max(0,...cards.filter(c=>c.id.startsWith('p')).map(c=>levels.get(c.id)))
  const layers=Array.from({length:first+1},()=>[])
  for(const c of cards)layers[terminalDirection(c.id)<0?first:levels.get(c.id)].push(c)
  const across=c=>phone?c.w:c.h,along=c=>phone?c.h:c.w
  const gap=phone?10:32,between=phone?28:96,space=phone?width-32:Math.max(1,height)
  const rows=[]
  for(const [index,layer] of layers.reverse().entries()){
    layer.sort((x,y)=>(order.get(x.id)??999)-(order.get(y.id)??999))
    // Desktop columns can grow vertically. Keep all their sockets accessible.
    const limit=phone?space:layer.reduce((sum,c)=>sum+across(c)+gap,0)
    for(const row of wrapLayer(layer,across,along,limit,gap))rows.push({...row,index})
  }
  const positions={}
  const length=rows.reduce((s,r)=>s+r.depth+between,0)-between
  // Leave room for two tray parts on an empty desktop. Longer proofs
  // grow by their measured columns, not by the width of the monitor.
  const scale=phone?1:Math.max(1,...rows.map(r=>r.span/space))
  const preferred=phone?span:Math.min(span*scale,maxSpan,Math.max(800,length+first*112))
  const extra=Math.max(0,Math.min(9000,preferred)-length)
  const step=extra/first
  let cursor=phone?top+8:-(length+extra)/2
  for(const row of rows){
    const dir=terminalDirection(row.cards[0].id)
    const count=row.cards.length
    // Share the outer lanes across matching input and output banks. Keep
    // middle layers compact and leave a margin for fingers near the edges.
    const pitch=Math.min(phone?174:188,space/count)
    const slack=dir&&count>1?Math.max(0,Math.min(space-row.span,
      pitch*(count-1)+(across(row.cards[0])+across(row.cards.at(-1)))/2-row.span)):0
    let x=-(row.span+slack)/2
    for(const c of row.cards){
      // Face the working area with a straight line of ports, even for
      // mixed-height formulas on phones or mixed-width cards on desktop.
      const center=cursor+row.index*step+row.depth/2-dir*(row.depth-along(c))/2
      const coord=[Math.round(x+across(c)/2),Math.round(center)]
      positions[c.id]=phone?coord:coord.reverse()
      x+=across(c)+gap+slack/Math.max(1,count-1)
    }
    cursor+=row.depth+between
  }
  return positions
}

// Only the fixed terminals determine the width budget. A local assumption
// appears in free space and must not shrink the givens when it is revealed.
export function terminalColumns({given,goals}){
  const columns=n=>n?Math.ceil(n/Math.ceil(n/3)):1
  return {inputs:columns(given.length),outputs:columns(goals.length)}
}

// A phone page wraps at its visible width. More rows extend the page
// vertically instead of reducing every card to fit a single screen.
export const phoneMinZoom=.85
export function portraitLayout(cards,links,width,top,span,z=phoneMinZoom){
  return flowLayout(cards,links,true,(width-32)/z+32,top,span/phoneMinZoom-8)
}
// At the reference viewport the sidebar uses its 300px lower bound.
// Keep the same 42px margins on both sides of the working area.
export const deskMargin=42
export const openingWidth=openingSize.desk.width-300-2*deskMargin

// Reference portrait chrome: header, toolbar with its two margins, socket
// clearance, dock (including bottom padding), and optionally the open tray.
export function openingHeight(mission,tray){
  return openingSize.phone.height-54-(10+10+44)-(24+20)-65-(tray?80+8:0)-Math.min(mission,openingSize.phone.height/4)-1
}
export function openingPortrait(cards,links,width,top,space,z,limit){
  const span=Math.min(space,limit)
  const pos=portraitLayout(cards,links,width,top,span,z)
  if(!pos||space<=span)return pos
  // Wrapped rows can already exceed the reference height. Never push
  // their first row down when the page needs to scroll.
  const bottom=Math.max(top,...cards.map(c=>pos[c.id][1]+c.h/2))
  const offset=Math.max(0,Math.floor(Math.min((space-span)/phoneMinZoom,space/z-(bottom-top))/2))
  for(const xy of Object.values(pos))xy[1]+=offset
  return pos
}
export function phoneEdge(width,cardWidth,z){
  return Math.max(0,Math.floor((width/2-8)/z-cardWidth/2))
}
// A panel may have closed since the last gesture. Allow a pan to start
// there and move back into range without snapping on the first pixel.
export function phoneScroll(y,top,space,height,z,origin=top){
  const overflow=Math.max(0,height*z-space)
  return Math.max(Math.min(top-overflow,origin),Math.min(Math.max(top,origin),y))
}

// Swap axes so both layouts search from the input side toward the goals.
export function desktopTrayLayout(cards,id,height,anchor){
  const rotated=cards.map(c=>{
    const edge=Math.max(0,Math.floor((height-c.h)/2))
    return {id:c.id,x:c.y,y:c.x,w:c.h,h:c.w,gapX:c.gapY,gapY:c.gapX,
      left:c.id===id?-edge:c.top,right:c.id===id?edge:c.bottom,top:c.left,bottom:c.right}
  })
  const part=rotated.find(c=>c.id===id)
  const layout=trayLayout(rotated,id,-Math.ceil(part.h/2),anchor)
  if(layout)for(const point of layout.values())point.reverse()
  return layout
}

// Keep the same flow direction for a vertical board and a rotated desktop.
export function trayLayout(cards,id,defaultTop,anchor){
  const added=cards.find(c=>c.id===id)
  const existing=cards.filter(c=>c!==added)
  const inputs=existing.filter(c=>/^[sl]/.test(c.id))
  const goals=existing.filter(c=>c.id.startsWith('t'))
  const gap=c=>Math.ceil((c.h+added.h)/2)+added.gapY
  const start=inputs.length?Math.min(...inputs.map(c=>c.y+gap(c))):defaultTop+Math.ceil(added.h/2)
  const target=anchor&&existing.find(c=>c.id===anchor.id)
  const before=target&&anchor.before
  const top=Math.max(added.top,target&&!before?target.y+gap(target):start)
  const bottom=before?target.y-gap(target):Math.min(added.bottom,...goals.map(c=>c.y-gap(c)))
  let x=target?Math.round(anchor.cross):0
  if(before&&anchor.side)x=anchor.side*Math.max(anchor.side*x,Math.ceil((added.w+added.gapX)/2))
  const part={...added,x,y:before?Math.max(top,bottom):top,top,firstRow:!target}
  let layout=placeCards([...existing,{...part,bottom}])
  // Prefer sharing the other branch's row over opening an extra row.
  const peer=before&&existing.find(c=>c.id===anchor.peer&&c.id.startsWith('p'))
  if(!layout&&peer&&peer.y>=top&&peer.y<=bottom){
    const dx=Math.ceil((peer.w+part.w)/2)+part.gapX
    const u=Math.max(part.left,Math.min(part.right,x))
    const v=u-anchor.side*dx
    if(v>=peer.left&&v<=peer.right){
      const rest=existing.filter(c=>c!==peer)
      layout=placeCards([...rest,{...peer,left:v,right:v,top:peer.y,bottom:peer.y},
        {...part,left:u,right:u,top:peer.y,bottom:peer.y}])
    }
  }
  if(!layout&&before){
    // Insert a row and preserve the relative positions of downstream cards.
    const earlier=existing.filter(c=>inputs.includes(c)||c.y<target.y&&!goals.includes(c))
    const slot=freePosition(part,earlier)
    if(!slot)return null
    const shift=Math.max(0,slot[1]+gap(target)-target.y)
    const later=existing.filter(c=>!earlier.includes(c)).map(c=>({...c,y:c.y+shift,top:c.y+shift}))
    layout=placeCards([...earlier,{...part,x:slot[0],y:slot[1]},...later])
  }else if(!layout){
    const earlier=existing.filter(c=>!goals.includes(c))
    const later=goals.map(c=>({...c,top:c.y,after:id,offset:gap(c)}))
    layout=placeCards([...earlier,part,...later])
  }
  return layout
}

// The active card stays independent. Every other connected component moves
// by one shared offset, including branches and wires to the board terminals.
function linkedGroups(cards,links,anchors){
  const groups=new Map(cards.map(c=>[c.id,[c]]))
  for(const [socket,source] of Object.entries(links)){
    const target=socket.split('.')[0]
    if(anchors.has(source)||anchors.has(target))continue
    const a=groups.get(source),b=groups.get(target)
    if(!a||!b||a===b)continue
    for(const c of b){a.push(c);groups.set(c.id,a)}
  }
  return [...new Set(cards.map(c=>groups.get(c.id)))]
}

// Inputs yield upstream and goals downstream along the board flow.
export function terminalDirection(id){
  return id[0]==='t'?1:id[0]==='s'||id[0]==='l'?-1:0
}

export function resizeAnchors(cards,previous){
  const grown=new Set()
  let changed=false
  for(const {id,w,h} of cards){
    const old=previous.get(id)
    if(!old||w===old.w&&h===old.h)continue
    changed=true
    if(w>old.w||h>old.h)grown.add(id)
  }
  return changed?grown:null
}
export function spacing(c,p){
  return [Math.ceil((c.w+p.w)/2)+c.gapX,Math.ceil((c.h+p.h)/2)+c.gapY]
}
// Only contact propagates a drag. Settle each wave before testing the next.
export function pushCards(cards,priority){
  const pending=new Map(cards.map(c=>[c.id,c]))
  const ids=priority instanceof Set?priority:new Set([priority])
  const queue=cards.filter(c=>ids.has(c.id)),fixed=[],result=new Map()
  for(const id of ids)pending.delete(id)
  for(const card of queue){
    const direction=priority===card.id?0:terminalDirection(card.id)
    let placed
    if(direction){
      const horizontal=card.flowAxis==='x'
      const x=Math.max(card.left,Math.min(card.right,card.x))
      const y=Math.max(card.top,Math.min(card.bottom,card.y))
      const lane=horizontal?{...card,top:y,bottom:y}:{...card,left:x,right:x}
      const edge=horizontal?(direction<0?'right':'left'):(direction<0?'bottom':'top')
      placed=placeCards([{...lane,[edge]:horizontal?x:y}],fixed)??placeCards([lane],fixed)
    }else placed=placeCards([card],fixed)
    if(!placed)return null
    const [x,y]=placed.get(card.id)
    result.set(card.id,[x,y])
    for(const c of pending.values()){
      const [dx,dy]=spacing(c,card)
      if(Math.abs(x-c.x)>=dx||Math.abs(y-c.y)>=dy)continue
      pending.delete(c.id)
      queue.push(c)
    }
  }
  // A resize can also reveal new assumptions or change the viewport bounds.
  if(priority instanceof Set){
    const rest=placeCards([...pending.values()],fixed)
    if(!rest)return null
    for(const [id,xy] of rest)result.set(id,xy)
  }else for(const c of pending.values())result.set(c.id,[c.x,c.y])
  return result
}
export function separateCards(cards,priority,links={}){
  if(priority instanceof Set&&cards[0]?.flowAxis==='y'){
    // A phone page can grow downwards. Settle the original rows first so
    // a widened formula cannot push an input past the top of the page.
    const ordered=[...cards].sort((a,b)=>a.y-b.y||a.x-b.x)
    const settle=rows=>placeCards(rows.map((c,i)=>({...c,top:Math.max(c.top,c.y),
      after:rows[i-1]?.id,offset:0})))
    const layout=settle(ordered)
    if(layout)return layout
    // At the page limit use available space above, in the same row order.
    const upward=settle(ordered.reverse().map(c=>({...c,y:-c.y,top:-c.bottom,bottom:-c.top})))
    if(upward)for(const xy of upward.values())xy[1]=-xy[1]
    return upward
  }
  if(priority instanceof Set)return pushCards(cards,priority)
  const anchors=new Set(priority?[priority]:[])
  const groups=anchors.size?linkedGroups(cards,links,anchors):cards.map(c=>[c])
  groups.sort(([a],[b])=>Number(anchors.has(b.id))-Number(anchors.has(a.id)))
  // A narrow phone may need to pack from one edge to fit a long proof.
  return placeGroups(groups,anchors,false)??placeGroups(groups,anchors,true)
}
// A newly revealed assumption must fit without displacing the existing proof.
export function freePosition(card,occupied){
  if(card.left>card.right||card.top>card.bottom)return null
  return placeCards([card],[...occupied])?.get(card.id)
}
function placeCards(cards,fixed=[]){
  return placeGroups(cards.map(c=>[c]),new Set(),false,fixed)
}
function placeGroups(groups,anchors,compact,fixed=[]){
  const result=new Map()
  for(const group of groups){
    const card=group[0]
    let {left,right,top,bottom}=card
    if(card.after)top=Math.max(top,result.get(card.after)[1]+card.offset)
    // Search in the first member's coordinates. Intersect the movement
    // limits of all members, but keep empty space between them available.
    const blocks=[]
    for(const c of group){
      const ox=c.x-card.x,oy=c.y-card.y
      left=Math.max(left,c.left-ox)
      right=Math.min(right,c.right-ox)
      top=Math.max(top,c.top-oy)
      bottom=Math.min(bottom,c.bottom-oy)
      for(const p of fixed){
        const [dx,dy]=spacing(c,p)
        blocks.push({l:Math.floor(p.x-ox-dx),r:Math.ceil(p.x-ox+dx),
          t:Math.floor(p.y-oy-dy),b:Math.ceil(p.y-oy+dy)})
      }
    }
    if(left>right||top>bottom)return null
    const pack=compact&&!anchors.has(card.id)
    const x=pack?left:Math.max(left,Math.min(right,card.x))
    const y=pack?top:Math.max(top,Math.min(bottom,card.y))
    let best=null,distance=Infinity
    function consider(u,v){
      if(v<top||v>bottom)return
      const d=(u-x)**2+(v-y)**2
      const compareRows=card.firstRow&&best&&v!==best[1]
      if(compareRows?v<best[1]:d<distance){best=[u,v];distance=d}
    }
    const columns=new Set([x])
    for(const b of blocks){columns.add(b.r);columns.add(b.l)}
    for(const u of columns){
      if(u<left||u>right||(!card.firstRow&&(u-x)**2>=distance))continue
      const spans=blocks.filter(b=>b.l<u&&u<b.r).sort((a,b)=>a.t-b.t)
      let low=top
      for(const b of spans){
        if(low<=b.t)consider(u,Math.max(low,Math.min(y,b.t)))
        low=Math.max(low,b.b)
      }
      consider(u,Math.max(low,y))
    }
    if(!best)return null
    for(const c of group){
      const u=c.x+(best[0]-card.x),v=c.y+(best[1]-card.y)
      result.set(c.id,[u,v])
      fixed.push({x:u,y:v,w:c.w,h:c.h})
    }
  }
  return result
}

// Coordinates are local to the visible canvas, independent of zoom and pan.
// Prefer the bottom centre. When manually moved, slide along the nearer
// edge of the fixed actions and verification button.
export function trayLocation(area, width, height, target){
  const {w,h,top,runLeft,runTop,actions}=area
  const right=w-width-16,bottom=h-height-16
  const limitX=Math.min(runLeft,actions?.left??runLeft)-width-12
  const limitY=Math.min(runTop,actions?.top??runTop)-height-12
  const clamp=(n,min,max)=>Math.max(min,Math.min(n,max))
  const center=(w-width)/2
  let x=clamp(target?.x??(limitX>=16?Math.min(center,limitX):center),16,right)
  let y=clamp(target?.y??bottom,top,bottom)
  if(x>limitX&&y>limitY){
    if(limitX>=16&&x-limitX<=y-limitY)x=limitX
    else y=limitY
  }
  return {x,y}
}
