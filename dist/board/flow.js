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
export function starterOrder(nodes,links){
  const {levels}=flowOrder(nodes,links)
  return nodes.slice().sort((a,b)=>levels.get(b.id)-levels.get(a.id)||Number(a.kind==='bind')-Number(b.kind==='bind'))
}
export function flowLayout(cards,links,phone,width,top){
  const {levels,order}=flowOrder(cards,links)
  const first=1+Math.max(0,...cards.filter(c=>c.id.startsWith('p')).map(c=>levels.get(c.id)))
  const layers=Array.from({length:first+1},()=>[])
  for(const c of cards)layers[levels.get(c.id)??first].push(c)
  const gap=phone?18:32,space=phone?width-22:Infinity
  const across=c=>phone?c.w:c.h,along=c=>phone?c.h:c.w
  const rows=[]
  for(const layer of layers.reverse()){
    let row
    for(const c of layer.sort((x,y)=>(order.get(x.id)??999)-(order.get(y.id)??999))){
      if(!row||row.span+gap+across(c)>space){
        row={cards:[],span:0,depth:0};rows.push(row)
      }
      row.span+=across(c)+(row.cards.length?gap:0)
      row.depth=Math.max(row.depth,along(c))
      row.cards.push(c)
    }
  }
  const positions={},between=phone?44:96
  const length=rows.reduce((s,r)=>s+r.depth+between,0)-between
  let cursor=phone?top+8:-length/2
  for(const row of rows){
    let x=-row.span/2
    for(const c of row.cards){
      const coord=[Math.round(x+across(c)/2),Math.round(cursor+row.depth/2)]
      if(coord.some(v=>Math.abs(v)>4800))return null
      positions[c.id]=phone?coord:coord.reverse()
      x+=across(c)+gap
    }
    cursor+=row.depth+between
  }
  return positions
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
  const local=cards.find(c=>c.id==='l'+id.slice(1))
  const existing=cards.filter(c=>c!==added&&c!==local)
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
  let layout=placeCards([...existing,{...part,bottom}],null,false)
  // Prefer sharing the other branch's row over opening an extra row.
  const peer=before&&existing.find(c=>c.id===anchor.peer&&c.id.startsWith('p'))
  if(!layout&&peer&&peer.y>=top&&peer.y<=bottom){
    const dx=Math.ceil((peer.w+part.w)/2)+part.gapX
    const u=Math.max(part.left,Math.min(part.right,x))
    const v=u-anchor.side*dx
    if(v>=peer.left&&v<=peer.right){
      const rest=existing.filter(c=>c!==peer)
      layout=placeCards([...rest,{...peer,left:v,right:v,top:peer.y,bottom:peer.y},
        {...part,left:u,right:u,top:peer.y,bottom:peer.y}],null,false)
    }
  }
  if(!layout&&before){
    // Insert a row and preserve the relative positions of downstream cards.
    const earlier=existing.filter(c=>inputs.includes(c)||c.y<target.y&&!goals.includes(c))
    const slot=freePosition(part,earlier)
    if(!slot)return null
    const shift=Math.max(0,slot[1]+gap(target)-target.y)
    const later=existing.filter(c=>!earlier.includes(c)).map(c=>({...c,y:c.y+shift,top:c.y+shift}))
    layout=placeCards([...earlier,{...part,x:slot[0],y:slot[1]},...later],null,false)
  }else if(!layout){
    const earlier=existing.filter(c=>!goals.includes(c))
    const later=goals.map(c=>({...c,top:c.y,after:id,offset:gap(c)}))
    layout=placeCards([...earlier,part,...later],null,false)
  }
  if(layout&&local){
    const occupied=[...existing,added].map(c=>{
      const [x,y]=layout.get(c.id)
      return {...c,x,y}
    })
    const pos=freePosition(local,occupied)
    if(!pos)return null
    layout.set(local.id,pos)
  }
  return layout
}

// Reserve the drop first. Search the edges of occupied rectangles for
// the closest free centre; every candidate respects the mobile side rails.
export function separateCards(cards,priority){
  // A centre column can block both sides on a narrow phone. When it fills
  // the board, pack from one edge, keeping the requested drop fixed.
  return placeCards(cards,priority,false)??placeCards(cards,priority,true)
}
// A newly revealed assumption must fit without displacing the existing proof.
export function freePosition(card,occupied){
  if(card.left>card.right||card.top>card.bottom)return null
  return placeCards([card],null,false,[...occupied])?.get(card.id)
}
function placeCards(cards,priority,compact,fixed=[]){
  const result=new Map()
  const order=cards.slice().sort((a,b)=>Number(b.id===priority)-Number(a.id===priority))
  for(const card of order){
    const {id,w,h,left,right,bottom}=card
    const top=card.after?Math.max(card.top,result.get(card.after)[1]+card.offset):card.top
    const pack=compact&&id!==priority
    const x=pack?left:Math.max(left,Math.min(right,card.x))
    const y=pack?top:Math.max(top,Math.min(bottom,card.y))
    const blocks=fixed.map(p=>{
      const dx=Math.ceil((w+p.w)/2)+card.gapX,dy=Math.ceil((h+p.h)/2)+card.gapY
      return {l:Math.floor(p.x-dx),r:Math.ceil(p.x+dx),t:Math.floor(p.y-dy),b:Math.ceil(p.y+dy)}
    })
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
    result.set(id,best)
    fixed.push({x:best[0],y:best[1],w,h})
  }
  return result
}

// Coordinates are local to the visible canvas, independent of zoom and pan.
// Prefer the bottom centre. When manually moved, slide along the nearer
// edge of the verification button instead of covering it.
export function trayLocation(area, width, height, target){
  const {w,h,top,runLeft,runTop}=area
  const right=w-width-16,bottom=h-height-16
  const limitX=runLeft-width-12,limitY=runTop-height-12
  const clamp=(n,min,max)=>Math.max(min,Math.min(n,max))
  let x=clamp(target?.x??Math.min((w-width)/2,limitX),16,right)
  let y=clamp(target?.y??bottom,top,bottom)
  if(x>limitX&&y>limitY){
    if(limitX>=16&&x-limitX<=y-limitY)x=limitX
    else y=limitY
  }
  return {x,y}
}
