// Only inspect wires the player has already drawn. Each layer is a set of
// independent cards, ordered by the input slots of the layer that uses them.
export function flowLayout(cards,links,phone,width,top){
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
export function desktopTrayLayout(cards,id,height){
  const rotated=cards.map(c=>{
    const edge=Math.max(0,Math.floor((height-c.h)/2))
    return {id:c.id,x:c.y,y:c.x,w:c.h,h:c.w,gapX:c.gapY,gapY:c.gapX,
      left:c.id===id?-edge:c.top,right:c.id===id?edge:c.bottom,top:c.left,bottom:c.right}
  })
  const part=rotated.find(c=>c.id===id)
  const layout=trayLayout(rotated,id,-Math.ceil(part.h/2))
  if(layout)for(const point of layout.values())point.reverse()
  return layout
}

// Fill a gap before the goals. If none fits, let the goals move down.
export function trayLayout(cards,id,defaultTop){
  const added=cards.find(c=>c.id===id)
  const inputs=cards.filter(c=>/^[sl]/.test(c.id))
  const goals=cards.filter(c=>c.id.startsWith('t'))
  const existing=cards.filter(c=>c!==added)
  const start=inputs.length?Math.min(...inputs.map(c=>c.y+Math.ceil((c.h+added.h)/2)+added.gapY)):defaultTop+Math.ceil(added.h/2)
  const top=Math.max(added.top,start)
  const bottom=Math.min(added.bottom,...goals.map(c=>Math.floor(c.y-added.h/2)))
  const part={...added,x:0,y:top,top,firstRow:true}
  const layout=placeCards([...existing,{...part,bottom}],null,false)
  if(layout)return layout
  const upstream=existing.filter(c=>!goals.includes(c))
  const downstream=goals.map(c=>({...c,top:c.y,after:id,offset:Math.ceil((c.h+added.h)/2)+c.gapY}))
  return separateCards([...upstream,part,...downstream])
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
