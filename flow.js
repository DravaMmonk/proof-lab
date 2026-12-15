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
