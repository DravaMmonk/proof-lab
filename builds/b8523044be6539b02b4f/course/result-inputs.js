// Replace a former nullary theorem block with its original evidence input.
// The same substitution runs when building the course and loading old work.
export function resultInputs(board,inputs){
  if(!inputs?.some(g=>g.priorRule)||!Array.isArray(board?.nodes)||!board.links||!board.pos)return board
  const pins=new Map(inputs.filter(g=>g.priorRule).map(g=>[g.priorRule,g.id]))
  const old=new Map()
  for(const n of board.nodes)if(pins.has(n?.kind))old.set(n.id,pins.get(n.kind))
  if(!old.size)return board
  const next=structuredClone(board)
  next.nodes=next.nodes.filter(n=>!old.has(n?.id))
  for(const [pin,src] of Object.entries(next.links))if(old.has(src))next.links[pin]=old.get(src)
  for(const layout of Object.values(next.pos))for(const [id,input] of old){
    if(!layout?.[id])continue
    layout[input]??=layout[id]
    delete layout[id]
  }
  return next
}
