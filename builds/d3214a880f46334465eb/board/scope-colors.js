// Use the binder's identity, never its position or the displayed hypothesis name.
const hues=[268,174,29,333,209,93]
export function scopeColors(nodes,locals,previous=new Map()){
  const owners=nodes.filter(n=>n.kind==='bind').map(n=>n.id)
  const byOwner=new Map(owners.filter(id=>previous.has(id)).map(id=>[id,previous.get(id)]))
  const used=new Set(byOwner.values())
  for(const id of owners){
    if(byOwner.has(id))continue
    let hue=hues.find(h=>!used.has(h))
    if(hue===undefined){
      hue=58
      while(used.has(hue))hue=(hue+137.508)%360
    }
    byOwner.set(id,hue)
    used.add(hue)
  }
  const byLocal=new Map(locals.map(([key,l])=>[key,byOwner.get(l.owner)]))
  return {byOwner,byLocal}
}
