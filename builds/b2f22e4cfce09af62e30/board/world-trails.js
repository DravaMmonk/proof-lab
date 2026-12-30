import {landmarks} from '../course/landmarks.js'

// Travel follows the prerequisite graph. It must never grant an output or
// turn a teaching dependency into an evidence wire.
export function worldTrails(lessons,byLevel,tiles,root,w,h){
  const distance=(a,b)=>Math.hypot((a.x-b.x)/w,(a.y-b.y)/h)
  const ready=t=>t.status==='ready'
  const core=new Set([root.index,...lessons[root.index].ancestors])
  const homes=new Map(lessons.map((l,i)=>[l.id,byLevel[i].at(-1)]))
  const open=tiles.filter(ready)
  for(const t of tiles){
    const level=lessons[t.index]
    t.core=core.has(t.index)
    t.parents=t.step?[byLevel[t.index][t.step-1]]:level.requires.map(i=>byLevel[i].at(-1))
    for(const parent of t.parents)parent.children.push(t)
    t.paths=t.parents.filter(p=>distance(t,p)<=1.85)
    t.frontier=t.status==='locked'&&t.parents.some(p=>p.status!=='locked')
    if(t.status==='locked')continue
    if(t.step===t.parts-1)t.landmark=landmarks.get(level.id)
    if(level.config.revisit){
      t.origin=homes.get(level.config.revisit)
      t.origin.returns.push(t)
    }
  }

  // Backtrack to the closest junction with an unvisited exit. Recomputing
  // from the player's work keeps this valid after switching profiles or
  // repairing a broken dependency, even after a jump across the map.
  function junction(tile){
    const trail=new Set(tile.parents)
    for(const t of trail){
      if(t.status!=='done')continue
      if(t.children.some(c=>c!==tile&&ready(c)))return t
      for(const p of t.parents)trail.add(p)
    }
  }
  function directions(tile,unveiled=[]){
    if(!tile||tile.status==='locked')return []
    const routes=new Map()
    function add(t,kind){
      if(t&&t!==tile&&t.status!=='locked'&&!routes.has(t))routes.set(t,{other:t,kind})
    }
    const nearest=(a,b)=>distance(tile,a)-distance(tile,b)
    const direct=[...new Set([...unveiled,...tile.children])].filter(ready).sort(nearest)
    for(const t of direct)if(t.index===tile.index)add(t,'step')
    for(const t of direct)if(t.origin)add(t,'revisit')
    for(const t of tile.returns)if(ready(t))add(t,'revisit')
    // A path that ends at a partially completed merge points to the other
    // entrance. Reveal only the reachable prerequisite, never the new puzzle.
    for(const t of tile.children)if(t.status==='locked'&&t.paths.includes(tile))
      for(const p of t.paths)if(p.index!==tile.index)add(byLevel[p.index].find(ready),'merge')
    for(const t of direct)add(t,t.paths.includes(tile)?'trail':'far')
    add(tile.origin,'origin')
    const fork=junction(tile)
    add(fork,'fork')
    const others=open.filter(t=>t!==tile&&!routes.has(t)).sort(nearest)
    add(others.find(t=>t.core),'center')
    add(others.find(t=>t.origin),'revisit')
    add(others.find(t=>t.landmark),'landmark')
    for(const t of others.slice(0,3))add(t,distance(tile,t)<3?'near':'far')
    if(!open.length){
      const unsolved=tiles.filter(t=>t!==tile&&t.alternate&&!t.paired).sort(nearest)
      for(const t of unsolved.slice(0,2))add(t,'other')
    }
    return [...routes.values()]
  }
  return {directions,junction,distance}
}

// Each visible ring represents a particular card or goal. A multi-use
// result can lead to several distinct boards through the same ring.
export function portalAt(tile,diagram,x,y,zoom){
  if(!tile||tile.status==='locked'||zoom<.34)return
  let best,limit=16/zoom
  for(const card of diagram.cards){
    if(!card.portal)continue
    const d=Math.hypot(x-card.x-card.w*.39,y-card.y+card.h*.46)
    if(d<limit){best=card;limit=d}
  }
  if(!best)return
  return {card:best,inputs:tile.inputs.filter(e=>e.card===best),uses:tile.uses.filter(e=>e.goal===best.id)}
}
