import {spoke,sweep,port} from './wire-shape.js'
import {corridors,simplify} from './world-routing.js'

// Provenance belongs to a particular output, not to a title or to a pair
// of visually similar formulas. A prerequisite never manufactures a proof.
export function connectWorld(map,byTask){
  const groups=new Map()
  for(const tile of map.tiles)tile.related.clear()
  for(const p of map.tasks){
    p.inputs=[];p.uses=[]
    p.exits=[];p.entries=[]
  }
  function group(from,to){
    let targets=groups.get(from)
    if(!targets)groups.set(from,targets=new Map())
    if(!targets.has(to))targets.set(to,[])
    return targets.get(to)
  }
  for(const to of map.tasks){
    for(const card of to.diagram.cards)for(const origin of card.origins){
      const from=byTask.get(origin.level+'@'+origin.task)
      if(from.status!=='done')continue
      const edge={from,to,goal:'t'+(origin.goal??0),card}
      from.uses.push(edge)
      to.inputs.push(edge)
      group(from,to).push(edge)
    }
    if(to.step)group(to.tile.sections[to.step-1],to)
    else for(const parent of to.tile.parents)group(parent.sections.at(-1),to)
  }
  const links=[]
  for(const [from,targets] of groups)for(const [to,edges] of targets){
    const wire=connection(from,to,edges,map.phone)
    from.exits.push(wire);to.entries.push(wire)
    if(from.tile!==to.tile){
      from.tile.related.add(to.tile);to.tile.related.add(from.tile)
    }
    links.push(wire)
  }
  installRoutes(map,map.tasks,links)
}

// Each end fans into one knot before crossing the boundary. Empty-context
// tasks have an entry socket, never a fabricated input or a link to a goal.
function fan(part,ids,out,phone){
  const side=out?1:-1
  const through=phone?part.x:part.y
  const rim=phone?(out?part.bottom:part.top):(out?part.right:part.left)
  const gap=Math.min(...part.diagram.cards.map(c=>phone?side*(rim-c.y)-c.h/2:side*(rim-c.x)-c.w/2))
  const axis=rim-side*Math.min(25,Math.max(6,gap*.36))
  const xy=(v,u)=>phone?[u,v]:[v,u]
  const joint=xy(axis,through)
  const arms=[]
  for(const id of new Set(ids)){
    const card=part.diagram.byId.get(id)
    arms.push(lead(part,card,joint,phone,out))
  }
  return {arms,joint,rim:xy(rim,through)}
}

// Borrowed rules keep all argument sockets. Approach their unused side via
// the outside margin so the provenance lead stays clear of long formulas.
function lead(part,card,joint,phone,out){
  const xy=(v,u)=>phone?[u,v]:[v,u]
  const across=phone?card.x:card.y,along=phone?card.y:card.x
  const sign=out?1:-1
  if(!out&&card.id[0]==='p'){
    const right=across>=(phone?part.x:part.y)
    const pin=xy(along,across+(right?1:-1)*(phone?card.w:card.h)/2)
    const lane=phone?right?part.right-4:part.left+4:right?part.bottom-8:part.top+8
    const path=simplify([pin,xy(along,lane),xy(joint[phone?1:0],lane),joint])
    return {card,pin,line:sweep(path,phone)}
  }
  const pin=card.shared?port(card,out?0:-1,phone):xy(along+sign*(phone?card.h:card.w)/2,across)
  return {card,pin,line:spoke(pin,joint,phone,out)}
}

// During a drag the gutters stay put. Only leads at the moving cards
// need new control points, even on a board used by dozens of other levels.
export function followCards(scene,positions){
  const {center,phone}=scene
  const changed=new Set()
  for(const card of center.diagram.cards){
    const point=positions?.get(card.id)
    const x=point?point.x-center.u:card.dx,y=point?point.y-center.v:card.dy
    if(x===card.x&&y===card.y)continue
    card.x=x;card.y=y
    changed.add(card)
  }
  if(!changed.size)return false
  for(const w of [...scene.links,...scene.stubs]){
    const out=w.from===center,fan=out?w.start:w.end
    for(const [i,{card}] of fan.arms.entries())if(changed.has(card)){
      fan.arms[i]=lead(center,card,fan.joint,phone,out)
      w.ink=null
    }
  }
  return true
}

export function connection(from,to,edges,phone){
  const solid=edges.length>0
  const sources=solid?edges.map(e=>e.goal):from.diagram.cards.filter(c=>c.id[0]==='t').map(c=>c.id)
  const inputs=solid?edges.map(e=>e.card.id):to.diagram.cards.filter(c=>c.id[0]==='s'&&!c.origins.length).map(c=>c.id)
  const start=fan(from,sources,true,phone),end=fan(to,inputs,false,phone)
  return {from,to,solid,edges,start,end}
}

export function installRoutes(map,parts,links){
  let route
  map.links=links
  const joints=new Map()
  for(const w of links)for(const fan of [w.start,w.end]){
    const key=fan.joint.join(',')
    if(joints.has(key))joints.get(key).shared=fan.shared=true
    else joints.set(key,fan)
  }
  map.route=wire=>{
    if(!wire.line){
      route??=corridors(parts,map.phone)
      const {start,end,from,to}=wire
      wire.waypoints=simplify([start.rim,...route(from,to),end.rim])
      wire.cross=sweep(wire.waypoints,map.phone)
      wire.line=[start.joint,...wire.cross,end.joint]
    }
    return wire.line
  }
}

// A reusable rule still has its own argument sockets. Only an explicit
// result input can take the physical place of the producing output card.
export function sharedCards(a,b){
  const forward=b.inputs.filter(e=>e.from===a&&e.card.id[0]==='s').map(e=>[e.goal,e.card.id])
  const reverse=a.inputs.filter(e=>e.from===b&&e.card.id[0]==='s').map(e=>[e.card.id,e.goal])
  const pairs=[],used=new Set()
  for(const [before,after] of [...forward,...reverse]){
    if(used.has(before)||pairs.some(p=>p[1]===after))continue
    used.add(before)
    pairs.push([before,after])
  }
  return pairs
}
