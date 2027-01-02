// Evidence is indexed by the exact submitted task and output. It is never
// promoted to a travel edge, even for an optional solution on another trail.
export function connectTask(to,byTask){
  for(const from of new Set(to.inputs.map(e=>e.from)))from.uses=from.uses.filter(e=>e.to!==to)
  for(const {from} of to.entries)from.exits=from.exits.filter(w=>w.to!==to)
  to.inputs=[]
  to.entries=[]
  const parents=to.step?[to.tile.sections[to.step-1]]:to.tile.parents.map(p=>p.sections.at(-1))
  for(const card of to.diagram.cards)for(const origin of card.origins){
    const from=byTask.get(origin.level+'@'+origin.task)
    if(from.status!=='done')continue
    const edge={from,to,goal:'t'+(origin.goal??0),card}
    from.uses.push(edge)
    to.inputs.push(edge)
  }
  for(const from of parents){
    const wire=connection(from,to,to.inputs.filter(e=>e.from===from))
    from.exits.push(wire)
    to.entries.push(wire)
  }
}

export function connection(from,to,edges){
  return {from,to,edges,solid:!!edges.length}
}

// A corner is not an entrance. Find a real shared length of the two
// contours, even if a tall proof made their common side a staircase.
export function doorway(a,b,aligned=false){
  let widest,nearest
  // Facing sides are aligned by packWorld and by the local projection.
  // A long return along a staircase may have only a pixel of room behind
  // it. It is not a door to the next column.
  const normal=a.x===b.x?1:0
  const toward=Math.sign(normal?b.y-a.y:b.x-a.x)
  for(const [i,p] of a.border.entries()){
    const q=a.border.at(i-1)
    const axis=p[0]===q[0]?0:1,along=1-axis
    const sign=Math.sign(p[along]-q[along])*(axis?1:-1)
    if(axis!==normal||sign!==toward)continue
    const min=Math.min(p[along],q[along]),max=Math.max(p[along],q[along])
    for(const [j,r] of b.border.entries()){
      const s=b.border.at(j-1)
      if(p[axis]!==r[axis]||p[axis]!==s[axis])continue
      let lo=Math.max(min,Math.min(r[along],s[along]))
      let hi=Math.min(max,Math.max(r[along],s[along]))
      if(hi-lo<2)continue
      // A horizontal ledge can extend far beyond the lane for just a
      // few pixels. Intersect the strips on both sides of the cut, so
      // a chevron never points into a third region at a nearby step.
      if(axis===1){
        for(const tile of [a,b])for(const strip of tile.strips){
          if(strip.top>=p[1]+32||strip.bottom<=p[1]-32)continue
          lo=Math.max(lo,strip.left)
          hi=Math.min(hi,strip.right)
        }
        if(hi-lo<2)continue
      }
      // The contour follows the left side down, then the right side up.
      // Use the outward normal, including on an inset step of the outline.
      const door=mid=>({span:2*Math.min(mid-lo,hi-mid),
        knot:axis?[mid,p[1]]:[p[0],mid],direction:axis?[0,sign]:[sign,0]})
      if(!widest||hi-lo>widest.span)widest=door((lo+hi)/2)
      // On the atlas prefer the closest edge that fits a directional
      // mark. Leave room around it for the unlock pulse.
      if(aligned&&hi-lo>=40){
        const center=axis?a.x:a.y,inset=Math.min(72,(hi-lo)/2)
        const mid=Math.max(lo+inset,Math.min(hi-inset,center))
        if(!nearest||Math.abs(mid-center)<Math.abs(nearest.knot[along]-center))nearest=door(mid)
      }
    }
  }
  return nearest??widest
}

export function routeWorld(map){
  installRoutes(map,map.tasks.flatMap(p=>p.exits))
  // Navigation and the overview share one graph. Internal steps and the
  // provenance of used components belong to the workbench only.
  for(const tile of map.tiles){
    tile.entries=[]
    tile.exits=[]
  }
  map.routes=[]
  for(const {level,from,to,knot,direction,span,solid} of map.links){
    if(!level||!knot)continue
    const route={from:from.tile,to:to.tile,knot,direction,span,solid}
    route.from.exits.push(route)
    route.to.entries.push(route)
    map.routes.push(route)
  }
}

// The two short turns at a stepped side stay inside the shared strip.
// Both halves meet the doorway with the same tangent.
export function traceRoute(path,{from,to,knot:[x,y],direction,span}){
  path.moveTo(from.x,from.y)
  if(direction[0]&&from.y!==y){
    const a=(from.x+x)/2,b=(to.x+x)/2
    const start=Math.max(y-span/2,Math.min(y+span/2,from.y))
    if(start!==from.y)path.lineTo(from.x,start)
    path.bezierCurveTo(a,start,a,y,x,y)
    path.bezierCurveTo(b,y,b,start,to.x,start)
    if(start!==to.y)path.lineTo(to.x,to.y)
  }else path.lineTo(to.x,to.y)
}

export function installRoutes(scene,links){
  scene.links=links
  for(const wire of links){
    const {from,to}=wire
    const level=from.tile!==to.tile
    const edge=doorway(from.region??(level?from.tile:from),to.region??(level?to.tile:to),level&&!scene.anchor)
    // Custom legacy previews can contain non-neighbors. Never fall back to
    // a straight line through an unrelated proof in that case.
    Object.assign(wire,{level,knot:null,direction:null,span:0},edge)
  }
}

// Dragging a component only changes its own circuit. The entrance stays
// fixed on the region boundary until the next atlas layout.
export function followCards(scene,positions){
  const {center}=scene
  let changed=false
  for(const card of center.diagram.cards){
    const point=positions?.get(card.id)
    const x=point?point.x-center.u:card.dx,y=point?point.y-center.v:card.dy
    if(x===card.x&&y===card.y)continue
    card.x=x;card.y=y
    changed=true
  }
  if(changed)center.diagram.ink=null
  return changed
}
