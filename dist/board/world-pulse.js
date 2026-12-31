// Complete the current level before leaving it. A fork contains only
// destinations that were genuinely inaccessible before this submission.
export function destinations(scene,known){
  const from=scene.center.source
  const pending=from.tile.sections[from.step+1]
  return scene.links.filter(({to})=>to!==scene.center&&to.status==='ready'&&
    (pending?.status==='ready'?to.source===pending:!known.has(to.key)))
}

// Work in distance along the rendered polyline. The signal stays in
// the same local coordinates throughout the camera move.
export function advance(points,progress){
  const lengths=[]
  let length=0
  for(let i=1;i<points.length;i++){
    length+=Math.hypot(points[i][0]-points[i-1][0],points[i][1]-points[i-1][1])
    lengths.push(length)
  }
  const stop=length*Math.min(1,Math.max(0,progress))
  for(let i=0;i<lengths.length;i++){
    const before=lengths[i-1]||0
    if(lengths[i]<stop||before===lengths[i])continue
    const p=(stop-before)/(lengths[i]-before)
    const head=points[i].map((x,k)=>x+(points[i+1][k]-x)*p)
    return [...points.slice(0,i+1),head]
  }
  return points
}

export function paintPulse(ctx,scene,{wires,progress},z,c){
  function light(points,p){
    if(p<0)return
    const trail=advance(points,p)
    ctx.beginPath()
    ctx.moveTo(...trail[0])
    for(let i=1;i<trail.length;i++)ctx.lineTo(...trail[i])
    const width=Math.max(4.5,2.6/z)
    ctx.strokeStyle=c.key;ctx.lineWidth=width*1.9;ctx.stroke()
    ctx.strokeStyle=c.gold;ctx.lineWidth=width;ctx.stroke()
    if(p>1)return
    ctx.beginPath()
    ctx.arc(...trail.at(-1),Math.max(8.5,5/z),0,Math.PI*2)
    ctx.fillStyle=c.gold;ctx.fill()
    ctx.strokeStyle=c.paper;ctx.lineWidth=width*.6;ctx.stroke()
  }
  ctx.save()
  ctx.globalAlpha=Math.min(1,(1-progress)*6)
  for(const wire of wires){
    const {start,end}=wire
    for(const arm of start.arms)light(arm.line,progress/.24)
    light(scene.route(wire),(progress-.24)/.47)
    for(const arm of end.arms)light([...arm.line].reverse(),(progress-.71)/.22)
  }
  ctx.restore()
}
