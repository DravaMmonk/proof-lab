// Complete the current level before leaving it. A fork contains only
// destinations that were genuinely inaccessible before this submission.
export function destinations(from,known){
  const pending=from.tile.sections[from.step+1]
  if(pending?.status==='ready')return {target:pending,paths:from.exits.filter(w=>w.to===pending)}
  const paths=from.exits.filter(w=>w.to.status==='ready'&&!known.has(w.to.key))
  return {paths,target:paths.length===1?paths[0].to:null}
}

// Work in distance along the rendered polyline. The workbench owns the
// signal up to its rim; a fork continues from that exact rim on the atlas.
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

export function paintPulse(ctx,scene,{wires,stage,progress},z,c){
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
  function arrive(end,p){
    light([end.rim,end.joint],p*4)
    for(const arm of end.arms)light([...arm.line].reverse(),(p-.25)/.75)
  }
  for(const wire of wires){
    const {start,end}=wire
    if(stage==='depart'){
      for(const arm of start.arms)light(arm.line,progress/.73)
      light([start.joint,start.rim],(progress-.73)/.27)
    }else if(stage==='arrive')arrive(end,progress)
    else{
      scene.route(wire)
      light(wire.cross,progress/.78)
      if(progress>.78)arrive(end,(progress-.78)/.22)
    }
  }
}
