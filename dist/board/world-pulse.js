// Replaying saved work can open a task beyond the immediate exits.
// Count actual newly playable tasks, independently of how many leads reach them.
export function destinations(map,known){
  return map.tasks.filter(t=>t.status==='ready'&&!known.has(t.key))
}

// A pulse travels only across the threshold. No curve is drawn between
// a solved output card and the next level's givens.
export function paintPulse(ctx,scene,{wires,progress},z,c){
  ctx.save()
  for(const {knot,direction,span} of wires){
    if(!knot)continue
    const [x,y]=knot,[dx,dy]=direction
    const r=Math.min(span*.32,Math.max(12,6/z))
    const t=1-(1-progress)**2
    ctx.globalAlpha=Math.sin(Math.PI*progress)
    ctx.beginPath()
    ctx.arc(x,y,r*(1+1.5*t),0,Math.PI*2)
    ctx.lineWidth=Math.max(3,2/z)
    ctx.strokeStyle=c.key;ctx.stroke()
    const travel=(t-.5)*r*2
    ctx.beginPath()
    ctx.arc(x+dx*travel,y+dy*travel,r*.62,0,Math.PI*2)
    ctx.fillStyle=c.gold;ctx.fill()
    ctx.strokeStyle=c.paper;ctx.stroke()
  }
  ctx.restore()
}
