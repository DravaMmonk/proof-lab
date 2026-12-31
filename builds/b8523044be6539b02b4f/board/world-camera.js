const clamp=(value,min,max)=>Math.min(max,Math.max(min,value))

export function mapScales(map,width,height){
  const dx=Math.max(map.root.x,map.width-map.root.x)
  const dy=Math.max(map.root.y,map.height-map.root.y)
  const full=Math.min((width-24)/(2*dx),(height-142)/(2*dy))
  const focus=Math.min((width-24)/map.w,(height-92)/map.h,1.2)
  const near=Math.min(focus*.42,(width-24)/(map.w*2.8),(height-120)/(map.h*2.65))
  return {full,near,enter:Math.min(near*1.56,focus*.7),focus,max:Math.max(focus*1.45,1.2),width,height}
}

// A finished branch may unlock nothing. Point to a nearby unfinished
// task on the map without drawing a relationship or entering it.
export function nearestReady(map,from){
  let best=Infinity,nearest
  for(const part of map.tasks){
    if(part.status!=='ready')continue
    const distance=Math.hypot(part.x-from.x,part.y-from.y)
    if(distance<best){best=distance;nearest=part}
  }
  return nearest
}

// Reveal both endpoints and every bend, even for a distant new branch.
export function frameRoutes(map,limits,origin,wires){
  let {left,right,top,bottom}=origin.extent
  for(const wire of wires){
    const t=wire.to.tile.extent
    left=Math.min(left,t.left);right=Math.max(right,t.right)
    top=Math.min(top,t.top);bottom=Math.max(bottom,t.bottom)
    for(const [x,y] of map.route(wire)){
      left=Math.min(x,left);right=Math.max(x,right)
      top=Math.min(y,top);bottom=Math.max(y,bottom)
    }
  }
  const z=Math.min((limits.width-38)/(right-left),(limits.height-154)/(bottom-top),limits.enter*.86)
  return {x:(left+right)/2,y:(top+bottom)/2,z:Math.max(z,limits.full)}
}

// Ease both ends of the trip. Interpolating zoom geometrically keeps the
// perceived speed steady even when crossing several scales of the atlas.
export function travelView(from,to,p){
  if(p===0)return from
  if(p===1)return to
  const k=p*p*(3-2*p),ratio=Math.log(to.z/from.z)
  const pan=ratio===0?k:Math.expm1(-ratio*k)/Math.expm1(-ratio)
  return {x:from.x+(to.x-from.x)*pan,y:from.y+(to.y-from.y)*pan,z:from.z*Math.exp(ratio*k)}
}

// Camera coordinates denote the world point under the center of the screen.
// Anchor both pan and pinch to the same point, including on pinch release.
export function mapView(map,limits,base,zoom,dx=0,dy=0,startX=dx,startY=dy){
  const z=clamp(zoom,limits.full,limits.max)
  const x=base.x+startX/base.z-dx/z,y=base.y+startY/base.z-dy/z
  return {x:clamp(x,0,map.width),y:clamp(y,0,map.height),z}
}

// Multiple tasks share one outline. Split their hit areas halfway
// across each gap, matching the cutoff used for the locked overlay.
export function taskAtPoint(map,x,y){
  const tile=map.at(x,y)
  if(!tile)return
  const parts=tile.sections
  for(let i=1;i<parts.length;i++)if(y<(parts[i-1].bottom+parts[i].top)/2)return parts[i-1]
  return parts.at(-1)
}

// A fork can fit just outside the usual near zoom even though its individual
// tasks are labeled and large enough to tap. Keep distant empty strips for zoom.
export const taskLabelZoom=.15
export function directTap(part,limits,z,x,y){
  if(z>=limits.near*.74)return true
  return z>=taskLabelZoom&&Math.min(part.w,part.h)*z>=44&&
    Math.abs(x-part.x)<=part.w/2&&Math.abs(y-part.y)<=part.h/2
}

export function focusTarget(map,limits,camera){
  const part=taskAtPoint(map,camera.x,camera.y)
  if(!part||part.status==='locked'||camera.z<limits.enter)return
  // A seam is deliberately neutral. The camera must come to rest inside a task.
  if(Math.abs(part.x-camera.x)<part.w*.43&&Math.abs(part.y-camera.y)<part.h*.43)return part
}

// Small wheel steps can continue past the editor's minimum zoom. A pinch
// already measures distance from its start and needs no accumulated steps.
export function zoomIntent(base,factor,previous,at=performance.now()){
  if(factor>=1)return
  const start=previous&&at-previous.at<220?Math.min(base,previous.z):base
  return {z:start*factor,at}
}
export const zoomExit=(requested,fit)=>requested<fit*.71

// The callback must still be valid at the end of the pause. Discarding a
// gesture, changing direction or starting a new edit cancels both stages.
export function pauseGate(delay,notify,clock=globalThis){
  let timer
  function cancel(){
    if(timer===undefined)return
    clock.clearTimeout(timer)
    timer=undefined
    notify(false)
  }
  function wait(commit){
    cancel()
    notify(true)
    timer=clock.setTimeout(()=>{
      timer=undefined
      notify(false)
      commit()
    },delay)
  }
  return {cancel,wait}
}
