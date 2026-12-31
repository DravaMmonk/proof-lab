const clamp=(value,min,max)=>Math.min(max,Math.max(min,value))

export function mapScales(map,width,height,topInset=71){
  const full=Math.min((width-24)/map.width,Math.max(64,height-topInset*2)/map.height)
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

// Frame the first ring, keeping the active task near the center. A proof
// used by dozens of tasks can still be explored beyond this opening view.
export function localScales(scene,width,height,topInset=76){
  const boxes=scene.tiles.map(t=>t.extent)
  const left=Math.min(...boxes.map(b=>b.left)),right=Math.max(...boxes.map(b=>b.right))
  const top=Math.min(...boxes.map(b=>b.top)),bottom=Math.max(...boxes.map(b=>b.bottom))
  const space=Math.max(64,height-topInset-60)
  function frame(low,high,size,pixels){
    const a=Math.min(...scene.ring.map(t=>t[low])),b=Math.max(...scene.ring.map(t=>t[high]))
    const mid=clamp((a+b)/2,-size*.26,size*.26)
    return {mid,z:pixels/(2*Math.max(mid-a,b-mid))}
  }
  const {w,h}=scene.anchor
  const x=frame('left','right',w,width-32),y=frame('top','bottom',h,space)
  const minimum=Math.min(.2,(width-32)/w*.48,space/h*.48)
  const near=Math.max(minimum,Math.min(.62,x.z,y.z))
  const home={x:x.mid,y:y.mid-(topInset-60)/2/near,z:near}
  return {left,right,top,bottom,home,width,height,near,full:near*.78,enter:Math.max(1,near*1.7),max:1.5}
}

// Arrow keys follow the physical layout, including separate tasks of a level.
export function localNeighbor(scene,part,dx,dy){
  let best=Infinity,next
  for(const t of scene.tiles){
    const x=(t.x-part.x)/scene.anchor.w,y=(t.y-part.y)/scene.anchor.h
    const forward=dx*x+dy*y,side=Math.abs(dx*y-dy*x)
    if(forward<=0||side>forward||forward+side*2>=best)continue
    next=t.sections[0]
    best=forward+side*2
  }
  return next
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
  if(map.anchor)return {x:clamp(x,limits.left,limits.right),y:clamp(y,limits.top,limits.bottom),z}
  // At full extent the view is centered. When zoomed in, allow every
  // board to reach the center, including protrusions at the edge.
  const {x:cx,y:cy}=map.root
  const reach=Math.min(1,z/limits.full-1)
  const u=clamp(x,cx-cx*reach,cx+cx*reach),v=clamp(y,cy-cy*reach,cy+cy*reach)
  if(map.at(u,v))return {x:u,y:v,z}
  // Project an empty inlet or corner onto the nearest occupied strip.
  let camera,best=Infinity
  for(const tile of map.tiles)for(const b of tile.strips){
    const px=clamp(u,b.left,b.right-.5),py=clamp(v,b.top,b.bottom-.5)
    const distance=(px-u)**2+(py-v)**2
    if(distance>=best)continue
    best=distance
    camera={x:px,y:py,z}
  }
  return camera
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
export const zoomExit=(requested,fit)=>requested<fit*.86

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
