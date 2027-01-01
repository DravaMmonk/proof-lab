const clamp=(value,min,max)=>Math.min(max,Math.max(min,value))

export function mapScales(map,width,height,topInset=71){
  const full=Math.min((width-24)/map.width,Math.max(64,height-topInset*2)/map.height)
  // Both views use the same world. At the middle stop a few columns and
  // several rows fill the screen, even before the neighboring tasks open.
  const across=width/(map.w*(map.phone?2.4:3.25)),down=height/(map.h*(map.phone?2.55:2.4))
  const near=clamp(Math.min(across,down),full*2.1,.44)
  return {full,near,enter:Math.max(.85,near*2),max:1.5,width,height}
}

// A fork can sit beside a very tall level. Keep the centers of the two
// choices inside the screen and clear of the tool bar and unlock message.
export function forkScale(current,{width,height,full,near},topInset=71){
  const exits=current.exits.filter(w=>w.to.status==='ready')
  if(exits.length<2)return near
  let scale=near
  for(const {to} of exits){
    const dx=Math.abs(to.x-current.x),dy=to.y-current.y
    if(dx)scale=Math.min(scale,(width/2-36)/dx)
    if(dy)scale=Math.min(scale,(height/2-(dy<0?topInset:78)-34)/Math.abs(dy))
  }
  // Keep an exceptionally large custom draft from zooming out to the
  // entire atlas. The adjacent threshold is still visible in that case.
  return Math.max(full*2.1,scale)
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

// Apply the pull to the original pointer displacement on each frame. It
// falls to zero before the next seam, so dragging back has no hysteresis.
// At reading scale let a long board scroll past its own center.
export function attract(part,view,limits,release=false){
  const {x,y,z}=view
  if(!part||z>limits.near*1.6)return view
  const dx=part.x-x,dy=part.y-y
  if(release){
    if(Math.abs(dx*z)>limits.width*.42||Math.abs(dy*z)>limits.height*.42)return view
    return {x:part.x,y:part.y,z}
  }
  const radius=Math.min(145,limits.width*.25,limits.height*.25)/z
  const d=Math.hypot(dx/Math.min(radius,part.w/2),dy/Math.min(radius,part.h/2))
  if(d>=1)return view
  const pull=.64*(1-d*d)**2
  return {x:x+dx*pull,y:y+dy*pull,z}
}

// Follow the boards on screen, including separate tasks of one level.
export function nextTask(map,part,dx,dy){
  // A neighboring board in the direction of a door wins over a closer
  // corner of another (occasionally very long) proof.
  const facing=(w,sign)=>w.direction?.[0]===sign*dx&&w.direction[1]===sign*dy
  const exit=part.exits.find(w=>facing(w,1))
  if(exit)return exit.to
  const entry=part.entries.find(w=>facing(w,-1))
  if(entry)return entry.from
  let best=Infinity,next
  for(const t of map.tasks){
    const x=(t.x-part.x)/map.w,y=(t.y-part.y)/map.h
    const forward=dx*x+dy*y,side=Math.abs(dx*y-dy*x)
    if(forward<=0||side>forward||forward+side*2>=best)continue
    next=t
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
  return map.at(x,y)?.sections.find(p=>y<p.extent.bottom)
}

export const taskLabelZoom=.15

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
