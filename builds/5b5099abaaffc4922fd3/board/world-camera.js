const clamp=(value,min,max)=>Math.min(max,Math.max(min,value))

export function mapScales(map,width,height){
  const available=height-168
  const span=2*Math.max(map.root.y,map.height-map.root.y)
  const full=Math.min((width-(map.phone?24:198))/map.width,(height-296)/span)
  const focus=Math.min((width-32)/map.w,available/map.h,3)
  const near=Math.min(focus*.4,(width-(map.phone?12:198))/(map.w*3),(height-264)/(map.h*3))
  return {full,near,enter:Math.min(near*1.65,focus*.59),focus,max:focus*1.25}
}

// Camera coordinates denote the world point under the center of the screen.
// Anchor both pan and pinch to the same point, including on pinch release.
export function mapView(map,limits,base,zoom,dx=0,dy=0,startX=dx,startY=dy){
  const z=clamp(zoom,limits.full,limits.max)
  const x=base.x+startX/base.z-dx/z,y=base.y+startY/base.z-dy/z
  return {x:clamp(x,map.w/2,map.width-map.w/2),y:clamp(y,0,map.height),z}
}

export function focusTarget(map,limits,camera){
  const tile=map.at(camera.x,camera.y)
  if(!tile||tile.status==='locked'||camera.z<limits.enter)return
  // A seam is deliberately neutral. The camera must come to rest inside a task.
  if(Math.abs(tile.x-camera.x)<tile.w*.43&&Math.abs(tile.y-camera.y)<tile.h*.43)return tile
}

// Include the entire settled circuit, with enough room to work at the edges.
// Moving the camera never changes the editor's coordinates or its scroll range.
export function workFrame(box,size,view,fit){
  const z=view.z
  const x=size.cx+view.x+(box.left+box.right)*z/2
  const y=size.cy+view.y+(box.top+box.bottom)*z/2
  const w=Math.max(box.right-box.left+92,size.w*.86/fit)*z
  const h=Math.max(box.bottom-box.top+92,size.h*.75/fit)*z
  return {x,y,w,h}
}

export function panExit(phone,frame,size,dx,dy,overscroll){
  const x=phone?dx:size.w/2-frame.x
  const y=phone?overscroll:size.h/2-frame.y
  // A regular vertical scroll (including a long one) never leaves a phone
  // board. Only distance left over after the native clamp counts as overscroll.
  const u=Math.abs(x)-(phone?Math.min(104,size.w*.21):frame.w/2+30)
  const v=Math.abs(y)-(phone?100:frame.h/2+30)
  if(Math.hypot(dx,dy)<72||Math.max(u,v)<=0)return
  if(phone&&Math.abs(dx)<Math.abs(dy)*.75&&(v<=0||Math.abs(dy-overscroll)>18))return
  const sx=phone?-Math.sign(x):Math.sign(x),sy=phone?-Math.sign(y):Math.sign(y)
  return u>v?{x:sx,y:0}:{x:0,y:sy}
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
