// The editor owns its gestures until all pointers are released. Once the
// overview is open only the map canvas can start a new pan or pinch.
export function bindMapGestures(canvas,controller){
  const points=new Map()
  let base,origin,moved,shrinking,pinched
  function sample(){
    const [[x,y],other]=points.values()
    const [u,v]=other||[x,y]
    return {x:(x+u-canvas.clientWidth)/2,y:(y+v-canvas.clientHeight)/2,d:Math.max(1,Math.hypot(x-u,y-v))}
  }
  function start(){
    base=controller.start()
    origin=sample()
  }
  function cancel(){
    points.clear()
    moved=false
    canvas.classList.remove('panning')
    controller.cancel()
  }
  canvas.addEventListener('pointerdown',e=>{
    if(!controller.browsing||e.button!==0||points.size>=2)return
    canvas.setPointerCapture(e.pointerId)
    points.set(e.pointerId,[e.clientX,e.clientY])
    canvas.classList.add('panning')
    moved=pinched=points.size>1
    shrinking=false
    start()
  })
  canvas.addEventListener('pointermove',e=>{
    if(!points.has(e.pointerId))return
    points.set(e.pointerId,[e.clientX,e.clientY])
    const p=sample()
    if(!moved&&Math.hypot(p.x-origin.x,p.y-origin.y)<6)return
    moved=true
    if(points.size===2)shrinking=p.d<origin.d
    controller.change(base,p.d/origin.d,p.x,p.y,origin.x,origin.y,!pinched)
  })
  canvas.addEventListener('pointerup',e=>{
    if(!points.delete(e.pointerId))return
    if(points.size){start();return}
    canvas.classList.remove('panning')
    if(moved)controller.settle(shrinking,!pinched)
    else controller.tap(origin.x,origin.y)
  })
  canvas.addEventListener('lostpointercapture',e=>{if(points.has(e.pointerId))cancel()})
  canvas.addEventListener('pointercancel',e=>{if(points.has(e.pointerId))cancel()})
  canvas.addEventListener('wheel',e=>{
    if(!controller.browsing)return
    e.preventDefault()
    if(points.size||!e.deltaY)return
    const delta=e.deltaY*(e.deltaMode===1?18:e.deltaMode===2?canvas.clientHeight:1)
    const factor=Math.exp(-Math.max(-200,Math.min(200,delta))*.0024)
    controller.change(controller.start(),factor,e.clientX-canvas.clientWidth/2,e.clientY-canvas.clientHeight/2)
    controller.settle(factor<1)
  },{passive:false})
  return cancel
}
