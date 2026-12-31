export function wirePaint(id,hue){
  const tone=id.startsWith('s')?+id.slice(1)%6:(+id.slice(1)+3)%6
  return hue==null?'var(--w'+tone+')':'hsl('+hue+' 55% var(--scope-light))'
}

export function port(c,i,phone){
  const measured=c.ports?.[i]
  if(measured)return [c.x+measured[0],c.y+measured[1]]
  const side=i<0?1:-1,k=i<0?0:(i+.5)/c.inputs-.5
  return phone?[c.x+c.w*k,c.y+side*c.h/2]:[c.x+side*c.w/2,c.y+c.h*k]
}

// SVG, canvas, drop previews and pulses all share the same cubic handles.
export function handles(x,y,u,v,phone){
  const dx=phone?0:Math.abs(u-x)*.51,dy=phone?Math.abs(v-y)*.51:0
  return [x+dx,y+dy,u-dx,v-dy]
}

export function bezier([x,y],[a,b,c,d],[u,v],t){
  const s=1-t,k=3*s*t
  return [s*s*s*x+k*(s*a+t*c)+t*t*t*u,s*s*s*y+k*(s*b+t*d)+t*t*t*v]
}

// Spokes and moving lights use the same sampled centerline. The arrival
// end faces the input bank, so it is the reverse of a forward cubic.
export function spoke(pin,joint,phone,out){
  const [a,b]=out?[pin,joint]:[joint,pin]
  const h=handles(...a,...b,phone)
  const count=Math.min(64,Math.max(10,Math.ceil(Math.hypot(a[0]-b[0],a[1]-b[1])/10)))
  const points=Array.from({length:count+1},(_,i)=>bezier(a,h,b,i/count))
  return out?points:points.reverse()
}
