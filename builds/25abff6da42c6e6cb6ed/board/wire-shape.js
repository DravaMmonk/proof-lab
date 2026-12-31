export function port(c,i,phone){
  const measured=c.ports?.[i]
  if(measured)return [c.x+measured[0],c.y+measured[1]]
  const side=i<0?1:-1,k=i<0?0:(i+.5)/c.inputs-.5
  return phone?[c.x+c.w*k,c.y+side*c.h/2]:[c.x+side*c.w/2,c.y+c.h*k]
}

// SVG, canvas, drop previews and pulses all share the same cubic handles.
// Even aligned sockets have a slight bow, so a lead reads above a card.
export function handles(x,y,u,v,phone){
  const along=phone?v-y:u-x,across=phone?u-x:v-y
  const reach=Math.max(Math.abs(along)*.51,Math.min(Math.abs(across)*.35,54))
  const bow=Math.max(0,1-Math.abs(across)/26)*Math.min(16,Math.abs(along)*.08)
  return phone?[x+bow,y+reach,u+bow,v-reach]:[x+reach,y-bow,u-reach,v-bow]
}

export function bezier([x,y],[a,b,c,d],[u,v],t){
  const s=1-t,k=3*s*t
  return [s*s*s*x+k*(s*a+t*c)+t*t*t*u,s*s*s*y+k*(s*b+t*d)+t*t*t*v]
}

// A long cable may span several rows of formulas. If the direct cubic
// would cross a label, bend it through the nearest clear side of the row.
// All segments retain their socket tangents and the same overlay order.
export function cable(a,b,phone,cards){
  const k=+phone,p=1-k,length=b[k]-a[k]
  const direct=handles(...a,...b,phone)
  if(length<112||cards.length<3)return [[...direct,...b]]
  const spans=[]
  let hit=false,entry=length/3,exit=length/3
  for(const c of cards){
    const along=phone?c.y:c.x,across=phone?c.x:c.y
    const half=(phone?c.h:c.w)/2,r=(phone?c.w:c.h)/2
    const start=along-half-a[k],end=b[k]-along-half
    if(start<7||end<7)continue
    if(!hit){
      const mid=bezier(a,direct,b,(along-a[k])/length)
      hit=Math.abs(mid[p]-across)<r-5
    }
    entry=Math.min(entry,start+6)
    exit=Math.min(exit,end+6)
    spans.push([across-r-10,across+r+10])
  }
  if(!hit)return [[...direct,...b]]
  const mid=(a[p]+b[p])/2
  let low=mid,high=mid
  spans.sort((l,r)=>l[0]-r[0])
  for(const [l,r] of spans)if(l<high&&high<r)high=r
  for(const [l,r] of spans.reverse())if(l<low&&low<r)low=l
  const lane=mid-low<=high-mid?low:high
  if(Math.abs(lane-mid)>Math.min(length*.72,220))return [[...direct,...b]]
  const pt=(along,across)=>phone?[across,along]:[along,across]
  const u=a[k]+entry,v=b[k]-exit
  return [
    [...pt(a[k]+entry*.62,a[p]),...pt(u-entry*.6,lane),...pt(u,lane)],
    [...pt(u+(v-u)/3,lane),...pt(v-(v-u)/3,lane),...pt(v,lane)],
    [...pt(v+exit*.6,lane),...pt(b[k]-exit*.62,b[p]),...b]
  ]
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

// Keep the broad routing corridors but turn continuously through bends.
// The polyline is the centerline for both the paint and length calculation.
export function sweep(path,phone){
  if(path.length===2)return spoke(path[0],path[1],phone,true)
  const points=[path[0]]
  const toward=(p,q)=>{
    const k=Math.min(.5,50/Math.hypot(q[0]-p[0],q[1]-p[1]))
    return [p[0]+k*(q[0]-p[0]),p[1]+k*(q[1]-p[1])]
  }
  for(let i=1;i<path.length-1;i++){
    const p=path[i],a=toward(p,path[i-1]),b=toward(p,path[i+1])
    points.push(a)
    for(let j=1;j<8;j++){
      const t=j/8,s=1-t
      points.push([s*s*a[0]+2*s*t*p[0]+t*t*b[0],s*s*a[1]+2*s*t*p[1]+t*t*b[1]])
    }
    points.push(b)
  }
  points.push(path.at(-1))
  return points
}
