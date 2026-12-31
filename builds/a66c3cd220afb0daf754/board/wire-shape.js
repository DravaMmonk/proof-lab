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

// A third of the derivative gives the two handles at a cubic split.
function tangent([x,y],[a,b,c,d],[u,v],t){
  const s=1-t
  return [s*s*(a-x)+2*s*t*(c-a)+t*t*(u-c),s*s*(b-y)+2*s*t*(d-b)+t*t*(v-d)]
}

// The socket is 22px wide. Leave room for its outline and a highlighted lead.
// A second row of pins can limit the available clearance on the other side.
const radius=20
function socketPasses(a,h,b,pins){
  const points=[],range=2*radius
  const left=Math.min(a[0],h[2])-range,right=Math.max(b[0],h[0])+range
  const top=Math.min(a[1],h[3])-range,bottom=Math.max(b[1],h[1])+range
  for(const [x,y] of pins){
    if(x<left||x>right||y<top||y>bottom)continue
    if(x===a[0]&&y===a[1]||x===b[0]&&y===b[1])continue
    // At the closest point the radius is perpendicular to the tangent.
    let lo=0,hi=1
    for(let i=0;i<13;i++){
      const t=(lo+hi)/2,[u,v]=bezier(a,h,b,t),[dx,dy]=tangent(a,h,b,t)
      if((u-x)*dx+(v-y)*dy<0)lo=t
      else hi=t
    }
    const t=(lo+hi)/2,[u,v]=bezier(a,h,b,t)
    if((u-x)**2+(v-y)**2>=range*range||t<.001||t>.999)continue
    const [dx,dy]=tangent(a,h,b,t),speed=Math.hypot(dx,dy)
    if(speed<1)continue
    const gap=((u-x)*dy-(v-y)*dx)/speed
    points.push({t,x,y,gap,speed,nx:dy/speed,ny:-dx/speed})
  }
  if(!points.some(p=>Math.abs(p.gap)<radius))return []
  const joins=[]
  points.sort((p,q)=>p.t-q.t)
  for(const p of points){
    if(p.used)continue
    const {t,x,y,nx,ny,speed,gap}=p
    let side=gap<-.1?-1:1
    const q=points.find(q=>q!==p&&gap*q.gap<=0&&!q.used&&Math.hypot(q.x-x,q.y-y)<range)
    // Between opposing pins align the tangent with the gap. If the gap
    // cannot fit a lit wire, stay on the same side of both pins.
    if(q){
      const dx=q.x-x,dy=q.y-y,distance=Math.hypot(dx,dy)
      if(distance>=30&&Math.abs(gap-q.gap)>=radius){
        const length=(nx*dx+ny*dy>0?1:-1)*speed/distance
        joins.push({t:(t+q.t)/2,point:[x+dx/2,y+dy/2],slope:[-dy*length,dx*length]})
        q.used=true
        continue
      }
      side=gap+q.gap<-.1?-1:1
    }
    // Rejoin the original curve before the offset reaches a nearby port.
    if(Math.abs(gap)>=radius){
      if(points.some(p=>Math.abs(p.gap)<radius&&Math.abs(t-p.t)*speed*3<22))continue
      joins.push({t})
    }else{
      const shift=side*(radius+(q?Math.max(0,side*(gap-q.gap)):0))
      joins.push({t,point:[x+nx*shift,y+ny*shift]})
    }
  }
  return joins.sort((p,q)=>p.t-q.t)
}

// Keep the original cubic on clear runs and while the player holds a cable.
// Split only where a wire behind a card could look plugged into a third socket.
export function wirePath(a,b,phone,pins){
  const h=handles(...a,...b,phone),joins=pins?socketPasses(a,h,b,pins):[]
  const start='M'+a.join(' ')+' C'
  if(!joins.length)return start+[...h,...b].join(' ')
  const segments=[]
  let at=0,point=a,slope=tangent(a,h,b,0)
  function split(t,next=bezier(a,h,b,t),end=tangent(a,h,b,t)){
    const dt=t-at
    segments.push(point[0]+dt*slope[0],point[1]+dt*slope[1],next[0]-dt*end[0],next[1]-dt*end[1],...next)
    at=t;point=next;slope=end
  }
  const reach=80/Math.hypot(b[0]-a[0],b[1]-a[1])
  for(const {t,point,slope} of joins){
    if(t-at>2*reach)split(t-reach)
    split(t,point,slope)
  }
  if(1-at>2*reach)split(at+reach)
  split(1)
  return start+segments.join(' ')
}

// Detailed previews and the atlas share the same pins and wire shapes.
export function diagramWires({cards,wires},phone,left=0,top=0){
  const pins=new Map()
  for(const card of cards){
    for(let i=card.id[0]==='t'?0:-1;i<card.inputs;i++){
      const [x,y]=port(card,i,phone)
      pins.set(i<0?card.id:card.id+'.'+i,[x-left,y-top])
    }
  }
  const paths=wires.map(edge=>{
    const input=edge.to.id+'.'+edge.port,output=edge.from.id
    return {input,output,d:wirePath(pins.get(output),pins.get(input),phone,pins.values())}
  })
  return {pins,paths}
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
