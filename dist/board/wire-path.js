// Normalize the flow to top-to-bottom, so the same geometry handles both layouts.
const pair=(x,y)=>[x,y]
const swap=(x,y)=>[y,x]
function path(d,points){
  const xs=points.map(p=>p[0]),ys=points.map(p=>p[1])
  const x=Math.min(...xs)-6,y=Math.min(...ys)-6
  const bounds='x="'+x+'" y="'+y+'" width="'+(Math.max(...xs)+6-x)+'" height="'+(Math.max(...ys)+6-y)+'"'
  return {d,bounds}
}
export function curve([x,y],[u,v],phone){
  const dx=phone?0:Math.abs(x-u)*.51,dy=phone?Math.abs(y-v)*.51:0
  const controls=[[x+dx,y+dy],[u-dx,v-dy],[u,v]]
  return path('M'+x+' '+y+' C'+controls.flat().join(' '),[[x,y],...controls])
}
function rounded(points){
  const move=([x,y],[u,v])=>{
    const t=Math.min(.5,15/Math.hypot(x-u,y-v))
    return [(x+t*(u-x)),(y+t*(v-y))].join(' ')
  }
  let d='M'+points[0].join(' ')
  for(let i=1;i<points.length-1;i++){
    const p=points[i]
    d+=' L'+move(p,points[i-1])+' Q'+p.join(' ')+' '+move(p,points[i+1])
  }
  return path(d+' L'+points.at(-1).join(' '),points)
}
function clear(x,y,u,v,boxes){
  if(v<=y)return false
  const nearby=boxes.filter(b=>b.bottom>y+18&&b.top<v-18&&b.left<Math.max(x,u)&&b.right>Math.min(x,u))
  if(!nearby.length)return true
  const n=Math.ceil((v-y+Math.abs(u-x))/16)
  for(let i=1;i<n;i++){
    const t=i/n,s=1-t
    const a=x+(u-x)*t*t*(3-2*t),b=y+(v-y)*t*(1.53*s*s+1.47*s*t+t*t)
    if(nearby.some(r=>r.left<a&&a<r.right&&r.top<b&&b<r.bottom))return false
  }
  return true
}
const overlap=(a,b,c,d)=>Math.min(Math.max(a,b),d)-Math.max(Math.min(a,b),c)
export function wireRouter(cards,phone){
  const axis=phone?pair:swap
  const boxes=cards.map(({from,to})=>{
    const [x,y]=axis(...from),[u,v]=axis(...to)
    return {left:x-(phone?7:15),right:u+7,top:y-15,bottom:v+14}
  })
  const tracks=boxes.flatMap(b=>[b.left-2,b.right+2])
  const forward=boxes.slice().sort((a,b)=>a.top-b.top)
  const backward=boxes.slice().sort((a,b)=>b.bottom-a.bottom)
  // Staggered cards in a single row may extend past their neighbours.
  // Leave the socket straight, then cross at the first unobstructed gap.
  function turn(x,y,a,out){
    let t=y+(out?19:-19)
    for(const b of out?forward:backward){
      if(t<=b.top||t>=b.bottom||overlap(x,a,b.left,b.right)<=0)continue
      if(b.left<x&&x<b.right)return NaN
      t=out?b.bottom+1:b.top-1
    }
    return t
  }
  const lanes=[]
  return (from,to)=>{
    const [x,y]=axis(...from),[u,v]=axis(...to)
    if(clear(x,y,u,v,boxes))return curve(from,to,phone)
    let best=Infinity,track,start,end
    for(const a of [x,u,(x+u)/2,...tracks]){
      const first=turn(x,y,a,true),last=turn(u,v,a,false)
      if(!Number.isFinite(first+last))continue
      if(boxes.some(b=>b.left<a&&a<b.right&&overlap(first,last,b.top,b.bottom)>0))continue
      let score=Math.abs(a-x)+Math.abs(a-u)+.1*Math.abs(a-(x+u)/2)+Math.max(0,first-last)*2
      for(const lane of lanes)if(Math.abs(lane.x-a)<10&&overlap(first,last,lane.top,lane.bottom)>0)score+=80
      if(score<best){best=score;track=a;start=first;end=last}
    }
    if(track==null)return curve(from,to,phone)
    lanes.push({x:track,top:Math.min(start,end),bottom:Math.max(start,end)})
    const p=[from]
    if(track!==x)p.push(axis(x,start),axis(track,start))
    if(track!==u)p.push(axis(track,end),axis(u,end))
    return rounded([...p,to])
  }
}
