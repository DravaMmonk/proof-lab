import {spacing} from './flow.js'

// Sample the viewport and the exact boundaries of narrow gaps between cards.
function candidates(min,max,step,blocks,lo,hi){
  const values=new Set([min,max,Math.round((min+max)/2)])
  for(let v=min+step;v<max;v+=step)values.add(v)
  for(const b of blocks)for(const v of [Math.floor(b[lo]),Math.ceil(b[hi])]){
    if(v>min&&v<max)values.add(v)
  }
  return [...values]
}

// All coordinates are in the board's unscaled space. Keep clear of wires first,
// then balance breathing room against distance from the selected socket.
export function openSlot(part,others,view,wires,preferred){
  const {w,h}=part,{z}=view
  const left=Math.max(part.left,Math.ceil(view.left+w/2))
  const right=Math.min(part.right,Math.floor(view.right-w/2))
  const top=Math.max(part.top,Math.ceil(view.top+h/2))
  const bottom=Math.min(part.bottom,Math.floor(view.bottom-h/2))
  if(left>right||top>bottom)return null
  const blocks=others.map(c=>{
    const [dx,dy]=spacing(part,c)
    return {l:c.x-dx,r:c.x+dx,t:c.y-dy,b:c.y+dy}
  }).filter(b=>b.r>left&&b.l<right&&b.t<bottom&&b.b>top)
  const step=Math.ceil(16/z)
  const xs=candidates(left,right,step,blocks,'l','r')
  const ys=candidates(top,bottom,step,blocks,'t','b')
  const [cx,cy]=preferred??[(left+right)/2,(top+bottom)/2]
  const pad=8/z
  let best=null,score=-Infinity,hits=Infinity
  for(const y of ys){
    const row=wires.filter(p=>Math.abs(p.y-y)<h/2+pad)
    for(const x of xs){
      let space=Math.min(x-left,right-x,y-top,bottom-y,80/z)
      for(const b of blocks){
        space=Math.min(space,Math.max(b.l-x,x-b.r,b.t-y,y-b.b))
        if(space<0)break
      }
      if(space<0)continue
      let count=0
      for(const p of row)if(Math.abs(p.x-x)<w/2+pad&&++count>hits)break
      if(count>hits)continue
      const value=space-Math.hypot(x-cx,y-cy)*(preferred ? .18 : .05)
      if(count<hits||value>score){
        hits=count
        score=value
        best=[x,y]
      }
    }
  }
  return best
}

// Complete a visible row before opening another. Only an unwired card may
// slide sideways to accommodate a wider neighbour.
export function phonePair(part,others,view,wires,links){
  const gates=others.filter(c=>c.id?.startsWith('p')&&c.x>=view.left&&c.x<=view.right)
  const mid=(view.left+view.right)/2
  const linked=new Set(Object.entries(links).flatMap(([key,id])=>[key.split('.')[0],id]))
  for(const peer of gates.reverse()){
    const {x,y}=peer
    if(y<view.top||y>view.bottom||y<part.top||y>part.bottom)continue
    if(gates.some(c=>c!==peer&&Math.abs(c.y-y)<(peer.h+c.h)/2))continue
    const row={...view,top:y-part.h/2,bottom:y+part.h/2}
    const dx=spacing(part,peer)[0]
    const slot=openSlot(part,others,row,wires,[x<=mid?x+dx:x-dx,y])
    if(slot)return {slot}
    if(linked.has(peer.id))continue
    const left=Math.max(part.left,Math.ceil(view.left+part.w/2))
    const right=Math.min(part.right,Math.floor(view.right-part.w/2))
    const rest=others.filter(c=>c!==peer)
    for(const sign of x<=mid?[1,-1]:[-1,1]){
      const u=sign>0?right:left,v=u-sign*dx
      if(u<left||u>right||v<peer.left||v>peer.right||v-peer.w/2<view.left||v+peer.w/2>view.right)continue
      const clear=(c,cx)=>rest.every(b=>{
        const [sx,sy]=spacing(c,b)
        return Math.abs(cx-b.x)>=sx||Math.abs(y-b.y)>=sy
      })
      if(clear(peer,v)&&clear(part,u))return {slot:[u,y],move:{...peer,x:v}}
    }
  }
  return null
}

// Reserve both columns together so the next tap can leave this card in place.
export function phoneRow(part,others,view,wires,preferred){
  const dx=spacing(part,part)[0]
  const half=Math.ceil(dx/2)
  const pair={...part,w:part.w+2*half,left:part.left+half,right:part.right-half}
  const blocks=others.map(c=>c.id?.startsWith('p')&&c.x>=view.left&&c.x<=view.right
    ?{...c,w:Infinity}:c)
  const slot=openSlot(pair,blocks,view,wires,preferred)
  if(!slot)return openSlot(part,blocks,view,wires,preferred)
  const [x,y]=slot
  return [preferred?.[0]>x?x+half:x-half,y]
}
