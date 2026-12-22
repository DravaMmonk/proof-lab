import {spacing} from './flow.js'

const axes=[
  {key:'x',cross:'y',low:'left',high:'right',i:0},
  {key:'y',cross:'x',low:'top',high:'bottom',i:1}
]

// A contact keeps its side until the two cards clear each other on the cross axis.
function gap(a,b,{key,cross,i},sign){
  const d=sign*(b[key]-a[key])
  if(d<=0)return Infinity
  const size=spacing(b,a)
  return Math.abs(b[cross]-a[cross])<size[1-i]?d-size[i]:Infinity
}

// Accumulate free travel along each chain before moving anything. A blocked
// end limits the entire chain, including the card under the pointer.
function push(cards,moving,axis,delta){
  if(!delta)return
  const {key,high,low}=axis,sign=Math.sign(delta)
  let limit=Math.abs(delta)
  const slack=new Map([[moving,0]])
  const ahead=cards.filter(c=>sign*(c[key]-moving[key])>0).sort((a,b)=>sign*(a[key]-b[key]))
  for(const a of [moving,...ahead]){
    const free=slack.get(a)
    if(free===undefined||free>=limit)continue
    limit=Math.min(limit,free+sign*(a[sign>0?high:low]-a[key]))
    for(const b of ahead){
      const distance=free+gap(a,b,axis,sign)
      if(distance<limit&&distance<(slack.get(b)??Infinity))slack.set(b,distance)
    }
  }
  for(const [card,free] of slack)if(free<limit)card[key]+=sign*(limit-free)
}

export function dragTo(cards,moving,[x,y]){
  const startX=moving.x,startY=moving.y
  const dx=Math.round(x)-startX,dy=Math.round(y)-startY
  // Subdivide fast diagonal gestures so a missed pointer event cannot skip a corner.
  const steps=dx&&dy?Math.ceil(Math.max(Math.abs(dx),Math.abs(dy))/12):1
  for(let i=1;i<=steps;i++){
    push(cards,moving,axes[0],startX+Math.round(dx*i/steps)-moving.x)
    push(cards,moving,axes[1],startY+Math.round(dy*i/steps)-moving.y)
  }
}

// Return only through empty space. A returning card never pushes another card.
export function rebound(cards,moving,home,elapsed){
  const fraction=1-Math.exp(-elapsed/25)
  let changed=false
  for(const axis of axes)for(const sign of [-1,1]){
    const {key,i}=axis
    const returning=cards.filter(c=>c!==moving&&sign*(home.get(c.id)[i]-c[key])>0)
    returning.sort((a,b)=>sign*(b[key]-a[key]))
    for(const c of returning){
      let space=Math.ceil(Math.abs(home.get(c.id)[i]-c[key])*fraction)
      for(const b of cards)space=Math.min(space,gap(c,b,axis,sign))
      if(space<=0)continue
      c[key]+=sign*space
      changed=true
    }
  }
  return changed
}
