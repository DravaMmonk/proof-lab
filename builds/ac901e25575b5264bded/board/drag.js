import {spacing,terminalDirection} from './flow.js'

// Camera pixels per millisecond. Keep a quiet middle even on a short canvas.
export function edgeSpeed(y,{top,bottom}){
  if(y<top||y>bottom||bottom<=top)return 0
  const band=Math.min(48,(bottom-top)/4)
  const depth=Math.min(y-top,bottom-y)
  return depth>=band?0:(y-top<bottom-y?1:-1)*(.08+.34*(1-depth/band))
}

// The phone tray scrolls horizontally. Once a swipe starts, curving up
// over the canvas must not pick up the part under the finger.
export function traySwipe(dx,dy){
  const across=Math.abs(dx)
  if(dy>=8||across>=8&&-dy<1.6*across)return 'scroll'
  return dy<=-20?'drag':'pending'
}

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

// Plan a contact wave without mutating the preview.
function plan(cards,moving,axis,delta,{skip,pinned}){
  const {key,cross,i,high,low}=axis,sign=Math.sign(delta)
  let limit=Math.abs(delta),contact
  const slack=new Map([[moving,0]])
  const ahead=cards.filter(c=>sign*(c[key]-moving[key])>0).sort((a,b)=>sign*(a[key]-b[key]))
  for(const a of [moving,...ahead]){
    const free=slack.get(a)
    if(free===undefined||free>=limit)continue
    const edge=sign>0?high:low
    const room=free+sign*(a[edge]-a[key])
    if(room<limit){
      limit=room
      contact=null
    }
    for(const b of ahead){
      const distance=free+gap(a,b,axis,sign)
      if(distance>=limit)continue
      if(b===pinned||(terminalDirection(b.id)&&key!==(b.flowAxis??'y'))){
        limit=distance
        contact={a,b}
        continue
      }
      if(distance>=(slack.get(b)??Infinity))continue
      slack.set(b,distance)
      if(pinned||skip.has(b)||terminalDirection(b.id))continue
      const clearance=spacing(b,a)[1-i]
      const overlap=clearance-Math.abs(b[cross]-a[cross])
      const corner=overlap<=clearance*.45
      const visible=b.view?Math.max(0,sign*(b.view[edge]-b[key])):Infinity
      const stop=corner?distance:distance+visible
      if(stop<limit){
        limit=stop
        contact={a,b,optional:true,corner,sign}
      }
    }
  }
  if(pinned&&limit<Math.abs(delta))return null
  const moves=new Map()
  for(const [card,free] of slack)if(free<limit)moves.set(card,sign*(limit-free))
  return {moves,contact}
}

function apply({moves},key){
  for(const [card,delta] of moves)card[key]+=delta
}

// Compare complete contact chains in board units. Count only newly
// hidden distance and relative wire stretch, not a shared translation.
function disruption({moves},{key,low,high}){
  let cost=0
  for(const [card,d] of moves){
    const edge=card.view
    const room=edge?Math.max(0,Math.sign(d)*(edge[d>0?high:low]-card[key])):Infinity
    cost+=Math.abs(d)+Math.max(0,Math.abs(d)-room)*2
    if(!card.peers)continue
    cost+=Math.abs(d)*.25
    for(const peer of card.peers){
      const offset=card[key]-peer[key]
      const relative=d-(moves.get(peer)??0)
      cost+=Math.max(0,Math.abs(offset+relative)-Math.abs(offset))*.25
    }
  }
  return cost
}

function detour(cards,moving,axis,{a,b,corner,optional,sign}){
  const {key,i}=axis
  const size=spacing(b,a),span=size[i],direction=terminalDirection(b.id)
  let budget=optional?span*2:Infinity
  if(corner){
    // Look ahead a fixed distance rather than one pointer event. A glancing
    // pass should avoid starting a long chain, even on slow touch screens.
    const forward=axes[1-i]
    const straight=plan(cards,b,forward,sign*Math.ceil(size[1-i]/3),{pinned:moving})
    budget=straight?disruption(straight,forward):span
  }
  let best
  for(const side of direction?[direction,-direction]:[-1,1]){
    const delta=a[key]+side*span-b[key]
    if(corner&&Math.abs(delta)>span*.45)continue
    const trial=plan(cards,b,axis,delta,{pinned:moving})
    if(!trial)continue
    if(direction)return trial
    const cost=disruption(trial,axis)
    if(cost<budget){best=trial;budget=cost}
  }
  return best
}

function slide(cards,moving,axis,target){
  const skip=new Set(),side=axes[1-axis.i]
  for(let i=0;i<=cards.length&&target!==moving[axis.key];i++){
    const wave=plan(cards,moving,axis,target-moving[axis.key],{skip})
    apply(wave,axis.key)
    if(!wave.contact)return
    const trial=detour(cards,moving,side,wave.contact)
    if(trial)apply(trial,side.key)
    else if(wave.contact.optional)skip.add(wave.contact.b)
    else return
  }
}

export function dragTo(cards,moving,[x,y]){
  const startX=moving.x,startY=moving.y
  const dx=Math.round(x)-startX,dy=Math.round(y)-startY
  // Subdivide fast diagonal gestures so a missed pointer event cannot skip a corner.
  const steps=dx&&dy?Math.ceil(Math.max(Math.abs(dx),Math.abs(dy))/12):1
  for(let i=1;i<=steps;i++){
    const target=[startX+Math.round(dx*i/steps),startY+Math.round(dy*i/steps)]
    const major=Math.abs(dx)>=Math.abs(dy)?0:1
    slide(cards,moving,axes[major],target[major])
    slide(cards,moving,axes[1-major],target[1-major])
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
