import {spacing,terminalDirection} from './flow.js'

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
      if(b===pinned||(!i&&terminalDirection(b.id))){
        limit=distance
        contact={a,b}
        continue
      }
      if(distance>=(slack.get(b)??Infinity))continue
      slack.set(b,distance)
      if(pinned||skip.has(b)||terminalDirection(b.id))continue
      const clearance=spacing(b,a)[1-i]
      const grazing=Math.abs(b[cross]-a[cross])>=clearance*.8
      const visible=b.view?Math.max(0,sign*(b.view[edge]-b[key])):Infinity
      const stop=grazing?distance:distance+visible
      if(stop<limit){
        limit=stop
        contact={a,b,optional:true,grazing}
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

// Compare both sides of a blocked chain. Avoid displacing wired branches,
// leaving the visible area, or moving several cards for a grazing contact.
function detour(cards,moving,axis,{a,b,grazing,optional}){
  const {key,i,low,high}=axis
  const span=spacing(b,a)[i],direction=terminalDirection(b.id)
  let best,cost=Infinity
  for(const sign of direction?[direction,-direction]:[-1,1]){
    const delta=a[key]+sign*span-b[key]
    if(grazing&&Math.abs(delta)>span*.2)continue
    const trial=plan(cards,b,axis,delta,{pinned:moving})
    if(!trial)continue
    if(direction)return trial
    let value=0
    for(const [card,d] of trial.moves){
      const edge=card.view
      // Charge only for the part of this displacement that leaves the view.
      const room=edge?Math.max(0,Math.sign(d)*(edge[d>0?high:low]-card[key])):Infinity
      const overflow=Math.max(0,Math.abs(d)-room)
      value+=Math.abs(d)+overflow*2
      if(card.peers){
        value+=Math.abs(d)*.25
        for(const peer of card.peers){
          const offset=card[key]-peer[key]
          const relative=d-(trial.moves.get(peer)??0)
          value+=Math.max(0,Math.abs(offset+relative)-Math.abs(offset))*.25
        }
      }
    }
    if(value<cost){best=trial;cost=value}
  }
  if(optional&&cost>span*(grazing?.35:2))return null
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
    slide(cards,moving,axes[0],startX+Math.round(dx*i/steps))
    slide(cards,moving,axes[1],startY+Math.round(dy*i/steps))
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
