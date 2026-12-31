import assert from 'node:assert/strict'
import {dragTo,rebound,traySwipe,edgeSpeed} from '../dist/board/drag.js'
import {pushCards} from '../dist/board/flow.js'

for(const area of [{top:12,bottom:610},{top:148,bottom:216}]){
  const {top,bottom}=area
  assert.equal(edgeSpeed(top-1,area),0)
  assert.equal(edgeSpeed(bottom+1,area),0)
  assert.equal(edgeSpeed((top+bottom)/2,area),0)
  assert(edgeSpeed(top,area)>edgeSpeed(top+8,area))
  assert(edgeSpeed(top+8,area)>0)
  assert.equal(edgeSpeed(top+8,area),-edgeSpeed(bottom-8,area))
}

assert.equal(traySwipe(2,-9),'pending')
assert.equal(traySwipe(0,20),'scroll')
for(const sign of [-1,1]){
  assert.equal(traySwipe(sign*9,-2),'scroll')
  assert.equal(traySwipe(sign*45,-49),'scroll')
  assert.equal(traySwipe(sign*120,-4),'scroll')
  assert.equal(traySwipe(sign*6,-22),'drag')
}

const card=(id,x,y)=>({id,x,y,w:80,h:60,left:-500,right:500,top:-500,bottom:500,gapX:10,gapY:10})
const positions=cards=>new Map(cards.map(c=>[c.id,[c.x,c.y]]))
for(const sign of [-1,1]){
  const a=card('a',0,0),b=card('b',110*sign,0),c=card('c',220*sign,0)
  const cards=[c,a,b],home=positions(cards)
  dragTo(cards,a,[30*sign,0])
  assert.equal(b.x,120*sign)
  assert.equal(c.x,220*sign)
  // Cross the original centre and oscillate near the old nearest-side threshold.
  for(const x of [110,109,112,180]){
    dragTo(cards,a,[x*sign,1])
    rebound(cards,a,home,16)
    assert.equal(b.x,(x+90)*sign)
    assert.equal(c.x,(x+180)*sign)
    assert.equal(b.y,0)
  }
  dragTo(cards,a,[180*sign,100])
  assert(rebound(cards,a,home,16))
  assert(b.x*sign>110&&b.x*sign<270)
  for(let i=0;i<10;i++)rebound(cards,a,home,16)
  assert.deepEqual(positions([b,c]),new Map([['b',home.get('b')],['c',home.get('c')]]))
}
{
  const a=card('a',0,0),b=card('b',0,100),c=card('c',0,200)
  c.bottom=218
  const cards=[a,c,b]
  dragTo(cards,a,[0,450])
  assert.deepEqual(cards.map(c=>c.y),[78,218,148])
  dragTo(cards,a,[100,78])
  assert.equal(a.x,100)
  assert.equal(b.x,0)
}

// A sideways push keeps a passive terminal in its column, even through another gate.
for(const [id,sign] of [['s0',-1],['l0',-1],['t0',1]]){
  const gate=card('p0',0,0),next=card('p1',100,0)
  const terminal=card(id,200,0),last=card('p2',200,90*sign)
  const cards=[gate,last,next,terminal]
  dragTo(cards,gate,[20,0])
  assert.equal(terminal.y,0)
  dragTo(cards,gate,[50,0])
  assert.deepEqual([terminal.x,terminal.y],[200,70*sign])
  assert.deepEqual([last.x,last.y],[200,140*sign])
  assert.equal(gate.x,50)
  assert.equal(next.x,140)
  dragTo(cards,terminal,[250,70*sign])
  assert.equal(terminal.x,250)
}

// A shallow corner contact should not push the whole row.
for(const sign of [-1,1]){
  const a=card('p0',0,0),b=card('p1',100,sign*62),c=card('p2',200,sign*62)
  const cards=[a,b,c],home=positions(cards)
  dragTo(cards,a,[100,0])
  assert.deepEqual([b.x,b.y,c.x,c.y],[100,sign*70,200,sign*62])
  for(let i=0;i<5;i++)rebound(cards,a,home,16)
  assert.equal(b.y,sign*70)
  dragTo(cards,a,[0,0])
  for(let i=0;i<5;i++)rebound(cards,a,home,16)
  assert.deepEqual(positions(cards),home)
}

// Redirect the end of a chain toward the empty side, without displacing
// the wired neighbour or the card that has not yet been contacted.
for(const sign of [-1,1]){
  const a=card('p0',0,0),b=card('p1',100,0),c=card('p2',200,0)
  const gate=card('p3',200,sign*85)
  c.view={left:-220,right:210,top:-200,bottom:200}
  gate.peers=[c]
  const cards=[gate,a,b,c]
  dragTo(cards,a,[25,0])
  assert.deepEqual([b.x,c.x,c.y],[115,205,0])
  dragTo(cards,a,[65,0])
  assert.deepEqual([a.x,b.x,c.x,c.y,gate.y],[65,155,210,-sign*70,sign*85])
}

// An equally clear detour should avoid lengthening the existing wire.
for(const sign of [-1,1]){
  const a=card('p0',0,0),b=card('p1',100,0),peer=card('p2',100,sign*180)
  b.view={left:-120,right:110,top:-220,bottom:220}
  b.peers=[peer]
  dragTo([a,b,peer],a,[50,0])
  assert.equal(b.y,sign*70)
}

// A terminal already beyond the toolbar needs just four more pixels.
{
  const a=card('p0',0,0),b=card('p1',100,0),s=card('s0',100,-136)
  b.view={left:-110,right:110,top:-90,bottom:30}
  s.view=b.view
  b.peers=[s]
  dragTo([a,b,s],a,[60,0])
  assert.deepEqual([a.x,b.x,b.y,s.y],[60,110,-70,-140])
}

// A landscape terminal yields along the wire direction, even when a
// vertical gesture reaches it through a gate. Only the touched lane moves.
for(const [id,sign] of [['s0',-1],['l0',-1],['t0',1]]){
  const a=card('p0',0,0),b=card('p1',0,90)
  const end={...card(id,0,170),flowAxis:'x'},peer=card('p2',115*sign,170)
  const cards=[a,b,end,peer],home=positions(cards)
  dragTo(cards,a,[0,45])
  assert.deepEqual([a.y,b.y,end.x,end.y,peer.x],[45,115,90*sign,170,180*sign])
  dragTo(cards,a,[0,0])
  for(let i=0;i<12;i++)rebound(cards,a,home,16)
  assert.deepEqual(positions(cards),home)
  const layout=pushCards([end,{...a,y:165}],a.id)
  assert.deepEqual(layout.get(id),[90*sign,170])
}

// A moderate offset warrants a side step only when the straight route
// would push another branch. Event frequency must not change the choice.
for(const steps of [1,20]){
  const a=card('p0',0,0),b=card('p1',100,42),c=card('p2',192,42)
  for(let i=1;i<=steps;i++)dragTo([a,b,c],a,[80*i/steps,0])
  assert.deepEqual([b.x,b.y,c.x,c.y],[100,70,192,42])
  const d=card('p3',0,0),e=card('p4',100,42),f=card('p5',100,114)
  for(let i=1;i<=steps;i++)dragTo([d,e,f],d,[80*i/steps,0])
  assert.deepEqual([e.x,e.y,f.y],[170,42,114])
}
