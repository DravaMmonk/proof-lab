import assert from 'node:assert/strict'
import {dragTo,rebound} from '../dist/board/drag.js'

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
