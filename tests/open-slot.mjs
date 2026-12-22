import assert from 'node:assert/strict'
import {openSlot,phonePair,phoneRow} from '../dist/board/open-slot.js'

const part={w:100,h:60,gapX:10,gapY:10,left:-4800,right:4800,top:-4800,bottom:4800}
for(const z of [.6,1,1.5]){
  const view={z,left:100,right:600,top:-300,bottom:100}
  assert.deepEqual(openSlot(part,[],view,[]),[350,-100])
  const wire=Array.from({length:101},(_,i)=>({x:350,y:i*4-300}))
  const [x,y]=openSlot(part,[],view,wire,[350,-100])
  assert(Math.abs(x-350)>part.w/2)
  assert(y>=-270&&y<=70)
  const occupied=[{x:220,y:-100,w:200,h:400}]
  const [right]=openSlot(part,occupied,view,wire)
  assert(right>=380&&right<=550)
  assert.equal(openSlot(part,[{x:350,y:-100,w:500,h:400}],view,[]),null)
  const gap=[{x:200,y:-100,w:156,h:400},{x:510,y:-100,w:224,h:400}]
  assert.equal(openSlot(part,gap,view,[])[0],338)
}

const phone={z:1,left:-179,right:179,top:0,bottom:480}
const small={...part,w:140,gapX:8}
const wide={...small,w:210,h:80}
const gates=[]
for(let i=0;i<4;i++){
  const pair=phonePair(small,gates,phone,[],{})
  assert.equal(!!pair,i%2===1)
  assert(!pair?.move)
  const [x,y]=pair?.slot??phoneRow(small,gates,phone,[])
  assert(x>=-109&&x<=109)
  if(i%2){
    assert.equal(y,gates[i-1].y)
    assert(x-gates[i-1].x>=148)
  }else if(i)assert(Math.abs(y-gates[0].y)>=70)
  gates.push({...small,id:'p'+i,x,y})
}

// A wider second card may need every pixel of the row.
const first=gates[0]
const mixed=phonePair(wide,[first],phone,[],{})
assert.equal(mixed.move.x,-109)
assert.deepEqual(mixed.slot,[74,first.y])
assert.equal(phonePair(wide,[first],{...phone,right:178},[],{}),null)
assert.equal(phonePair(wide,[first],phone,[],{'t0.0':first.id}),null)
const large={...wide,id:'p1',x:0,y:150}
assert.equal(phonePair(wide,[large],phone,[],{}),null)
assert(Math.abs(phoneRow(wide,[large],phone,[])[1]-large.y)>=90)
const right={...first,x:90}
assert(phonePair(small,[right],phone,[],{}).slot[0]<=-58)
assert.equal(phonePair(small,[right,{...first,id:'t0'}],phone,[],{}),null)
