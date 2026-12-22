import assert from 'node:assert/strict'
import {openSlot} from '../dist/board/open-slot.js'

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
