// Run from the repository root with Node. This measures CPU work, never GPU
// presentation, browser frame rate or formal verification.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {network,place,spatialIndex} from './proof-network.mjs'

const read=arg=>JSON.parse(execFileSync(process.execPath,['tools/proof-world.mjs',arg]))
const {nodes}=read('--map')
const {circuit,layouts}=read('--network')
const {cards,wires,downstream,connect}=network(circuit)
const find=(task,id)=>cards.find(c=>c.task===task&&c.id===id)
const root=find('s9-5-line@2','t0')
const trans=find('05-trans@1','t0')
const bound=find('s9-5-transfer@2','t0')
const uses=wires.filter(e=>e.imported)
const pairs=new Set(uses.map(e=>e.from.task+'>'+e.to.task))
assert.deepEqual(pairs,new Set(nodes.flatMap(n=>n.from.map(from=>from+'>'+n.id))))
assert.equal(bound.uses.size,2)
assert(downstream(bound).has(root))
assert(downstream(trans).has(root))
assert.equal(connect(trans.inputs[0],root),null)
assert.equal(trans.inputs[0].from,trans.inputs[0].base)

// A second broken input must survive a repair of the first.
const cut=c=>connect(c.inputs[0],null)
const repair=c=>connect(c.inputs[0],c.inputs[0].base)
const affected=cut(trans)
assert.deepEqual(new Set(cards.filter(n=>n.dirty)),affected)
cut(bound)
repair(trans)
assert.deepEqual(new Set(cards.filter(n=>n.dirty)),downstream(bound))
repair(bound)
assert(!cards.some(n=>n.dirty))

function p95(fn,count){
  const times=[]
  for(let i=0;i<count+50;i++){
    const start=performance.now()
    fn(i)
    if(i>=50)times.push(performance.now()-start)
  }
  times.sort((a,b)=>a-b)
  return Number((times[Math.ceil(.95*count)-1]*1000).toFixed(2))
}
console.log({cards:cards.length,localWires:wires.length-uses.length,imports:uses.length,pairs:pairs.size})
for(const portrait of [false,true]){
  const arrange=()=>place(cards,circuit,portrait?layouts.portrait:layouts.desktop,portrait)
  arrange()
  const index=spatialIndex(cards)
  const width=Math.max(...cards.map(c=>c.x)),height=Math.max(...cards.map(c=>c.y))
  for(const c of cards)assert.deepEqual(index.around(c.x,c.y,120,52).map(n=>n.i),[c.i])
  assert.equal(index.around(width/2,height/2,width/2,height/2).length,cards.length)
  const sample=cards.map(n=>[n.x,n.y])
  const hitMove=p95(i=>{
    const n=cards[i%cards.length]
    const [x,y]=sample[n.i]
    index.around(x,y,85,55)
    index.move(n,x+12,y-20)
    index.move(n,x,y)
  },10000)
  assert.equal(index.around(width/2,height/2,width/2,height/2).length,cards.length)
  assert(!cards.some(n=>n.dirty))
  console.log({portrait,width,height,hitAndMoveP95us:hitMove,placementP95us:p95(arrange,100)})
}
for(const card of [bound,trans]){
  const affected=downstream(card)
  console.log({source:card.task,affected:affected.size,tasks:new Set([...affected].map(n=>n.task)).size,
    cutAndRepairP95us:p95(()=>{cut(card);repair(card)},1000)})
}
