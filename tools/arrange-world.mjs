// Lay out the teaching path offline. Citations are not roads. Insist on a
// common side for every door, even where the path doubles back on itself.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {curriculumRoute} from './course/route.mjs'

const levels=curriculumRoute(),spine=levels.filter(l=>l.tutorial)
const path=[],practice=new Map()
for(const l of levels)if(!l.tutorial){
  const [parent]=l.requires
  assert(!practice.has(parent))
  practice.set(parent,l)
}
// Grow from the final theorem outwards. Complete a practice trail before
// resuming at the same fork. A state only needs two cursor positions.
for(const l of spine.reverse()){
  path.push(l)
  for(let t=practice.get(l.id);t;t=practice.get(t.id))path.push(t)
}
assert.equal(path.length,levels.length)
assert.equal(path[0].id,'s9-5-line')

const side=40,center=side/2*(side+1)
const grid=Array.from({length:side*side},(_,i)=>({
  bit:1n<<BigInt(i),x:i%side-side/2,y:Math.floor(i/side)-side/2,
  near:[i-1,i+1,i-side,i+side]
}))
const start={pos:center,fork:center,seen:grid[center].bit,cost:0,targets:[grid[center]]}
const stretch=.875,drift=.14
const radius=i=>Math.sqrt(i/(.96*Math.PI))
function arrange(pitch,width){
  let states=[start]
  for(let i=1;i<path.length;i++){
    const level=path[i],back=!!level.tutorial,meet=!!level.landmark
    // Bend each approach inwards so the destination has room on all
    // four sides. Push different milestones apart in the overview.
    const reach=radius(i)
    const upcoming=path.slice(i,i+4).findIndex(l=>l.landmark)
    const r=upcoming<0?reach:reach-1.1*(1-upcoming/4)*Math.max(0,reach-7)*.65
    const angle=Math.PI+drift+(reach-radius(path.length-1))*Math.PI*2/pitch
    const x=r*Math.cos(angle)*stretch,y=r*Math.sin(angle)/stretch
    const next=new Map()
    for(const prev of states){
      const head=back?prev.fork:prev.pos
      for(const pos of grid[head].near){
        const cell=grid[pos]
        if(!cell||Math.abs(cell.x)>16||Math.abs(cell.y)>15||prev.seen&cell.bit)continue
        const seen=prev.seen|cell.bit,fork=back?pos:prev.fork
        let sides=0
        for(const j of cell.near)if(seen&grid[j].bit)sides++
        if(sides===4&&path[i+1]&&(back||!path[i+1].tutorial))continue
        if(!back&&path[i+1]&&grid[fork].near.every(j=>seen&grid[j].bit))continue
        // Follow a loose spiral. Reward shared boundary, and keep the
        // concluding problem inside its neighborhood of related exercises.
        let cost=prev.cost+(x-cell.x)**2+(y-cell.y)**2-4*sides
        cost+=14*Math.max(0,Math.hypot(cell.x/stretch,cell.y*stretch)-radius(path.length))**2
        if(meet){
          cost+=22*Math.max(0,Math.hypot(cell.x/stretch,cell.y*stretch)-8.2)**2
          for(const q of prev.targets)cost+=9*Math.max(0,5.8-Math.hypot(q.x-cell.x,q.y-cell.y))**2
          let p=prev
          for(let j=0;j<7&&p;j++,p=p.prev){
            const q=grid[p.pos]
            cost+=.65*((q.x-cell.x)**2+(q.y-cell.y)**2)
          }
        }
        const key=(seen<<22n)+BigInt(fork*2048+pos)
        if((next.get(key)?.cost??Infinity)<=cost)continue
        next.set(key,{pos,fork,seen,cost,prev,targets:meet?[...prev.targets,cell]:prev.targets})
      }
    }
    states=[...next.values()].sort((a,b)=>a.cost-b.cost).slice(0,width)
    if(!states.length)return
  }
  const cells=[]
  for(let p=states[0];p;p=p.prev)cells.push(grid[p.pos])
  return cells.reverse()
}
function rows(cells,portrait){
  const w=Math.max(...cells.map(p=>Math.abs(p.x)))
  const h=Math.max(...cells.map(p=>Math.abs(p.y)))
  const table=Array.from({length:2*(portrait?w:h)+1},()=>Array(2*(portrait?h:w)+1).fill('.'))
  cells.forEach(({x,y},i)=>{
    const [a,b]=portrait?[h-y,w+x]:[w+x,h+y]
    assert.equal(table[b][a],'.')
    table[b][a]=path[i].id
  })
  return table.map(row=>row.join(' '))
}

const cells=arrange(5.17,320)
assert(cells,'Could not fit the teaching path')
const plans={desktop:rows(cells,false),portrait:rows(cells,true)}
writeFileSync(new URL('./course/atlas-plan.json',import.meta.url),JSON.stringify(plans,null,2)+'\n')
for(const row of plans.desktop)console.log(row.split(' ').map(id=>{
  const l=levels.find(x=>x.id===id)
  return !l?' ':l.landmark?'★':id===levels[0].id?'→':l.tutorial?l.series.id:'·'
}).join(' '))
