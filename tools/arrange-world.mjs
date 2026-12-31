// Solve at authoring time. The runtime packs the resulting order at card scale.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {curriculumRoute} from './course/route.mjs'
import {homes,order} from './proof-world-layout.mjs'
import {course} from '../dist/course/lessons.js'

const levels=curriculumRoute()
const ids=new Map(levels.map((l,i)=>[l.id,i]))
// Widely reused parts produce many more routes after the player has solved
// a chapter. Use their authors as nearby landmarks, never as extra gates.
const {lessons,sources}=course(levels)
function citations(level){
  const cited=new Set()
  for(const t of level.tasks){
    const c=t.cases[0]
    for(const g of c.given)for(const origin of g.origins||[])cited.add(ids.get(origin.level))
    for(const {kind} of t.config.referenceAnswer.nodes){
      if(sources.has(kind))cited.add(ids.get(sources.get(kind).level))
      else for(const origin of c.laws?.[kind]?.origins||[])cited.add(ids.get(origin.level))
    }
  }
  cited.delete(ids.get(level.id))
  return [...cited]
}
const nodes=levels.map((l,i)=>({id:l.id,...homes.get(l.id),origin:ids.get(l.revisit),cites:citations(lessons[i]),
  parents:l.requires.map(id=>ids.get(id)).sort((a,b)=>a-b)}))
const affected=nodes.map((_,i)=>[i])
nodes.forEach(({parents,cites,origin},i)=>{
  for(const j of new Set([...parents,...cites,origin]))if(j!=null)affected[j].push(i)
})

// The first three exits face three different sides. The application fork
// rejoins at composition, and the first return trip sits beside its source.
const opening=[
  [-1,0,'01-02'],[0,0,'01-01'],[1,0,'01-letters'],
  [0,1,'01-03'],[-1,1,'lab-ledger'],[1,1,'lab-claims'],
  [0,2,'01-04'],[1,2,'02-06'],[-1,3,'02-01'],[1,3,'lab-watch'],
  [0,4,'02-03'],[1,4,'lab-again-twice']
]
const center=[
  [0,0,'s9-5-line'],[0,-1,'s9-5-transfer'],[1,-1,'s9-5-gap'],
  [1,0,'s9-5-power'],[1,1,'s9-5-residue']
]

function arrange(phone){
  // Equal cuts at both ends of a column taper the two placements.
  // The middle column passes through the final proof in both layouts.
  const width=phone?19:23,height=phone?24:20
  const trim=phone?[8,6,4,3,2,1]:[7,5,4,3,2,2,1,1]
  const mid=(width-1)/2,row=height/2-1
  const fixed=new Map(),cells=[]
  function pin(x,y,id){
    const cell=y*width+x
    assert(!fixed.has(cell)&&ids.has(id),id)
    fixed.set(cell,id)
  }
  for(const [a,b,id] of opening)phone?pin(mid+a,2+b,id):pin(2+b,row+a,id)
  for(const [a,b,id] of center)phone?pin(mid+a,row+b,id):pin(mid+b,row+a,id)
  for(let x=0;x<width;x++){
    const cut=trim[Math.min(width-1-x,x)]||0
    for(let y=cut;y<height-cut;y++)cells.push(y*width+x)
  }
  assert.equal(cells.length,nodes.length)
  const cx=k=>k%width,cy=k=>Math.floor(k/width)
  const angle=k=>{
    const x=(cx(k)+.5)/width-.5,y=(cy(k)+.5)/height-.5
    return phone?Math.atan2(-x,y):Math.atan2(-y,x)
  }
  const open=cells.filter(k=>!fixed.has(k)).sort((a,b)=>angle(a)-angle(b))
  const occupied=new Map([...fixed].map(([k,id])=>[id,k]))
  const loose=nodes.filter(t=>!occupied.has(t.id)).sort((a,b)=>order.get(a.tree)-order.get(b.tree))
  assert.equal(loose.length,open.length)
  loose.forEach((t,i)=>occupied.set(t.id,open[i]))
  const list=loose.map(t=>ids.get(t.id))
  const slots=nodes.map(t=>occupied.get(t.id))
  const at=new Int32Array(width*height).fill(-1)
  const xs=slots.map(cx),ys=slots.map(cy)
  const groups=new Map()
  for(const [i,n] of nodes.entries()){
    at[slots[i]]=i
    n.groups=[n.tree,'topic:'+n.topic].map((name,g)=>{
      if(!groups.has(name))groups.set(name,{weight:g ? .56 : 3.5,x:0,y:0,members:[]})
      const a=groups.get(name)
      a.members.push(i)
      a.x+=xs[i];a.y+=ys[i]
      return a
    })
  }
  const neighbors=Array.from(at,(_,k)=>[-1,0,1].flatMap(dx=>[-1,0,1].flatMap(dy=>{
    const v=k+dx+dy*width
    return (dx||dy)&&at[v]>=0&&Math.abs(cx(v)-cx(k))<=1?[v]:[]
  })))
  // Compare distances as fractions of the two map extents. Keep the
  // diagonal of one cell inside the same contact radius in both plans.
  const dist=Array.from({length:width*height},(_,k)=>21*Math.hypot(cx(k)/width,cy(k)/height))
  const distance=(i,j)=>dist[Math.abs(xs[i]-xs[j])+Math.abs(ys[i]-ys[j])*width]
  function cost(i,contact){
    const {parents,origin,cites}=nodes[i]
    let value=0,best=100
    for(const j of parents){
      const d=distance(i,j)
      best=Math.min(best,d)
      // The last prerequisite in the taught order often opens this puzzle.
      const next=j===parents[parents.length-1]
      const ahead=phone?ys[i]-ys[j]:xs[i]-xs[j]
      // The quadratic tail makes a route spanning half the map more
      // expensive than several short detours across a single branch.
      if(d>1.5)value+=(next?45:32)*contact+1.3*d+.14*d*d+1.1*Math.max(d-7,0)**2
      else value+=(d>1.2?6*contact:0)+(ahead<0?2:ahead===0 ? .65 : 0)
    }
    for(const j of cites){
      const d=distance(i,j)
      value+=.055*d*d+.26*Math.max(d-8,0)**2
    }
    if(parents.length)value+=best*1.8+(best>1.5?92*contact:0)
    if(origin!=null)value+=distance(i,origin)*6
    return value
  }
  // The sum of squared distances to a group's centroid can be updated in
  // constant time per moved puzzle. The sum of squared slot radii is fixed.
  const variance=g=>-g.weight*(g.x*g.x+g.y*g.y)/g.members.length
  function move(i,slot){
    for(const group of nodes[i].groups){
      group.x+=cx(slot)-xs[i]
      group.y+=cy(slot)-ys[i]
    }
    slots[i]=slot
    at[slot]=i
    xs[i]=cx(slot);ys[i]=cy(slot)
  }
  const seen=new Int32Array(nodes.length),queue=[]
  let visit=0
  function fragments(g,sideOnly){
    visit++
    let extra=-1
    for(const i of g.members)if(seen[i]!==visit){
      extra++
      queue.length=0
      queue.push(i);seen[i]=visit
      for(let j=0;j<queue.length;j++)for(const k of neighbors[slots[queue[j]]]){
        if(sideOnly&&Math.abs(k-slots[queue[j]])!==1&&Math.abs(k-slots[queue[j]])!==width)continue
        const v=at[k]
        if(seen[v]===visit||!nodes[v].groups.includes(g))continue
        seen[v]=visit;queue.push(v)
      }
    }
    return extra
  }
  let seed=phone?904:907
  const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/4294967296)
  const choose=a=>a[Math.floor(rand()*a.length)]
  const movable=new Set(list)
  const visited=new Int32Array(nodes.length),update=[],changed=new Set()
  let generation=0
  function include(i){
    for(const j of affected[i])if(visited[j]!==generation){
      visited[j]=generation
      update.push(j)
    }
    for(const g of nodes[i].groups)changed.add(g)
  }
  function score(penalty,contact){
    let v=0
    for(const j of update)v+=cost(j,contact)
    for(const g of changed)v+=variance(g)+(penalty?fragments(g,false)*penalty+fragments(g,true)*12:0)
    return v
  }
  function swap(a,b){
    const k=slots[a]
    move(a,slots[b]);move(b,k)
  }
  // Keep the large branches compact before rewarding individual contacts.
  // Finish with local cycles so three neighbors can trade places without
  // temporarily splitting a topic or moving the opening forks.
  const nearby=i=>at[choose(neighbors[slots[i]])]
  for(const [rounds,heat,penalty,strength,local] of [[1250000,85,0,.33],[440000,21,0,.68],
      [430000,28,92,.9],[270000,22,680,1.35],[850000,82,1200,2.6,true]]){
    for(let n=0;n<rounds;n++){
      const a=choose(list)
      const b=rand()>=.34?nearby(a):local?nearby(choose(nodes[a].parents)):choose(list)
      if(!movable.has(b)||a===b)continue
      const c=local&&rand()<.55?nearby(b):a
      if(!movable.has(c)||b===c)continue
      generation++
      update.length=0;changed.clear()
      include(a);include(b)
      if(c!==a)include(c)
      // Reordering within one group cannot change its centroid or region.
      if(nodes[a].tree===nodes[b].tree&&nodes[a].tree===nodes[c].tree)changed.clear()
      else if(nodes[a].topic===nodes[b].topic&&nodes[a].topic===nodes[c].topic)changed.delete(nodes[a].groups[1])
      const before=score(penalty,strength)
      swap(a,b)
      if(c!==a)swap(b,c)
      const delta=score(penalty,strength)-before
      const temperature=heat*(1-n/rounds)**2
      if(delta>0&&rand()>Math.exp(-delta/temperature)){
        if(c!==a)swap(b,c)
        swap(a,b)
      }
    }
  }
  for(const [name,g] of groups)assert.equal(fragments(g,false),0,name)
  const rows=Array.from({length:height},()=>Array(width).fill('.'))
  for(const [k,id] of fixed)rows[cy(k)][cx(k)]=id
  for(const i of list)rows[cy(slots[i])][cx(slots[i])]=nodes[i].id
  return rows.map(row=>row.join(' '))
}
const plans={desktop:arrange(false),portrait:arrange(true)}
writeFileSync(new URL('./course/atlas-plan.json',import.meta.url),JSON.stringify(plans,null,2)+'\n')
