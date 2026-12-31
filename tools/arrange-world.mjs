// Solve at authoring time. The runtime packs the resulting order at card scale.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {curriculumRoute} from './course/route.mjs'
import {homes,order} from './proof-world-layout.mjs'

const levels=curriculumRoute()
const ids=new Map(levels.map((l,i)=>[l.id,i]))
const nodes=levels.map(l=>({id:l.id,...homes.get(l.id),origin:ids.get(l.revisit),
  parents:l.requires.map(id=>ids.get(id)).sort((a,b)=>a-b)}))
const affected=nodes.map((_,i)=>[i])
nodes.forEach(({parents,origin},i)=>{
  for(const j of [...parents,origin])if(j!=null)affected[j].push(i)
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
  for(const [a,b,id] of opening)phone?pin(mid+a,1+b,id):pin(1+b,row+a,id)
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
      if(!groups.has(name))groups.set(name,{weight:g ? .22 : 1.5,x:0,y:0,members:[]})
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
  const dist=Array.from({length:width*height},(_,k)=>Math.hypot(cx(k),cy(k)))
  const distance=(i,j)=>dist[Math.abs(xs[i]-xs[j])+Math.abs(ys[i]-ys[j])*width]
  function cost(i){
    const {parents,origin}=nodes[i]
    let value=0,best=100
    for(const j of parents){
      const d=distance(i,j)
      best=Math.min(best,d)
      // The last prerequisite in the taught order often opens this puzzle.
      const next=j===parents.at(-1)
      const ahead=phone?ys[i]-ys[j]:xs[i]-xs[j]
      if(d>1.5)value+=(next?22:11)+Math.min(d,12)
      else value+=(d>1?4:0)+(ahead<0?2:ahead===0 ? .65 : 0)
    }
    if(parents.length)value+=best*1.8+(best>1.5?32:0)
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
  let seed=phone?707:3774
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
  function score(penalty){
    let v=0
    for(const j of update)v+=cost(j)
    for(const g of changed)v+=variance(g)+(penalty?fragments(g,false)*penalty+fragments(g,true)*12:0)
    return v
  }
  function swap(a,b){
    const k=slots[a]
    move(a,slots[b]);move(b,k)
  }
  for(const [rounds,heat,penalty] of [[1000000,45,0],[600000,14,0],[380000,14,62],[250000,9,390]]){
    for(let n=0;n<rounds;n++){
      const a=choose(list)
      const b=rand()<.34?choose(list):at[choose(neighbors[slots[a]])]
      if(!movable.has(b)||a===b)continue
      generation++
      update.length=0;changed.clear()
      include(a);include(b)
      // Reordering within one group cannot change its centroid or region.
      if(nodes[a].tree===nodes[b].tree)changed.clear()
      else if(nodes[a].topic===nodes[b].topic)changed.delete(nodes[a].groups[1])
      const before=score(penalty)
      swap(a,b)
      const delta=score(penalty)-before
      const temperature=heat*(1-n/rounds)**2
      if(delta>0&&rand()>Math.exp(-delta/temperature))swap(a,b)
    }
  }
  const rows=Array.from({length:height},()=>Array(width).fill('.'))
  for(const [k,id] of fixed)rows[cy(k)][cx(k)]=id
  for(const i of list)rows[cy(slots[i])][cx(slots[i])]=nodes[i].id
  return rows.map(row=>row.join(' '))
}
const plans={desktop:arrange(false),portrait:arrange(true)}
writeFileSync(new URL('./course/atlas-plan.json',import.meta.url),JSON.stringify(plans,null,2)+'\n')
