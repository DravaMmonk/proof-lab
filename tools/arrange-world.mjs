// Solve once at authoring time, never while opening a game or stamping a build.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {curriculumRoute} from './course/route.mjs'
import {homes,order} from './proof-world-layout.mjs'

const levels=curriculumRoute()
const key=(level,task)=>level.id+'@'+task.taskId
const last=new Map(levels.map(l=>[l.id,key(l,l.tasks.at(-1))]))
const tasks=levels.flatMap(l=>l.tasks.map((t,i)=>({
  id:key(l,t),tree:homes.get(l.id).tree,step:i,
  parents:i?[key(l,l.tasks[i-1])]:l.requires.map(id=>last.get(id)),
  returnTo:l.revisit&&last.get(l.revisit)
})))

// Signed offsets from the first puzzle. The two lessons on functions
// separate at the last application, rejoin at composition and loop back.
const opening=[
  [-1,-1,'01-letters@1'],[0,-1,'01-02@1'],
  [-1,0,'01-letters@2'],[0,0,'01-01@1'],[1,0,'01-03@1'],
  [0,1,'01-04@1'],[1,1,'01-03@choice'],[2,1,'lab-ledger@1'],
  [0,2,'01-04@2'],[1,2,'02-06@1'],[2,2,'lab-claims@1'],
  [-2,3,'02-05@1'],[-1,3,'02-01@1'],[0,3,'01-04@routes'],[1,3,'lab-watch@1'],
  [-3,3,'02-05@consume'],[-2,4,'02-nested@1'],[-1,4,'02-01@2'],[0,4,'02-03@1'],[1,4,'lab-again-twice@1'],
  [-3,4,'02-nested@choose'],[-4,4,'02-nested@2'],[-2,5,'02-two-modes@1'],[-1,5,'02-pass-id@1'],
  [0,5,'02-03@2'],[1,5,'lab-callbacks@1'],[2,5,'lab-callbacks@2'],
  [-1,6,'02-pass-id@2'],[-2,6,'02-pass-id@fixed'],[0,6,'01-05@1'],[1,6,'01-05@2']
]
// The upper and lower bounds meet at the central double cell.
const center=[
  [0,0,'s9-5-line@2'],[-1,0,'s9-5-line@1'],[-1,1,'s9-5-transfer@2'],[-1,2,'s9-5-transfer@1'],
  [-2,2,'s9-5-weight@2'],[-3,2,'s9-5-weight@1'],[0,2,'s9-5-gap@2'],[1,2,'s9-5-gap@1'],
  [2,2,'s9-5-power@3'],[2,1,'s9-5-power@2'],[2,0,'s9-5-power@1'],[3,0,'s9-5-residue@1'],
  [2,-1,'s9-5-epsilon@2'],[3,-1,'s9-5-epsilon@1'],[0,-1,'lab-meet-order@3'],
  [-1,-1,'lab-meet-order@2'],[-2,-1,'lab-meet-order@1']
]

function arrange(phone){
  const width=phone?19:26,height=phone?30:21
  // Trim corners without splitting a column into disconnected sections.
  const trim=phone?[9,6,4,3,2,1]:[5,3,2,2,1]
  const fixed=new Map(),cells=[]
  function pin(group,x,y){
    for(const [dx,dy,id] of group){
      assert(tasks.some(t=>t.id===id),'Unknown '+id)
      const cell=(y+dy)*width+x+dx
      assert(!fixed.has(cell),id)
      fixed.set(cell,id)
    }
  }
  pin(opening,phone?8:10,2)
  pin([...center,[phone?0:1,phone?1:0,'s9-5-line@2']],phone?9:12,phone?14:10)
  for(let x=0;x<width;x++){
    const cut=trim[Math.min(width-1-x,x)]||0
    for(let y=Math.floor(cut/2);y<height-Math.ceil(cut/2);y++)cells.push(y*width+x)
  }
  assert.equal(cells.length,tasks.length+1)
  const angle=k=>Math.atan2((k%width+.5)/width-.5,(Math.floor(k/width)+.5)/height-.5)
  const open=cells.filter(k=>!fixed.has(k)).sort((a,b)=>angle(b)-angle(a))
  const ids=new Map(tasks.map((t,i)=>[t.id,i]))
  const occupied=new Map([...fixed].map(([k,id])=>[id,k]))
  const loose=tasks.filter(t=>!occupied.has(t.id)).sort((a,b)=>order.get(a.tree)-order.get(b.tree))
  assert.equal(loose.length,open.length)
  loose.forEach((t,i)=>occupied.set(t.id,open[i]))
  const list=loose.map(t=>ids.get(t.id))
  const slots=tasks.map(t=>occupied.get(t.id))
  const prev=new Map()
  const nodes=tasks.map(t=>{
    const peer=prev.get(t.tree)
    prev.set(t.tree,ids.get(t.id))
    return {parents:t.parents.map(k=>ids.get(k)),step:t.step,peer,origin:ids.get(t.returnTo)}
  })
  const affected=nodes.map((_,i)=>[i])
  nodes.forEach(({parents,peer,origin},i)=>{
    for(const j of new Set([...parents,peer,origin]))if(j!=null)affected[j].push(i)
  })
  const cx=k=>k%width,cy=k=>Math.floor(k/width)
  const distances=Array.from({length:width*height},(_,k)=>Math.hypot(cx(k),cy(k)))
  function distance(a,b){
    const p=slots[a],q=slots[b]
    return distances[Math.abs(cx(p)-cx(q))+width*Math.abs(cy(p)-cy(q))]
  }
  // Prefer a walkable entrance for every task. High fan-out lessons have
  // additional long-distance exits, so their cost is capped independently.
  function cost(i){
    const {parents,peer,step,origin}=nodes[i]
    let best=100,value=0
    for(const j of parents){
      const d=distance(i,j)
      best=Math.min(best,d)
      value+=d<=1.5?0:4+Math.min(d,7)
    }
    if(parents.length)value+=(step?6:1)*((best>1.5?28:0)+best*4)
    if(peer!=null)value+=distance(i,peer)*2.2
    if(origin!=null)value+=distance(i,origin)*9
    return value
  }
  let seed=phone?791:413
  const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/4294967296)
  const choose=()=>list[Math.floor(rand()*list.length)]
  // Also move whole runs of tasks. Otherwise a short, already connected
  // lesson cannot escape a local minimum far away from its prerequisites.
  const runs=levels.map(l=>l.tasks.map(t=>ids.get(key(l,t))))
    .filter(r=>r.length>1&&r.every(i=>list.includes(i)))
  const groups=runs.map(r=>runs.filter(q=>q!==r&&q.length===r.length))
  const visited=new Int32Array(tasks.length),update=[]
  let generation=0
  function include(i){
    for(const j of affected[i])if(visited[j]!==generation){
      visited[j]=generation
      update.push(j)
    }
  }
  function score(){let v=0;for(const j of update)v+=cost(j);return v}
  function swap(a,b){const k=slots[a];slots[a]=slots[b];slots[b]=k}
  for(let pass=0;pass<3;pass++){
    const rounds=720000
    for(let n=0;n<rounds;n++){
      const g=rand()<.12?Math.floor(rand()*runs.length):-1
      const a=g<0?[choose()]:runs[g],b=g<0?[choose()]:groups[g][Math.floor(rand()*groups[g].length)]
      if(!b||a[0]===b[0])continue
      generation++
      update.length=0
      for(let i=0;i<a.length;i++){include(a[i]);include(b[i])}
      const before=score()
      for(let i=0;i<a.length;i++)swap(a[i],b[i])
      const delta=score()-before
      const temperature=(pass?7:24)*(1-n/rounds)**2
      if(delta>0&&rand()>Math.exp(-delta/temperature))for(let i=0;i<a.length;i++)swap(a[i],b[i])
    }
  }
  const rows=Array.from({length:height},()=>Array(width).fill('.'))
  for(const [k,id] of fixed)rows[cy(k)][cx(k)]=id
  for(const i of list)rows[cy(slots[i])][cx(slots[i])]=tasks[i].id
  return rows.map(row=>row.join(' '))
}
const plans={desktop:arrange(false),portrait:arrange(true)}
writeFileSync(new URL('./course/atlas-plan.json',import.meta.url),JSON.stringify(plans,null,2)+'\n')
