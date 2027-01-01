// Reproduce the design study from checked reference boards. No game state is read.
import assert from 'node:assert/strict'
import {route} from './course/route.mjs'
import {course} from '../dist/course/lessons.js'
import {advanced,starred} from '../dist/course/advanced.js'
import {assessTask} from '../dist/core/proof.js'
import {parts} from '../dist/core/components.js'
import {groves,homes,order,worldLayouts} from './proof-world-layout.mjs'

const {lessons,sources}=course(route())
const nodes=new Map()
const key=origin=>origin.level+'@'+origin.task
const circuit=[],outputs=new Map()
let nextCard=0
function includeCircuit(task,ir,id){
  const list=[],local=new Map()
  const add=(pin,title,kind,args=[],origins=[])=>{
    assert(!local.has(pin),id+' '+pin)
    const index=nextCard++
    local.set(pin,index)
    const imports=origins.map(o=>{
      const entry=outputs.get(key(o))
      assert.equal(entry.case,o.case)
      const result=entry.goals[o.goal??0]
      assert(Number.isInteger(result),key(o))
      return result
    })
    list.push([pin,title,kind,args,imports])
    return index
  }
  for(const g of ir.given)add(g.id,g.label||g.term,0,[],ir.used.includes(g.id)?g.origins:[])
  for(const n of ir.nodes){
    if(n.binds)add(n.binds,'局部变量',1)
    const op=n.op,law=ir.laws?.[op]
    const origins=sources.has(op)?[sources.get(op)]:law?.origins
    add(n.id,law?.label||parts[op]?.[0]||op,origins?.length?3:law?4:2,n.args,origins)
  }
  const goals=ir.goals.map(g=>add(g.id,id===root?'黎曼猜想':g.statement,5,[g.root]))
  for(const c of list)c[3]=c[3].map(pin=>{
    assert(local.has(pin),id+' '+pin)
    return local.get(pin)
  })
  outputs.set(id,{case:task.creationCase??0,goals})
  circuit.push([id,task.name,list])
}
const root='s9-5-line@2'
for(const level of lessons){
  assert(homes.has(level.id),'Missing home for '+level.id)
  for(const task of level.tasks){
    const id=level.id+'@'+task.taskId
    const {pass,ir}=assessTask(task.config.referenceAnswer,task,task.cases[task.creationCase??0])
    assert(pass,id)
    if(process.argv.includes('--network'))includeCircuit(task,ir,id)
    const inputs=ir.given.filter(g=>ir.used.includes(g.id)).flatMap(g=>g.origins??[])
    const rules=ir.rules.flatMap(op=>sources.has(op)?[sources.get(op)]:ir.laws?.[op]?.origins??[])
    const from=[...new Set([...inputs,...rules].map(key))]
    const challenge=starred(level)&&advanced(level)?.kind!=='extension'
    assert(!nodes.has(id),id)
    nodes.set(id,{id,...homes.get(level.id),challenge,from,uses:[]})
    for(const source of from){
      assert(nodes.has(source)&&source!==id,'Invalid dependency '+source+' -> '+id)
      nodes.get(source).uses.push(id)
    }
  }
}
assert.equal(homes.size,lessons.length,'Remove stale homes')

function walk(starts,direction){
  const seen=new Set(starts)
  for(const id of seen)for(const next of nodes.get(id)[direction])seen.add(next)
  return seen
}

const trunk=walk([root],'from')
const shared=walk(trunk,'uses')
for(const id of trunk)shared.delete(id)
const other=[...nodes.values()].filter(n=>n.id!==root&&!n.uses.length)
const challenges=other.filter(n=>n.challenge)
const reachable=list=>list.filter(n=>shared.has(n.id)).length
const summary={
  levels:lessons.length,
  main:lessons.filter(l=>!l.optional).length,
  optional:lessons.filter(l=>l.optional).length,
  stars:lessons.filter(starred).length,
  depth:Math.max(...lessons.map(l=>l.ancestors.length))+1,
  maxExits:Math.max(...lessons.map((_,i)=>lessons.filter(l=>l.requires.includes(i)).length)),
  groves:groves.length-1,
  smallTrees:groves.slice(0,-1).reduce((n,[,trees])=>n+trees.length,0),
  tasks:nodes.size,
  reference:trunk.size,
  referenceEdges:[...trunk].reduce((total,id)=>total+nodes.get(id).from.length,0),
  directUses:[...shared].filter(id=>nodes.get(id).from.some(source=>trunk.has(source))).length,
  downstream:shared.size,
  otherTerminals:other.length,
  sharedTerminals:reachable(other),
  challengeTerminals:challenges.length,
  sharedChallengeTerminals:reachable(challenges)
}

// All three puzzles reuse a player rule. Completing any of them is optional.
const source='05-trans@1'
for(const id of ['s3-4-crt@2','s5-6-rolle@1','s7-3-inverse@1']){
  assert(challenges.some(n=>n.id===id&&n.from.includes(source)),id)
  assert(!trunk.has(id),id)
}
assert(nodes.get('lab-meet-order@2').from.includes(source))
assert(nodes.get(root).from.includes('lab-meet-order@2'))

const tasks=[...nodes.values()]
assert.equal(order.size,summary.smallTrees)
const layouts=worldLayouts(lessons)
for(const layout of Object.values(layouts)){
  layout.slots=lessons.flatMap((level,i)=>level.tasks.map(()=>layout.slots[i]))
}
if(process.argv.includes('--network'))console.log(JSON.stringify({circuit,layouts}))
else console.log(JSON.stringify(process.argv.includes('--map')?{summary,nodes:tasks,layouts}:summary,null,2))
