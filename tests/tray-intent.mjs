import assert from 'node:assert/strict'
import {lessons} from './helpers/course.mjs'
import {deskSlot,phoneSlot,directedSlot} from '../dist/board/open-slot.js'
import {portState} from '../dist/board/port-state.js'
import {trayIntent,recentFocus,placementGuide} from '../dist/board/tray-intent.js'

function trial(level,kind,focus={},setup=()=>{}){
  const lesson=lessons.find(l=>l.id===level),task=lesson.cases[0]
  const board=structuredClone(lesson.start)
  setup(board,lesson.tasks[0])
  const {states,expected:{values}}=portState(board,task)
  const keys=[...Object.keys(values),...Object.keys(states),...task.goals.map((_,i)=>'t'+i+'.0')]
  const ports=keys.map((key,i)=>({key,visible:true,x:i*70,y:i*80,along:i*80}))
  board.nodes.push({id:'p99',kind})
  const before=structuredClone(board)
  const result=trayIntent(board,task,ports,{states,values,...focus})
  assert.deepEqual(board,before)
  return result
}
const keys=plan=>plan.matches.map(p=>p.key)
assert.deepEqual(keys(trial('01-05','app')),['s1','s0'])
const chain=trial('01-05','app',{},b=>{
  b.nodes.push({id:'p0',kind:'app'})
  b.links={'p0.0':'s1','p0.1':'s0'}
})
assert.deepEqual(keys(chain),['s2','p0','t0.0'])
assert.equal(chain.primary.key,'p0')
assert.equal(trial('08-equivalence','app').primary.key,'p0.0')
assert.equal(trial('08-equivalence','app',{port:'l0'}).primary.key,'l0')
assert.deepEqual(keys(trial('03-01','pair')),['s1','s0','t0.0'])
assert.deepEqual(keys(trial('03-cases','either')),['s0','s1','t0.0'])
assert.equal(trial('04-03-reverse','pair').primary.key,'p0.1')
assert.deepEqual(keys(trial('04-03-reverse','pair')),['s1','s0','p0.1'])
assert.deepEqual(keys(trial('04-02','witness')),['s1','s2','t0.0'])
assert.deepEqual(keys(trial('04-01','app')),['s0','s2','t0.0'])
assert.equal(trial('03-02','left').primary.key,'t1.0')
assert.equal(trial('03-02','right').primary.key,'t0.0')
assert.equal(trial('03-02','left',{port:'t0.0'}).primary.key,'t0.0')
// 6-5 starts empty. Recreate the player's partial proof up to the last
// application so the right branch actually has its local assumption.
assert.deepEqual(keys(trial('08-refute','app',{},(b,lesson)=>{
  assert.deepEqual(b.nodes,[])
  const {nodes,links,uid}=structuredClone(lesson.config.referenceAnswer)
  b.uid=uid
  b.nodes=nodes.filter(n=>n.id!=='p5')
  b.links=Object.fromEntries(Object.entries(links).filter(([pin,id])=>!pin.startsWith('p5.')&&id!=='p5'))
})),['s1','p6','p4.0'])
const local=trial('02-nested','bind')
assert.deepEqual(keys(local),['l0','p0.0'])
const initial={nodes:[{id:'p0'}],links:{},pos:{phone:{p0:[0,0]}}}
const moved={...initial,pos:{phone:{p0:[40,80]}}}
const wired={...moved,links:{'p0.0':'s1'}}
assert.equal(recentFocus(moved,[initial],'phone').get('p0'),9)
assert.equal(recentFocus(moved,[initial],'desk').size,0)
assert.equal(recentFocus(moved,[wired],'phone').get('s1'),9)
assert.equal(recentFocus(moved,[],'phone').size,0)
for(const phone of [true,false]){
  const guide=placementGuide(trial('03-02','right',{port:'t0.0'}),phone,{w:140,h:98},[100,180])
  assert.deepEqual(guide.aim,[100,180])
  assert(guide.cost(100,180)<guide.cost(400,400))
}

// Parallel projections should keep their separate goal columns.
{
  const card={id:'p1',w:140,h:98,gapX:8,gapY:28,left:-400,right:400,top:-500,bottom:500}
  const view={left:-179,right:179,top:0,bottom:470,z:1}
  const plan=trial('03-02','right')
  const guide=placementGuide(plan,true,card,[-47,310])
  const peer={...card,id:'p0',x:74,y:310}
  const goal={...card,id:'t0',x:-47,y:417,w:82,h:60}
  const placement=phoneSlot(card,[peer,goal],view,[],[-47,310],{},{id:'t0',before:true},guide)
  assert.deepEqual(placement.slot,[-74,310])
  assert(!placement.layout)
}

// A small horizontal adjustment can keep the middle of a chain clear.
{
  const card={id:'p1',w:172,h:130,gapX:28,gapY:18,left:-500,right:500,top:-500,bottom:500}
  const view={left:-480,right:480,top:-260,bottom:260,z:1}
  const target={...card,id:'p0',x:0,y:0}
  const source={...card,id:'s0',x:-392,y:0}
  const guide={cost:(x,y)=>Math.hypot(x+200,y)}
  const placement=deskSlot(card,[source,target],view,[],[-200,0],guide,target)
  assert.equal(placement.move.id,target.id)
  assert.equal(placement.move.x,8)
  assert.equal(placement.slot[0],-192)
}

// Two taps before wiring: retain the exact socket for the intermediate B.
{
  const plan=trial('01-05','app',{recent:new Map([['p0',3]])},b=>b.nodes.push({id:'p0',kind:'app'}))
  assert.equal(plan.primary.key,'p0')
  assert.equal(plan.routes.find(r=>r.port.key==='p0').socket,'p99.1')
  assert.deepEqual(keys(plan),['s2','p0','t0.0'])
}

// A compatible source can be outside the first six, or on a board with
// an unrelated invalid wire. An incompatible selection must not steer it.
for(const invalid of [false,true]){
  const given=Array.from({length:6},()=>({type:'Bool',term:'true'}))
  given.push({type:'Nat',term:'n'})
  const task={given,goals:['Bool'],context:''}
  const board=invalid?{nodes:[{id:'p0',kind:'succ'}],links:{'p0.0':'s0'}}:{nodes:[],links:{}}
  const {states,links,expected:{values}}=portState(board,task)
  const ports=given.map((_,i)=>({key:'s'+i,along:i*10,x:i*10,y:0,visible:true}))
  const next={...board,nodes:[...board.nodes,{id:'p1',kind:'succ'}]}
  const plan=trayIntent(next,task,ports,{port:'s0',states,links,values})
  assert.deepEqual(keys(plan),['s6'])
  assert.equal(plan.primary.key,'s6')
  assert(!plan.explicit)
}

// If the only free area lies past the goal, open a row/column in front of it.
for(const phone of [true,false]){
  const point=(x,y)=>phone?[x,y]:[y,x]
  const part={id:'p1',w:70,h:70,gapX:10,gapY:10,left:35,top:35,right:900,bottom:900}
  const card=(id,u,v)=>({...part,id,x:point(u,v)[0],y:point(u,v)[1]})
  const source=card('p0',100,90),goal=card('t0',100,170)
  const view={left:0,right:300,top:0,bottom:300,z:1}
  const primary={node:'p0',input:false}
  const anchor={intent:{primary,matches:[primary],explicit:true}}
  const aim=point(100,170),guide={aim,cost:(x,y)=>Math.hypot(x-aim[0],y-aim[1])}
  const result=directedSlot(part,[source,goal],view,[],anchor,guide,phone)
  assert.deepEqual(result.slot,aim)
  assert.deepEqual(result.layout.get('t0'),point(100,250))
  assert.deepEqual(result.layout.get('p0'),point(100,90))
}

// A local input and its binder share a row on short phones. Split them
// instead of fitting the card beside the binder with a backwards wire.
{
  const part={id:'p2',w:70,h:70,gapX:10,gapY:10,left:35,top:35,right:265,bottom:900}
  const view={left:0,right:300,top:0,bottom:200,z:1}
  const cards=[{...part,id:'l1',x:90,y:45},{...part,id:'p1',x:180,y:45},{...part,id:'t0',x:150,y:125}]
  const primary={node:'p1',input:true}
  const anchor={intent:{primary,matches:[primary],explicit:true}}
  const guide={aim:[180,-35],cost:(x,y)=>Math.hypot(x-180,y+35)}
  const {slot,layout}=directedSlot(part,cards,view,[],anchor,guide,true)
  assert(layout.get('l1')[1]>=part.top&&layout.get('l1')[1]<=45)
  assert(slot[1]>=layout.get('l1')[1]+80&&layout.get('p1')[1]>=slot[1]+80)
  assert(layout.get('t0')[1]>=layout.get('p1')[1]+80)
}

// The outgoing wire of the displaced card must move with it. Scoring its
// old pixels would force the new gate out of the straight column.
{
  const part={id:'p2',w:70,h:70,gapX:10,gapY:10,left:35,top:35,right:265,bottom:900}
  const view={left:0,right:300,top:0,bottom:400,z:1}
  const cards=['p0','p1','t0'].map((id,i)=>({...part,id,x:150,y:90+i*80}))
  const primary={node:'p0',input:false,along:125}
  const sink={node:'p1',input:true,visible:true,known:true,along:135}
  const wire=[{key:'p1',x:150,y:205},{key:'t0.0',x:150,y:215}]
  const anchor={intent:{primary,matches:[primary,sink],leads:[wire]}}
  const guide={aim:[150,170],cost:(x,y)=>Math.hypot(x-150,y-170)}
  const result=directedSlot(part,cards,view,wire,anchor,guide,true)
  assert.deepEqual(result.slot,[150,170])
  assert.deepEqual(result.layout.get('p1'),[150,250])
  assert.deepEqual(result.layout.get('t0'),[150,330])
}
