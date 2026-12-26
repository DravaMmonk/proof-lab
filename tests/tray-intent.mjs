import assert from 'node:assert/strict'
import {lessons} from './helpers/course.mjs'
import {deskSlot,phoneSlot} from '../dist/board/open-slot.js'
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
