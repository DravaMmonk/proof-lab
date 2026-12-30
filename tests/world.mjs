import assert from 'node:assert/strict'
import test from 'node:test'
import {route} from '../tools/course/route.mjs'
import {homes} from '../tools/proof-world-layout.mjs'
import {course} from '../dist/course/lessons.js'
import {taskKey,recordTask} from '../dist/course/progress.js'
import {resumeCourse} from '../dist/course/library.js'
import {proofWorld} from '../dist/board/world.js'
import {portalAt} from '../dist/board/world-trails.js'
import {mapScales,mapView,focusTarget,workFrame,panExit,zoomExit,zoomIntent,pauseGate} from '../dist/board/world-camera.js'

const {lessons,sources}=course(route())
const blank=()=>({done:[],taskDone:[],taskAt:{},grants:[],sets:{},notebook:{}})
const world=(state,phone=false)=>proofWorld(lessons,sources,state,phone)
function complete(state,i){
  const l=lessons[i]
  for(const t of l.tasks)recordTask(state,l,i,t,t.config.referenceAnswer,'Circuit')
}

test('the full map has one center and all 519 editable positions in both orientations',()=>{
  for(const phone of [false,true]){
    const map=world(blank(),phone)
    assert.equal(map.tiles.length,519)
    assert.deepEqual(map.tiles.filter(t=>t.root),[map.root])
    assert.equal(lessons[map.root.index].id,'s9-5-line')
    assert.equal(map.root.step,1)
    const all=map.visible(map.width/2,map.height/2,map.width/2,map.height/2)
    assert.equal(all.length,519)
    assert.equal(new Set(all).size,519)
    for(const t of all){
      assert.equal(map.at(t.x,t.y),t)
      assert.deepEqual(map.visible(t.x,t.y,1,1),[t])
      assert(!all.some(u=>u!==t&&Math.abs(t.x-u.x)<(t.w+u.w)/2-.001&&Math.abs(t.y-u.y)<(t.h+u.h)/2-.001))
    }
    const first=map.next(0)
    const step=(across,ahead)=>phone?map.neighbor(first,across,ahead):map.neighbor(first,ahead,across)
    assert.equal(step(-1,0),map.next(1))
    assert.equal(step(0,1),map.next(2))
    assert.equal(step(1,0),map.next(3))
    const [w,h]=phone?[390,640]:[1133,600]
    const {full,near,enter,focus}=mapScales(map,w,h)
    assert(full>0&&full<near&&near<enter&&enter<focus)
    for(const t of all){
      assert((Math.abs(t.x-map.root.x)+t.w/2)*full<w/2)
      assert((Math.abs(t.y-map.root.y)+t.h/2)*full<h/2-(phone?140:85))
    }
  }
})

test('multi-step puzzles stay together and the two function trails meet at composition',()=>{
  for(const phone of [false,true]){
    const map=world(blank(),phone)
    const last=id=>map.byLevel[lessons.findIndex(l=>l.id===id)].at(-1)
    for(const group of map.byLevel)for(let i=1;i<group.length;i++)
      assert.deepEqual(group[i].paths,[group[i-1]],lessons[group[i].index].id)
    const fork=last('01-04')
    const step=(tile,across,ahead)=>phone?map.neighbor(tile,across,ahead):map.neighbor(tile,ahead,across)
    assert.equal(step(fork,-1,0).index,last('02-01').index)
    assert.equal(step(fork,1,0),last('lab-watch'))
    assert.deepEqual(step(fork,0,1).paths,[last('02-01'),last('lab-watch')])
    assert.equal(step(last('lab-watch'),0,1),last('lab-again-twice'))
    const main=lessons[map.root.index]
    assert.equal(main.optional,false)
    assert.equal(main.ancestors.length,90)
    assert(main.ancestors.every(i=>!lessons[i].optional))
  }
})

test('fog draws only starter silhouettes, even when a locked save has a solution',()=>{
  const state=blank()
  const step=lessons[2].tasks[1]
  const key=taskKey(lessons[2],step)
  Object.defineProperty(state.sets,key,{get:()=>assert.fail('read a locked draft')})
  Object.defineProperty(state.notebook,key,{get:()=>assert.fail('read a locked solution')})
  for(const phone of [false,true]){
    const map=world(state,phone)
    let cards=0,wires=0
    assert.deepEqual(map.tiles.filter(t=>t.status!=='locked'),[map.next(0)])
    for(const t of map.tiles){
      const d=map.diagram(t)
      cards+=d.cards.length
      wires+=d.wires.length
      if(t.status==='locked'){
        assert.equal(t.name,'')
        assert.equal(t.inputs.length+t.uses.length,0)
        assert(d.cards.every(c=>!c.label&&!c.origins.length))
        assert.equal(map.prerequisite(t).status,'ready')
      }
    }
    assert.equal(cards,1945)
    assert.equal(wires,374)
  }
})

test('solving reveals the neighboring forks, the steps inside each fork remain ordered',()=>{
  const state=blank()
  const original=world(state)
  complete(state,0)
  const map=world(state)
  assert.deepEqual(map.tiles.filter(t=>t.status==='ready').map(t=>t.index),[1,2,3])
  assert.equal(map.byLevel[2][1].status,'locked')
  assert.equal(map.prerequisite(map.byLevel[2][1]),map.byLevel[2][0])
  assert.deepEqual(map.tiles.map(t=>[t.x,t.y]),original.tiles.map(t=>[t.x,t.y]))
  const level=lessons[2],first=level.tasks[0]
  recordTask(state,level,2,first,first.config.referenceAnswer,'First')
  assert.equal(world(state).byLevel[2][1].status,'ready')
  assert.equal(world(state).byLevel[5][0].status,'locked')
})

test('the junction offers both approaches, a return puzzle and a way back',()=>{
  const id=key=>lessons.findIndex(l=>l.id===key)
  for(const phone of [false,true]){
    const state=blank()
    const finish=key=>{
      const i=id(key)
      complete(state,i)
      const map=world(state,phone)
      const tile=map.byLevel[i].at(-1)
      return map.directions(tile).map(({kind,other})=>[kind,lessons[other.index].id])
    }
    const first=world(state,phone)
    assert(first.byLevel[1][0].frontier)
    assert(!first.root.frontier&&!first.root.landmark)
    assert.deepEqual(first.directions(first.root),[])
    finish('01-01');finish('01-03')
    const branches=finish('01-04')
    for(const k of ['02-01','lab-watch'])assert(branches.some(([kind,key])=>kind==='trail'&&key===k))
    const entrance=finish('02-01')
    assert.deepEqual(entrance[0],['merge','lab-watch'])
    assert(entrance.some(([kind])=>kind==='far'))
    assert(!entrance.some(([,key])=>key==='02-03'))
    const join=finish('lab-watch')
    assert(join.some(([kind,key])=>kind==='trail'&&key==='02-03'))
    assert.deepEqual(finish('02-03')[0],['revisit','lab-again-twice'])
    const back=finish('lab-again-twice')
    assert(back.some(([kind,key])=>kind==='origin'&&key==='lab-watch'))
    assert(back.some(([kind,key])=>kind==='fork'&&key==='02-03'))
  }
})

test('every new exit can be reached from the discovery, including remote unlocks',()=>{
  const state=blank()
  for(const [i,l] of lessons.entries()){
    const before=world(state)
    complete(state,i)
    const after=world(state)
    const revealed=after.tiles.filter(t=>t.status==='ready'&&before.byLevel[t.index][t.step].status==='locked')
    const current=after.byLevel[i].at(-1)
    const exits=after.directions(current,revealed).map(c=>c.other)
    assert.equal(new Set(exits).size,exits.length)
    assert(revealed.every(t=>exits.includes(t)),l.id)
    assert(exits.every(t=>t!==current&&t.status!=='locked'))
  }
  const map=world(state)
  assert.equal(map.tiles.filter(t=>t.landmark).length,19)
  assert.equal(map.tiles.filter(t=>t.alternate).length,64)
  assert.deepEqual(map.directions(map.root).map(d=>d.kind),['other','other'])
  for(const tile of map.tiles.filter(t=>t.origin)){
    assert(tile.origin.returns.includes(tile))
    assert(tile.optional&&!tile.core)
    assert(lessons[tile.index].ancestors.includes(tile.origin.index))
  }
})

test('the active draft wins over old notebooks and layout changes do not edit it',()=>{
  const state=blank()
  complete(state,0)
  const board=structuredClone(lessons[0].tasks[0].start)
  const slot={name:'Unfinished',board}
  state.sets['01-01']={index:1,saves:[state.notebook['01-01'],slot]}
  board.pos.desk={s0:[-300,130],s1:[-300,0],s2:[-300,-130],t0:[300,0],t1:[300,130],t2:[300,-130]}
  const before=structuredClone(state)
  const map=world(state),d=map.diagram(map.next(0))
  assert.equal(d.wires.length,1)
  assert(d.byId.get('s0').y>d.byId.get('s2').y)
  world(state,true).discover()
  assert.deepEqual(state,before)
})

test('the overview still fits a legal draft longer than the editor coordinate range',()=>{
  const state=blank()
  const index=lessons.findIndex(l=>l.id==='01-04')
  for(const j of lessons[index].ancestors)complete(state,j)
  const nodes=Array.from({length:48},(_,i)=>({id:'p'+i,kind:'app'}))
  const links=Object.fromEntries(nodes.map(({id},i)=>[id+'.0',i?'p'+(i-1):'s0']))
  links['t0.0']='p47'
  const board={uid:48,nodes,links,pos:{}}
  state.sets['01-04']={index:0,saves:[{board}]}
  for(const phone of [false,true]){
    const map=world(state,phone),t=map.next(index)
    const {cards,wires}=map.diagram(t)
    assert.equal(wires.length,49)
    assert(cards.every(c=>Math.abs(c.x-t.x)<t.w/2&&Math.abs(c.y-t.y)<t.h/2))
  }
})

test('checked outputs feed all real uses, including fan-out, in both directions',()=>{
  const state=blank()
  lessons.forEach((l,i)=>complete(state,i))
  resumeCourse(state,lessons)
  const before=structuredClone(state)
  for(const phone of [false,true]){
    const map=world(state,phone)
    assert.equal(map.discover(0),false)
    map.diagram(map.root)
    assert.equal(map.discover(),true)
    let cards=0,wires=0,imports=0
    for(const t of map.tiles){
      assert.equal(t.status,'done')
      const d=map.diagram(t)
      cards+=d.cards.length
      wires+=d.wires.length
      imports+=t.inputs.length
      for(const c of d.cards){
        assert(Math.abs(c.x-t.x)+c.w/2<t.w/2)
        assert(Math.abs(c.y-t.y)+c.h/2<t.h/2)
      }
      for(const {from,to} of d.wires)assert(from&&to)
      for(const edge of t.inputs){
        assert(edge.from.uses.includes(edge))
        const source=map.diagram(edge.from),goal=source.byId.get(edge.goal)
        const hit=(tile,diagram,c)=>portalAt(tile,diagram,c.x+c.w*.39,c.y-c.h*.46,.45)
        assert(hit(edge.from,source,goal).uses.includes(edge))
        assert(hit(t,d,edge.card).inputs.includes(edge))
        assert(d.cards.includes(edge.card))
      }
    }
    assert.equal(cards,4849)
    assert.equal(wires,4708)
    assert.equal(imports,869)
    assert.equal(map.tiles.flatMap(t=>t.inputs).filter(e=>e.card.id.startsWith('s')).length,44)
    assert.deepEqual(map.root.inputs.map(e=>lessons[e.from.index].id).sort(),['lab-meet-order','s9-5-line','s9-5-transfer'])
    const bound=map.byLevel[lessons.findIndex(l=>l.id==='s9-5-transfer')][1]
    assert.equal(bound.uses.length,2)
    assert.equal(map.discover(),true)
    assert.equal(map.root.inputs.length,3)
    assert.equal(portalAt(map.root,map.root.diagram,0,0,.1),undefined)
  }
  assert.deepEqual(state,before)
})

test('zoom stays anchored and only a close, unlocked, centered task can snap',()=>{
  for(const phone of [false,true]){
    const map=world(blank(),phone)
    const limits=mapScales(map,phone?390:1440,phone?740:900)
    const tile=map.next(0),view={x:tile.x,y:tile.y,z:limits.near}
    const pinch=mapView(map,limits,view,view.z*2,38,24,19,12)
    assert.equal(pinch.x,view.x)
    assert.equal(pinch.y,view.y)
    assert.equal(focusTarget(map,limits,view),undefined)
    assert.equal(focusTarget(map,limits,pinch),tile)
    assert.equal(focusTarget(map,limits,{...pinch,x:tile.x+.46*tile.w}),undefined)
    assert.equal(focusTarget(map,limits,{...pinch,x:tile.x+tile.w}),undefined)
    assert.equal(mapView(map,limits,view,1e-6).z,limits.full)
    assert.equal(mapView(map,limits,view,1e6).z,limits.max)
  }
})

test('the default neighborhood fits three branches, including narrow phones',()=>{
  for(const [width,height] of [[320,520],[360,600],[375,667],[390,844],[430,930],[1024,600],[1440,900]]){
    const map=world(blank(),width<1024),limits=mapScales(map,width,height)
    assert(limits.full>0&&limits.full<limits.near)
    assert(limits.near>=.34&&limits.near*2>=limits.enter)
    assert(3*limits.near*map.w<=width)
    assert(3*limits.near*map.h<=height-260)
    const c=map.next(0)
    assert.equal(focusTarget(map,limits,{x:c.x,y:c.y,z:limits.near}),undefined)
  }
})

test('long vertical scrolling stays on the phone board until actual overscroll',()=>{
  const size={w:390,h:700,cx:195,cy:365}
  const frame=workFrame({top:-250,left:-100,right:100,bottom:1200},size,{x:0,y:-400,z:.85},.85)
  assert(!panExit(true,frame,size,99,-490,0))
  assert(!panExit(true,frame,size,0,-490,-50))
  assert(!panExit(true,frame,size,0,-680,-120))
  assert.deepEqual(panExit(true,frame,size,0,-120,-120),{x:0,y:1})
  assert.deepEqual(panExit(true,frame,size,110,0,0),{x:-1,y:0})
  assert(!panExit(false,frame,size,40,0,0))
  assert.deepEqual(panExit(false,{...frame,x:-200},size,-400,0,0),{x:1,y:0})
  assert(!zoomExit(.76,.85))
  assert(zoomExit(.58,.85))
})

test('wheel motion continues at the editor zoom floor and reversals cancel even below the threshold',()=>{
  for(const floor of [.08,.85]){
    let intent
    for(let i=0;i<3;i++)intent=zoomIntent(floor,.9,intent,i*50)
    assert(!zoomExit(intent.z,floor))
    intent=zoomIntent(floor,.9,intent,150)
    assert(zoomExit(intent.z,floor))
    assert(!zoomExit(zoomIntent(floor,.9,intent,500).z,floor))
    assert.equal(zoomIntent(floor*.5,1.01,intent,180),undefined)
    assert.equal(zoomIntent(floor,.8,null,160).z,floor*.8)
  }
})

test('the switch waits for quiet input and reversals discard the pending action',()=>{
  const queued=new Map(),events=[]
  const clock={setTimeout(fn,delay){assert.equal(delay,265);queued.set(fn,fn);return fn},clearTimeout(fn){queued.delete(fn)}}
  const gate=pauseGate(265,active=>events.push(active),clock)
  gate.wait(()=>assert.fail('old gesture'))
  gate.wait(()=>assert.fail('interrupted gesture'))
  gate.cancel()
  assert.equal(queued.size,0)
  gate.wait(()=>events.push('enter'))
  assert(!events.includes('enter'))
  for(const fn of queued.values())fn()
  assert.deepEqual(events,[true,false,true,false,true,false,'enter'])
})

test('each mathematical topic forms a connected region, with local entrances to most tasks',()=>{
  for(const phone of [false,true]){
    const {tiles}=world(blank(),phone)
    const pos=t=>lessons[t.index].tasks[t.step].config.location[+phone]
    const adjacent=(t,u)=>{
      const [x,y,w,h]=pos(t),[a,b,c,d]=pos(u)
      return x<=a+c&&a<=x+w&&y<=b+d&&b<=y+h
    }
    for(const level of ['topic','tree']){
      const groups=Map.groupBy(tiles,t=>homes.get(lessons[t.index].id)[level])
      assert.equal(groups.size,level==='tree'?38:8)
      for(const [name,list] of groups){
        const seen=new Set([list[0]])
        for(const t of seen)for(const u of list)if(adjacent(t,u))seen.add(u)
        assert.equal(seen.size,list.length,name)
      }
    }
    const transitions=tiles.filter(t=>t.step)
    assert.equal(transitions.length,159)
    assert(transitions.every(t=>adjacent(t,t.parents[0])))
    assert(tiles.filter(t=>t.parents.some(p=>adjacent(t,p))).length>=460)
    const last=t=>t.parents.reduce((a,b)=>a.index>b.index?a:b)
    assert(tiles.filter(t=>t.parents.length&&adjacent(t,last(t))).length>=410)
    assert(tiles.flatMap(t=>t.parents.filter(p=>adjacent(t,p))).length>=495)
  }
})
