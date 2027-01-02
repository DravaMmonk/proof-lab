import assert from 'node:assert/strict'
import test from 'node:test'
import {route} from '../tools/course/route.mjs'
import {homes} from '../tools/proof-world-layout.mjs'
import {course} from '../dist/course/lessons.js'
import {taskKey,recordTask} from '../dist/course/progress.js'
import {resumeCourse,withLibrary,buildLibrary} from '../dist/course/library.js'
import {circuitFaces} from '../dist/board/faces.js'
import {proofWorld} from '../dist/board/world.js'
import {neighborhood,sliceAt} from '../dist/board/neighborhood.js'
import {followCards,traceRoute} from '../dist/board/world-wires.js'
import {handles,bezier,diagramWires,wirePath} from '../dist/board/wire-shape.js'
import {sameGeometry} from '../dist/board/world-layout.js'
import {destinations,paintPulse} from '../dist/board/world-pulse.js'
import {mapScales,forkScale,mapView,travelView,attract,focusTarget,nextLevel,nearestReady,zoomExit,zoomIntent,pauseGate} from '../dist/board/world-camera.js'

const {lessons,sources}=course(route())
const blank=()=>({done:[],taskDone:[],taskAt:{},grants:[],sets:{},notebook:{}})
const world=(state,phone=false,screen)=>proofWorld(lessons,sources,state,phone,screen)
const known=map=>new Set(map.tasks.filter(t=>t.status!=='locked').map(t=>t.key))
function complete(state,i){
  const l=lessons[i]
  for(const t of l.tasks)recordTask(state,l,i,t,t.config.referenceAnswer,'Circuit')
}
const solved=blank()
lessons.forEach((_,i)=>complete(solved,i))
resumeCourse(solved,lessons)
const adjacent=(a,b)=>a.slot.every((v,i)=>Math.abs(v-b.slot[i])<=1)
function checkRegions(tiles){
  for(const t of tiles){
    assert(!tiles.some(u=>u!==t&&Math.abs(t.x-u.x)<(t.w+u.w)/2&&Math.abs(t.y-u.y)<(t.h+u.h)/2),t.number)
    for(const [i,p] of t.border.entries()){
      const last=t.border.at(i-1)
      assert(p[0]===last[0]||p[1]===last[1])
    }
  }
}

test('one region per level contains all task circuits and follows their real sizes',()=>{
  for(const state of [blank(),solved])for(const phone of [false,true]){
    const map=world(state,phone)
    assert.equal(map.tiles.length,406)
    assert.equal(map.tasks.length,556)
    assert.equal(lessons[map.root.index].id,'s9-5-line')
    assert.equal(map.root.sections.length,2)
    assert.equal(lessons[map.root.index].ancestors.length,163)
    assert(lessons[map.root.index].ancestors.every(i=>!lessons[i].optional))
    const all=map.visible(map.width/2,map.height/2,map.width/2,map.height/2)
    assert.equal(all.length,406)
    assert.equal(new Set(all).size,406)
    assert(all.some(t=>t.border.length>8))
    checkRegions(all)
    for(const t of all){
      assert(map.at(t.x,t.y)===t)
      assert.deepEqual(map.visible(t.x,t.y,1,1).map(u=>u.number),[t.number])
      assert.equal(t.sections.length,lessons[t.index].tasks.length)
      for(const p of t.sections){
        assert(map.at(p.x,p.y)===t)
        for(const strip of p.strips){
          const x=(strip.left+strip.right)/2,y=(strip.top+strip.bottom)/2
          assert(map.at(x,y)===t,p.key)
        }
        for(const [i,[x,y]] of p.border.entries()){
          const [u,v]=p.border.at(i-1)
          assert(x===u||y===v,p.key)
        }
        for(const c of p.diagram.cards)for(const dx of [-1,1])for(const dy of [-1,1])
          assert(map.at(c.x+dx*c.w/2,c.y+dy*c.h/2)===t,t.number+' '+c.id)
      }
    }
  }
})

test('topics form continuous trails and every entrance crosses one shared edge',()=>{
  for(const phone of [false,true]){
    const {tiles,root,neighbor}=world(blank(),phone)
    const near=(t,u)=>Math.abs(t.slot[0]-u.slot[0])+Math.abs(t.slot[1]-u.slot[1])===1
    for(const field of ['topic','tree']){
      const groups=Map.groupBy(tiles,t=>homes.get(lessons[t.index].id)[field])
      assert.equal(groups.size,field==='tree'?57:10)
      for(const [name,list] of groups){
        const seen=new Set([list[0]])
        for(const t of seen)for(const u of list)if(near(t,u))seen.add(u)
        assert.equal(seen.size,list.length,name)
      }
    }
    assert.equal(root.landmark,'黎曼猜想')
    const centers=tiles.filter(t=>t.landmark)
    assert.equal(centers.length,10)
    assert.equal(new Set(centers.map(t=>t.landmark)).size,centers.length)
    for(const t of centers){
      const region=[[0,1],[0,-1],[-1,0],[1,0]].map(d=>neighbor(t,...d)).filter(Boolean)
      assert.equal(region.length,4,t.landmark)
      assert(region.some(u=>t.parents.includes(u)),t.landmark)
    }
    for(const t of tiles){
      assert.equal(t.parents.length,+!!t.index,t.number)
      assert(t.children.length<=2,t.number)
      for(const p of t.parents){
        assert(near(p,t),t.number)
        assert(touch(p,t),t.number)
      }
    }
  }
})

function checkNetwork(map){
  assert.equal(map.routes.length,map.tiles.length-1)
  for(const tile of map.tiles){
    assert.deepEqual(tile.entries.map(r=>r.from.index),lessons[tile.index].requires)
    assert.deepEqual(tile.exits.map(r=>r.to.index).sort(),tile.children.map(t=>t.index).sort())
  }
  for(const route of map.routes){
    const {from,to,direction:[dx,dy]}=route,key=from.number+' → '+to.number
    assert(from.exits.includes(route)&&to.entries.includes(route),key)
    assert(nextLevel(map,from,dx,dy)===to&&nextLevel(map,to,-dx,-dy)===from,key)
    const points=[]
    // Sample the exact command stream used to build the canvas paths.
    traceRoute({
      moveTo(x,y){assert.equal(points.length,0);points.push([x,y])},
      lineTo(x,y){
        const [a,b]=points.at(-1)
        for(let i=1;i<=32;i++)points.push([a+(x-a)*i/32,b+(y-b)*i/32])
      },
      bezierCurveTo(a,b,c,d,x,y){
        const start=points.at(-1)
        for(let i=1;i<=32;i++)points.push(bezier(start,[a,b,c,d],[x,y],i/32))
      }
    },route)
    assert.deepEqual(points[0],[from.x,from.y],key)
    assert.deepEqual(points.at(-1),[to.x,to.y],key)
    const owners=new Set(points.map(([x,y])=>map.at(x,y)?.number))
    assert.deepEqual([...owners],[from.number,to.number],key)
  }
}

test('the packed atlas joins every pair of dependent levels without task stops or shortcuts to citations',()=>{
  for(const state of [blank(),solved])for(const phone of [false,true]){
    const scene=world(state,phone),{tiles,links}=scene
    checkNetwork(scene)
    assert.equal(links.filter(w=>w.level).length,tiles.length-1)
    assert.equal(links.length,scene.tasks.length-1)
    for(const w of links)assert(w.level?w.to.tile.parents.includes(w.from.tile):
      w.from.tile===w.to.tile&&w.from.step+1===w.to.step)
    for(const axis of ['x','y'])assert(new Set(tiles.map(t=>t[axis])).size>tiles.length*.35)
  }
})

test('fog never reads a locked draft or reveals its text or imports',()=>{
  const state=blank()
  const key=taskKey(lessons[2],lessons[2].tasks[1])
  Object.defineProperty(state.sets,key,{get:()=>assert.fail('read a locked draft')})
  Object.defineProperty(state.notebook,key,{get:()=>assert.fail('read a locked solution')})
  const map=world(state)
  assert.equal(map.tasks.filter(t=>t.status!=='locked').length,1)
  assert.equal(map.tasks.flatMap(t=>t.diagram.cards).length,2500)
  assert.equal(map.tasks.flatMap(t=>t.diagram.wires).length,732)
  for(const t of map.tasks)if(t.status==='locked'){
    assert.equal(t.inputs.length+t.uses.length,0)
    assert(t.diagram.cards.every(c=>!c.label&&!c.origins.length))
    assert(t.diagram.wires.every(w=>w.from&&w.to))
  }
  assert(map.tiles[1].frontier)
  assert(!map.root.frontier)
})

test('read-only faces cover every card and wired socket on opened and completed boards',()=>{
  for(const state of [{...blank(),developer:true,open:true},solved]){
    const library=buildLibrary(lessons,state)
    for(const part of world(state,true).tasks){
      const task=withLibrary(lessons[part.index].tasks[part.step],state,library)
      const {html}=circuitFaces(task,part.board,task.cases[0],undefined,false,false)
      const ids=new Set(Array.from(html.matchAll(/data-id="([^"]+)"/g),m=>m[1]))
      const pins=new Set(Array.from(html.matchAll(/data-port="([^"]+)"/g),m=>m[1]))
      assert.deepEqual(ids,new Set(part.diagram.byId.keys()),part.number)
      for(const {from,to,port} of part.diagram.wires){
        assert(pins.has(from.id)&&pins.has(to.id+'.'+port),part.number)
      }
    }
  }
})

function checkPaths(scene){
  for(const link of scene.links){
    const {from,to,knot,direction,level,span}=link
    const label=from.number+' → '+to.number
    assert(!('start' in link||'end' in link||'cross' in link),label)
    assert(knot&&span>=40,label)
    const [x,y]=knot,[dx,dy]=direction
    assert.equal(Math.abs(dx)+Math.abs(dy),1,label)
    const bounds=p=>p.region??(level?p.tile:p)
    const a=bounds(from),b=bounds(to)
    const inside=(t,x,y)=>t.strips.some(v=>x>=v.left&&x<v.right&&y>=v.top&&y<v.bottom)
    for(const d of [.25,12,24]){
      assert(inside(a,x-d*dx,y-d*dy),label)
      assert(inside(b,x+d*dx,y+d*dy),label)
    }
    assert(dx*(b.x-a.x)+dy*(b.y-a.y)>0,label)
  }
}

test('every prerequisite and step has one directional knot on the shared cut',()=>{
  for(const phone of [false,true])for(const state of [blank(),solved]){
    const map=world(state,phone)
    let count=0
    for(const p of map.tasks){
      const from=p.step?[p.tile.sections[p.step-1]]:p.tile.parents.map(t=>t.sections.at(-1))
      for(const a of from){
        const link=a.exits.filter(l=>l.to===p)
        assert.equal(link.length,1)
        assert(p.entries.includes(link[0]))
        count++
      }
    }
    assert.equal(count,map.tasks.length-1)
    assert.equal(map.links.length,count)
    assert.equal(map.links.filter(l=>l.from.tile!==l.to.tile).length,map.tiles.length-1)
    assert.equal(map.links.filter(l=>l.from.tile===l.to.tile).length,map.tasks.length-map.tiles.length)
    checkPaths(map)
  }
})

test('the conjunction practice route stays together and opens one step at a time',()=>{
  const ids=['5-7','5-8','5-9','5-10'].map(number=>lessons.findIndex(l=>l.number===number))
  for(const phone of [false,true]){
    for(const state of [blank(),solved]){
      const {tiles}=world(state,phone)
      for(const [j,i] of ids.entries())if(j){
        const before=tiles[ids[j-1]]
        assert(touch(tiles[i],before)&&adjacent(tiles[i],before),tiles[i].number)
      }
    }
    const state=blank()
    for(const i of lessons[ids[1]].ancestors)complete(state,i)
    let map=world(state,phone)
    for(const i of ids.slice(1,3)){
      const before=known(map)
      complete(state,i)
      map=world(state,phone)
      const next=map.tiles[i+1].active
      assert.deepEqual(destinations(map,before),[next])
      assert.deepEqual(next.entries.map(w=>w.from.index),[i])
    }
  }
})

test('the opening introduces single steps before a two-way fork, without shortcuts to cited results',()=>{
  const state=blank()
  for(const i of [0,1]){
    const before=known(world(state))
    complete(state,i)
    for(const phone of [false,true]){
      const map=world(state,phone),origin=map.tiles[i].active
      const arrivals=destinations(map,before)
      assert.deepEqual(arrivals.map(t=>t.index),[i+1])
      assert.deepEqual(origin.exits.map(w=>w.to.index),[i+1])
      const dest=arrivals[0]
      assert.equal(dest.inputs[0].from.index,0)
      assert.equal(dest.inputs[0].goal,i?'t0':'t2')
      assert.equal(origin.exits[0].solid,i===0)
      assert(map.at(dest.x,dest.y)===dest.tile)
    }
  }
  const before=known(world(state)),level=lessons[2],task=level.tasks[0]
  recordTask(state,level,2,task,task.config.referenceAnswer,'First')
  const map=world(state)
  const [a,b]=map.tiles[2].sections
  assert.equal(b.status,'ready')
  assert(map.tiles[2].active===b)
  assert.deepEqual(destinations(map,before),[b])
  const s=neighborhood(map,b),prior=s.links.find(w=>w.from.source===a)
  assert(prior.solid)
  assert.deepEqual(prior.edges.map(e=>[e.goal,e.card.id]),[['t2','s2']])
  const priorKeys=known(map)
  complete(state,2)
  for(const phone of [false,true]){
    const next=world(state,phone),origin=next.tiles[2].sections[1]
    const fork=destinations(next,priorKeys)
    assert.deepEqual(fork.map(t=>t.tile.number),['1-4','2-1'])
    for(const t of fork)assert(origin.exits.some(w=>w.to===t&&next.links.includes(w)))
    assert.equal(destinations(next,known(next)).length,0)
    assert(next.tiles[4].status==='locked')
  }
})

test('a single newly available level wins over already playable branches',()=>{
  const state=blank()
  const i=lessons.findIndex(l=>l.number==='3-1')
  for(const j of lessons[i].ancestors)complete(state,j)
  const before=known(world(state))
  complete(state,i)
  for(const phone of [false,true]){
    const map=world(state,phone)
    assert(map.tasks.filter(t=>t.status==='ready').length>1)
    const next=destinations(map,before)
    assert.deepEqual(next.map(t=>t.tile.number),['3-2'])
    const local=neighborhood(map,map.tiles[i].active)
    assert(local.tiles.some(t=>t.sections[0].source===next[0]))
  }
})

test('both newly open doors at each fork stay inside the useful screen area, even beside tall proofs',()=>{
  for(const [width,height,inset] of [[320,520,80],[390,844,125],[440,956,141],[1024,600,74],[1366,768,74]]){
    for(const state of [blank(),solved]){
      const map=world(state,width<height,{width,height}),limits=mapScales(map,width,height,inset)
      const forks=map.tiles.filter(t=>t.exits.length===2)
      assert.equal(forks.length,56)
      for(const t of forks){
        const exits=t.exits.map(({to})=>({to:{x:to.x,y:to.y,status:'ready'}}))
        const scale=forkScale({x:t.x,y:t.y,exits},limits,inset)
        for(const {to} of t.exits){
          const x=width/2+(to.x-t.x)*scale,y=height/2+(to.y-t.y)*scale
          assert(x>=35&&x<=width-35&&y>=inset+33&&y<=height-67,
            `${t.number} → ${to.number} at ${x},${y} on ${width}×${height}`)
          // With no separate route controls, taps near the center must
          // stay inside the same level, even on a short display.
          const radius=height<700?12:22
          for(const u of [-radius,0,radius])for(const v of [-radius,0,radius]){
            assert(map.at(t.x+(x+u-width/2)/scale,t.y+(y+v-height/2)/scale)===to,
              `${to.number} misses a tap at ${u},${v} on ${width}×${height}`)
          }
        }
      }
    }
  }
})

test('the middle camera pulls toward a whole level while dragging and settles without entering it',()=>{
  for(const [width,height] of [[320,520],[440,956],[1024,600],[1440,900]]){
    const map=world(blank(),width<1024,{width,height})
    const limits=mapScales(map,width,height)
    const z=limits.near
    for(const t of map.tiles){
      const raw={x:t.x+14/z,y:t.y-9/z,z}
      assert(map.at(raw.x,raw.y)===t)
      const pulled=attract(t,raw,limits)
      assert(pulled.x<raw.x&&pulled.x>t.x)
      assert(pulled.y>raw.y&&pulled.y<t.y)
      assert.deepEqual(attract(t,pulled,limits,true),{x:t.x,y:t.y,z})
      assert.equal(focusTarget(map,limits,pulled),undefined)
      const reading={...raw,z:z*2}
      assert.equal(attract(t,reading,limits,true),reading)
      const edge={x:t.right,y:t.y,z}
      assert.equal(attract(t,edge,limits),edge)
      const distant={...raw,x:t.x+width/z}
      assert.equal(attract(t,distant,limits,true),distant)
    }
  }
})

test('finishing a branch points to an available level without inventing an exit',()=>{
  const state=blank(),end=lessons.findIndex(l=>l.id==='lab-ledger')
  for(const i of lessons[end].ancestors)complete(state,i)
  const before=known(world(state))
  complete(state,end)
  for(const phone of [false,true]){
    const map=world(state,phone),from=map.tiles[end]
    assert.deepEqual(destinations(map,before),[])
    const next=nearestReady(map,from)
    assert.equal(next.status,'ready')
    assert.equal(next.number,'2-1')
    assert.equal(from.exits.length,0)
    assert.equal(nearestReady(world(solved,phone),from),undefined)
  }
})

test('the next task of one level stays on the reading axis and respects its lock',()=>{
  const state=blank(),index=lessons.findIndex(l=>l.id==='01-03')
  for(const i of lessons[index].ancestors)complete(state,i)
  for(const unlocked of [false,true]){
    if(unlocked){
      const level=lessons[index],task=level.tasks[0]
      recordTask(state,level,index,task,task.config.referenceAnswer,'Proof')
    }
    for(const phone of [false,true]){
      const map=world(state,phone),[a,b]=map.tiles[index].sections
      const scene=neighborhood(map,a)
      const link=scene.links.find(w=>w.to.source===b)
      assert.equal(scene.anchor.number,'1-3.1')
      assert.equal(link.to.number,'1-3.2')
      assert(phone?link.to.top>scene.center.bottom:link.to.left>scene.center.right)
      const preview=sliceAt(scene,link.to.x,link.to.y,440,650)
      assert.equal(preview.sections[0].source,b)
      assert.equal(preview.status,unlocked?'ready':'locked')
      checkPaths(scene)
    }
  }
})

test('direct tasks keep their entrances and adjacent levels fill only vacant positions on the local canvas',()=>{
  for(const phone of [false,true]){
    const map=world(solved,phone)
    const positions=map.tasks.flatMap(t=>t.diagram.cards.map(c=>[c.x,c.y]))
    for(const p of map.tasks){
      const s=neighborhood(map,p),[base,...neighbors]=s.tiles
      assert.equal(base.index,p.index)
      const wires=[...p.entries,...p.exits]
      assert.equal(s.links.length,wires.length)
      const direct=new Set(wires.map(w=>w.from===p?w.to:w.from))
      const levels=new Set(Array.from(direct,q=>q.tile))
      const nearby=map.tiles.filter(t=>t!==p.tile&&!levels.has(t)&&adjacent(t,p.tile))
      const parts=new Set(neighbors.map(n=>n.sections[0].source))
      assert.equal(parts.size,neighbors.length)
      for(const q of direct)assert(parts.delete(q))
      assert.equal(parts.size,Math.min(nearby.length,Math.max(0,8-direct.size)))
      for(const q of parts)assert(nearby.includes(q.tile)&&q===q.tile.active)
      for(const link of s.links){
        const wire=wires.find(w=>w.from===link.from.source&&w.to===link.to.source)
        assert(wire)
        assert.equal(wire.edges,link.edges)
        assert.equal(wire.solid,link.solid)
      }
      checkRegions(s.tiles)
      for(const tile of neighbors){
        assert(sliceAt(s,tile.x,tile.y,360,620)===tile)
        assert(tile.w===tile.sections[0].source.w&&tile.h===tile.sections[0].source.h)
      }
      checkPaths(s)
    }
    assert.deepEqual(map.tasks.flatMap(t=>t.diagram.cards.map(c=>[c.x,c.y])),positions)
    const locked=world(blank(),phone)
    const s=neighborhood(locked,locked.tasks[0])
    assert.equal(s.tiles.length,locked.tiles.filter(t=>adjacent(t,locked.tiles[0])).length)
    assert.equal(s.links.length,1)
    for(const t of s.tiles.slice(1)){
      const {source}=t.sections[0]
      const [dx,dy]=source.tile.slot.map((v,i)=>v-locked.tiles[0].slot[i])
      assert.deepEqual([Math.sign(t.x),Math.sign(t.y)],[dx,dy])
    }
    assert(!sliceAt(s,0,0,390,844))
    for(const t of s.tiles.slice(1))assert.equal(sliceAt(s,t.x,t.y,390,844).status,'locked')
  }
})

test('reloading untouched draft slots preserves the opening arrangement in both projections',()=>{
  const state={...blank(),developer:true,open:true}
  for(const l of lessons)for(const t of l.tasks){
    state.sets[taskKey(l,t)]={index:0,saves:[{board:structuredClone(t.start)}]}
  }
  for(const phone of [false,true]){
    const original=world({...state,sets:{}},phone),reopened=world(state,phone)
    const geometry=p=>[p.w,p.h,p.u,p.v,p.diagram.cards.map(c=>[c.id,c.dx,c.dy,c.w,c.h])]
    assert.deepEqual(reopened.tasks.map(geometry),original.tasks.map(geometry))
  }
})

test('resizing an unopened neighbor preserves its references and never replaces a measured save',()=>{
  const samples=new WeakMap()
  const map=world(solved,true,{width:320,height:520,samples})
  const to=map.tasks.find(p=>p.entries.some(l=>l.edges.length)&&p.diagram.wires.length)
  const board=structuredClone(to.board),wire=to.entries.find(w=>w.edges.length)
  const edges=wire.edges.map(e=>e.card)
  const boxes=new Map(to.diagram.cards.map((c,i)=>[c.id,{x:i*20,y:i*155,w:112,h:93,ports:{}}]))
  map.sizePreview(to,{boxes})
  assert.equal(samples.has(to.board),false)
  assert.deepEqual(to.board,board)
  assert(to.entries.includes(wire))
  for(const [i,edge] of wire.edges.entries()){
    assert.equal(edge.card,edges[i])
    assert.equal(edge.card.h,93)
  }
  checkPaths(neighborhood(map,to))
  map.repack()
  checkPaths(map)
  const measured={boxes:new Map(Array.from(boxes,([id,c])=>[id,{...c,h:101}]))}
  samples.set(to.board,measured)
  map.update(to,to.board)
  map.sizePreview(to,{boxes})
  assert.equal(to.sample,measured)
  assert(to.diagram.cards.every(c=>c.h===101))
})

test('the active draft wins over old notebooks and layout changes do not edit it',()=>{
  const state=blank()
  complete(state,0)
  const board=structuredClone(lessons[0].tasks[0].start)
  const slot={name:'Unfinished',board}
  state.sets['01-01']={index:1,saves:[state.notebook['01-01'],slot]}
  board.pos.desk={s0:[-300,130],s1:[-300,0],s2:[-300,-130],t0:[300,0],t1:[300,130],t2:[300,-130]}
  const before=structuredClone(state)
  const map=world(state),d=map.tasks[0].diagram
  assert.equal(d.wires.length,1)
  assert(d.byId.get('s0').y>d.byId.get('s2').y)
  world(state,true)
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
    const map=world(state,phone),t=map.tiles[index].active
    const {cards,wires}=t.diagram
    assert.equal(wires.length,49)
    assert(cards.every(c=>Math.abs(c.x-t.x)<t.w/2&&Math.abs(c.y-t.y)<t.h/2))
    const top=Math.min(...map.tiles.map(b=>b.extent.top))
    const bottom=Math.max(...map.tiles.map(b=>b.extent.bottom))
    assert(Math.abs((bottom+top)/2-map.root.y)<map.height*.03)
  }
})

test('all checked origins and fan-out preserve their exact output indices',()=>{
  const before=structuredClone(solved)
  for(const phone of [false,true]){
    const map=world(solved,phone)
    const inputs=map.tasks.flatMap(p=>p.inputs)
    // The reference network uses 1,052 imports across 847 task pairs.
    // In 1-3.2 the player also sees the unused Boolean from task 1.
    assert.equal(inputs.length,1053)
    assert.equal(inputs.filter(e=>e.card.id[0]==='s').length,49)
    assert.equal(map.tasks.reduce((n,p)=>n+new Set(p.inputs.map(e=>e.from)).size,0),848)
    assert.equal(map.links.filter(l=>l.solid).length,89)
    assert.equal(map.tasks.flatMap(t=>t.diagram.cards).length,5431)
    assert.equal(map.tasks.flatMap(t=>t.diagram.wires).length,5316)
    const timer=map.tasks.find(t=>t.key==='lab-timer@2')
    assert.deepEqual(timer.inputs.map(e=>e.from.number).sort(),['15-1.2','16-3','16-4'])
    assert.deepEqual(timer.entries.map(e=>e.from.number),['16-6.1'])
    for(const p of map.tasks){
      assert.equal(p.status,'done')
      assert(p.diagram.wires.every(e=>e.from&&e.to))
      for(const e of p.inputs){
        assert(e.from.uses.includes(e))
        assert(e.from.diagram.byId.has(e.goal)&&p.diagram.cards.includes(e.card))
        const direct=p.step?e.from===p.tile.sections[p.step-1]:
          p.tile.parents.includes(e.from.tile)&&e.from===e.from.tile.sections.at(-1)
        assert.equal(e.from.exits.some(l=>l.edges.includes(e)),direct,p.key)
      }
    }
    const final=map.root.sections.at(-1)
    assert.deepEqual(final.inputs.map(e=>lessons[e.from.index].id).sort(),['lab-meet-order','s9-5-line','s9-5-transfer'])
    const bound=map.tiles[lessons.findIndex(l=>l.id==='s9-5-transfer')].sections[1]
    assert.equal(bound.uses.length,2)
  }
  assert.deepEqual(solved,before)
})

test('an optional implementation updates the source index without adding any road',()=>{
  const map=world(solved)
  for(const [origin,id] of [['07-and','lab-same'],['lab-nest','lab-period-sum']]){
    const source=map.tiles.find(t=>lessons[t.index].id===origin).sections[0]
    const target=map.tiles.find(t=>lessons[t.index].id===id).sections[0]
    const task=lessons[target.index].tasks[target.step]
    const inputs=()=>target.inputs.filter(e=>e.from===source)
    const direct=target.entries.map(w=>w.from.key)
    assert(!target.tile.ancestors.includes(source.index))
    assert.equal(inputs().length,0)
    map.update(target,task.config.alternativeAnswer)
    map.repack()
    assert.equal(inputs().length,1)
    assert.deepEqual(target.entries.map(w=>w.from.key),direct)
    assert(!source.exits.some(w=>w.to===target))
    assert(source.uses.includes(inputs()[0]))
    map.update(target,task.config.referenceAnswer)
    map.repack()
    assert.equal(inputs().length,0)
    assert(!source.uses.some(e=>e.to===target))
  }
})

test('an indirect import stays traceable through edits without adding a shortcut',()=>{
  const map=world(solved)
  const edge=map.tasks.flatMap(p=>p.inputs).find(e=>e.card.id[0]==='p'&&e.from.index!==e.to.index&&
    !e.to.tile.parents.includes(e.from.tile))
  const {from,to}=edge
  const uses=from.uses.length
  assert(!from.exits.some(w=>w.to===to))
  map.update(to,{nodes:[],links:{},pos:{}})
  assert(!from.uses.includes(edge))
  map.update(to,solved.notebook[to.key].board)
  assert.equal(from.uses.length,uses)
  assert(from.uses.some(e=>e.to===to&&e.card.id===edge.card.id&&to.inputs.includes(e)))
  assert(!from.exits.some(w=>w.to===to))
})

test('local edits immediately detach and restore earned sources before packing the atlas',()=>{
  for(const phone of [false,true]){
    const map=world(solved,phone)
    const {from,to:part,card}=map.links.flatMap(l=>l.edges).find(e=>e.card.id.startsWith('p'))
    const board=solved.notebook[part.key].board
    const uses=from.uses.length,links=map.links.length
    const original=map.links
    map.update(part,{nodes:[],links:{},pos:{}})
    assert.equal(map.links,original)
    assert(!from.uses.some(e=>e.to===part&&e.card.id===card.id))
    for(const p of [part,from])checkPaths(neighborhood(map,p))
    map.update(part,board)
    map.update(part,board)
    assert.equal(from.uses.length,uses)
    const wire=from.exits.find(w=>w.to===part)
    const edge=wire.edges.find(e=>e.card.id===card.id)
    assert(edge&&edge.card===part.diagram.byId.get(card.id))
    assert(part.entries.includes(wire))
    map.repack()
    assert(map.links.includes(wire))
    assert.equal(map.links.length,links)
    checkPaths(map)
  }
})

test('a measured workbench expands in place and preserves socket offsets',()=>{
  for(const phone of [false,true]){
    const state=blank(),samples=new WeakMap()
    const map=world(state,phone,{width:450,samples})
    const tile=map.tiles[0],p=tile.active
    const board=structuredClone(lessons[0].tasks[0].start)
    const old=tile.w,boxes=new Map()
    for(const [i,c] of p.diagram.cards.entries())boxes.set(c.id,{x:i*300,y:i*250,w:206,h:111,ports:{0:[5,-11]}})
    samples.set(board,{width:450,boxes})
    const original=map.seams
    map.update(p,board)
    assert.equal(map.seams,original)
    assert.equal(tile.w,old)
    const preview=neighborhood(map,p)
    assert(preview.anchor.w>old)
    checkPaths(preview)
    map.repack()
    const packed=map.seams
    assert.notEqual(packed,original)
    checkNetwork(map)
    map.repack()
    assert.equal(map.seams,packed)
    assert(tile.w>old)
    const s=neighborhood(map,p)
    for(const part of [p,s.center])for(const c of part.diagram.cards){
      assert.equal(c.w,206);assert.equal(c.h,111)
      assert.equal(c.x-part.x+part.u,boxes.get(c.id).x)
      assert.equal(c.y-part.y+part.v,boxes.get(c.id).y)
      assert.deepEqual(c.ports[0],[5,-11])
    }
    checkRegions(map.tiles)
    checkRegions(s.tiles)
  }
})

test('only remounts with the same cards and sockets reuse measured geometry',()=>{
  const shape=(x,pins)=>({boxes:new Map([['s0',{x,y:42,w:138,h:78,ports:pins}]])})
  const original=shape(0,{'-1':[69,0]})
  assert(!sameGeometry(undefined,original))
  assert(sameGeometry(original,shape(0,{'-1':[68.99,0]})))
  assert(!sameGeometry(original,shape(0,{})))
  assert(!sameGeometry(original,shape(0,{'-1':[68,0]})))
  assert(!sameGeometry(original,shape(14,{'-1':[69,0]})))
})

test('a task keeps its measured frame, wiring and sockets across previews and atlas packing',()=>{
  for(const phone of [true,false]){
    const samples=new WeakMap(),m=world(solved,phone,{samples})
    const level=m.tiles.find(t=>lessons[t.index].id==='02-nested')
    const [a,b]=level.sections
    const board=a.board
    const boxes=new Map(a.diagram.cards.map((c,i)=>[c.id,{
      x:phone?i%2*136:i*198,y:phone?i*122:i%2*152,w:106,h:82,ports:{'-1':[0,41],0:[0,-41]}
    }]))
    const frame={x:84,y:120,w:508,h:554}
    samples.set(board,{boxes,frame})
    m.update(a,board)
    const shape=p=>[p.u,p.v,p.w,p.h,p.diagram.cards.map(c=>[c.id,c.dx,c.dy,c.ports]),
      p.diagram.wires.map(e=>[e.from.id,e.to.id,e.port])]
    const expected=shape(a)
    m.repack()
    const preview=neighborhood(m,b,frame)
    const part=preview.tiles.find(t=>t.number===a.number).sections[0]
    assert.deepEqual(shape(part),expected)
    assert.deepEqual(shape(a),expected)
    assert.deepEqual(shape(neighborhood(m,a,{...frame,w:850,h:920}).center),expected)
    // Only the outer shoulders can remain on the common edge.
    for(const [[x,y],[u,v]] of preview.seams){
      if(phone&&y===v&&y===preview.anchor.top)assert(x>=0||u<=0)
      if(!phone&&x===u&&x===preview.anchor.left)assert(y>=0||v<=0)
    }
    checkPaths(preview)
  }
})

test('direct wires use the original socket tangents in both orientations',()=>{
  for(const phone of [false,true]){
    const xy=(u,v)=>phone?[v,u]:[u,v]
    const a=xy(0,0),b=xy(400,0)
    const control=handles(...a,...b,phone)
    assert.equal(wirePath(a,b,phone,[a,b,xy(180,60)]),wirePath(a,b,phone))
    assert.deepEqual(control,[...xy(204,0),...xy(196,0)])
    assert.deepEqual(bezier(a,control,b,.5),xy(200,0))
    const end=xy(-200,90)
    assert.deepEqual(handles(...a,...end,phone),[...xy(102,0),...xy(-302,90)])
  }
})

test('the opening and checked circuits leave space between wires and unrelated sockets',()=>{
  for(const phone of [false,true])for(const state of [{...blank(),developer:true,open:true},solved]){
    for(const {diagram,number} of world(state,phone).tasks){
      const {pins,paths}=diagramWires(diagram,phone)
      for(const {input,output,d} of paths){
        const label=number+' '+output+' → '+input
        const other=Array.from(pins).filter(([key])=>key!==input&&key!==output)
        const coords=d.slice(1).replace(' C',' ').split(' ').map(Number)
        assert.deepEqual(coords.slice(0,2),pins.get(output),label)
        assert.deepEqual(coords.slice(-2),pins.get(input),label)
        assert(coords.every(Number.isFinite),label)
        // Sample each cubic separately, including the tight gaps on phones.
        for(let i=2;i<coords.length;i+=6){
          const a=coords.slice(i-2,i),h=coords.slice(i,i+4),b=coords.slice(i+4,i+6)
          const steps=Math.max(5,Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/3))
          for(let j=0;j<=steps;j++){
            const [x,y]=bezier(a,h,b,j/steps)
            for(const [key,[u,v]] of other){
              // A socket radius of 11 plus half a lit wire's 6px stroke.
              if((x-u)**2+(y-v)**2<14**2)assert.fail(label+' touches '+key)
            }
          }
        }
      }
    }
  }
})

test('the unlock pulse crosses just the doorway, with no lead to a card',()=>{
  const arcs=[]
  const ctx={save(){},restore(){},beginPath(){},fill(){},stroke(){},arc(x,y,r){arcs.push({x,y,r})}}
  const wires=[{knot:[200,100],direction:[0,-1],span:120}]
  for(const progress of [.1,.7])paintPulse(ctx,{}, {wires,progress},1,{})
  assert.equal(arcs.length,4)
  assert(arcs.every(p=>p.x===200&&Math.abs(p.y-100)<12))
  assert(arcs[1].y>100&&arcs[3].y<100)
})

test('map travel eases at both ends and keeps a zoom anchor fixed through the trip',()=>{
  const from={x:0,y:0,z:1},to={x:75,y:150,z:4}
  assert.deepEqual(travelView(from,to,0),from)
  assert.deepEqual(travelView(from,to,1),to)
  const mid=travelView(from,to,.5)
  assert.equal(mid.z,2)
  for(const p of [.01,.25,.5,.75,.99]){
    const {x,y,z}=travelView(from,to,p)
    assert(Math.abs((100-x)*z-100)<1e-8)
    assert(Math.abs((200-y)*z-200)<1e-8)
  }
  const pan=p=>travelView(from,{x:100,y:0,z:1},p).x
  assert(pan(.1)<5&&pan(.5)===50&&pan(.9)>95)
})

test('zoom stays anchored and only a close, unlocked, centered level can snap',()=>{
  for(const phone of [false,true]){
    const map=world(blank(),phone)
    const limits=mapScales(map,phone?390:1440,phone?740:900)
    const tile=map.tiles[0],view={x:tile.x,y:tile.y,z:limits.near}
    const pinch=mapView(map,limits,view,view.z*2,38,24,19,12)
    assert.equal(pinch.x,view.x)
    assert.equal(pinch.y,view.y)
    assert.equal(focusTarget(map,limits,view),undefined)
    assert(focusTarget(map,limits,{...pinch,z:limits.enter})===tile)
    assert.equal(focusTarget(map,limits,{...pinch,z:limits.enter,x:tile.x+.46*tile.w}),undefined)
    assert.equal(focusTarget(map,limits,{...pinch,z:limits.enter,x:tile.x+tile.w}),undefined)
    assert.deepEqual(mapView(map,limits,view,1e-6,32,-43),{x:map.root.x,y:map.root.y,z:limits.full})
    for(const sx of [-1,1])for(const sy of [-1,1]){
      const pan=mapView(map,limits,view,view.z,sx*map.width,sy*map.height,0,0)
      assert(map.at(pan.x,pan.y))
    }
    assert.equal(mapView(map,limits,view,1e6).z,limits.max)
  }
})

test('every board, locked sibling and internal gap selects one level with one playable destination',()=>{
  const state=blank()
  complete(state,0)
  complete(state,1)
  const partial=structuredClone(state),first=lessons[2].tasks[0]
  recordTask(partial,lessons[2],2,first,first.config.referenceAnswer,'First')
  for(const phone of [false,true]){
    for(const progress of [state,partial,solved]){
      const map=world(progress,phone)
      assert.equal(map.tiles[2].status,progress===solved?'done':'ready')
      if(progress!==solved)assert.equal(map.tiles[2].active.step,progress===state?0:1)
      const limits=mapScales(map,phone?440:1366,phone?956:768)
      for(const p of map.tasks){
        const t=p.tile,target=t.status==='locked'?undefined:t
        assert.equal(t.title,target&&lessons[t.index].name)
        if(target)assert.notEqual(target.active.status,'locked')
        for(const c of p.diagram.cards)assert(map.at(c.x,c.y)===t,p.key)
        assert(focusTarget(map,limits,{x:p.x,y:p.y,z:limits.enter})===target,p.key)
        if(!p.step)continue
        const previous=p.tile.sections[p.step-1],y=(previous.bottom+p.top)/2
        assert(map.at(p.x,y-1)===t)
        assert(map.at(p.x,y+1)===t)
        assert(focusTarget(map,limits,{x:p.x,y,z:limits.enter})===target)
      }
    }
  }
})

test('the full map and focus thresholds fit both screen orientations',()=>{
  for(const [width,height] of [[320,520],[360,600],[375,667],[390,844],[430,930],[1024,600],[1440,900]]){
    const map=world(blank(),width<1024,{width,height}),limits=mapScales(map,width,height)
    const {full,near,enter,max}=limits
    assert(full>0&&2*full<near&&near<enter&&enter<max)
    assert(2.4*near*map.w<=width+.001)
    assert(2.3*near*map.h<=height)
    for(const t of map.tiles){
      assert((Math.abs(t.x-map.root.x)+t.w/2)*full<width/2)
      assert((Math.abs(t.y-map.root.y)+t.h/2)*full<height/2-70)
    }
  }
})

test('middle and overview share the same cuts and allow panning far outside the editor ring',()=>{
  for(const state of [blank(),solved])for(const phone of [false,true]){
    const map=world(state,phone)
    const limits=mapScales(map,phone?390:1366,phone?844:768)
    const {width,height,near:z}=limits
    const start=map.tiles[0]
    const visible=map.visible(start.x,start.y,width/2/z,height/2/z)
    assert(visible.length>9)
    assert(visible.some(t=>!adjacent(t,start)))
    // The first lesson is on the outside of the spiral. The central
    // puzzle is surrounded in all four quadrants at reading scale.
    for(const dx of [-1,1])for(const dy of [-1,1]){
      assert(map.at(map.root.x+dx*width/2/z,map.root.y+dy*height/2/z))
    }
    const [dx,dy]=map.tiles[1].slot.map((v,i)=>v-start.slot[i])
    assert(nextLevel(map,start,dx,dy)===map.tiles[1])
    for(const p of map.tiles){
      const view=mapView(map,limits,{x:start.x,y:start.y,z},z,(start.x-p.x)*z,(start.y-p.y)*z,0,0)
      assert(map.at(view.x,view.y)===p,p.number)
      assert.deepEqual(attract(p,view,limits,true),{x:p.x,y:p.y,z})
    }
  }
})

test('wheel motion continues at the editor zoom floor and reversals cancel even below the threshold',()=>{
  for(const floor of [.08,.85]){
    let intent
    intent=zoomIntent(floor,.9,intent,0)
    assert(!zoomExit(intent.z,floor))
    assert(zoomExit(floor*Math.exp(-100*.0016),floor))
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

function touch(a,b){
  return a.strips.some(p=>b.strips.some(q=>
    (p.right===q.left||q.right===p.left)&&Math.min(p.bottom,q.bottom)>Math.max(p.top,q.top)||
    (p.top===q.bottom||q.top===p.bottom)&&Math.min(p.right,q.right)>Math.max(p.left,q.left)))
}

test('the atlas is a centered cluster with a connected, uneven outline',()=>{
  for(const state of [blank(),solved])for(const phone of [false,true]){
    const m=world(state,phone)
    const {width,height,root}=m
    assert.equal(width>height,!phone)
    assert.equal(root.x,width/2)
    assert.equal(root.y,height/2)
    assert(m.at(root.x,root.y)===root)
    for(const x of [1,width-1])for(const y of [1,height-1]){
      assert.equal(m.at(x,y),undefined)
      assert.deepEqual(m.visible(x,y,1,1),[])
    }
    const connected=new Set([root])
    for(const a of connected)for(const b of m.tiles)if(!connected.has(b)&&touch(a,b))connected.add(b)
    assert.equal(connected.size,m.tiles.length)
    // The actual occupied area should be balanced about the central proof.
    // The individual edges need not be symmetric or fit a fixed curve.
    let area=0,mx=0,my=0
    const strips=[]
    for(const t of m.tiles)for(const [i,b] of t.strips.entries()){
      assert(b.right>b.left&&b.bottom>b.top)
      assert(b.left>=0&&b.top>=0&&b.right<=width&&b.bottom<=height)
      if(i){
        const prev=t.strips[i-1]
        assert.equal(prev.bottom,b.top)
        assert(prev.right>b.left&&prev.left<b.right)
      }
      const x=(b.left+b.right)/2,y=(b.top+b.bottom)/2
      const size=(b.right-b.left)*(b.bottom-b.top)
      area+=size;mx+=x*size;my+=y*size
      assert(m.at(x,y)===t)
      strips.push({...b,col:t.slot[0]})
    }
    assert(Math.abs(mx/area/width-.5)<.03&&Math.abs(my/area/height-.5)<.03)
    assert(area>width*height*.65&&area<width*height*.86)
    const cuts=[...new Set(strips.flatMap(s=>[s.top,s.bottom]))].sort((a,b)=>a-b)
    let inlets=0
    for(const y of cuts.slice(0,-1)){
      const row=strips.filter(p=>p.top<=y&&p.bottom>y).sort((a,b)=>a.left-b.left)
      assert.equal(m.at(row[0].left-1,y),undefined)
      assert.equal(m.at(row.at(-1).right,y),undefined)
      for(let i=1;i<row.length;i++){
        const a=row[i-1],b=row[i]
        assert(a.right<=b.left)
        if(a.right===b.left)continue
        assert(b.col>a.col+1)
        assert.equal(m.at((a.right+b.left)/2,y),undefined)
        inlets++
      }
    }
    assert(inlets>0)
    const ends=new Map()
    for(const [[x,y],[u,v]] of m.seams){
      const axis=x===u?'v'+x:'h'+y,start=x===u?y:x,end=x===u?v:u
      assert(start<end&&start>(ends.get(axis)??-Infinity))
      ends.set(axis,end)
    }
  }
})

test('the atlas camera can center every task along the uneven outer edge',()=>{
  for(const state of [blank(),solved])for(const phone of [false,true]){
    const m=world(state,phone),limits=mapScales(m,phone?390:1366,phone?844:768)
    const z=limits.near,base={x:m.root.x,y:m.root.y,z}
    for(const p of m.tasks){
      const view=mapView(m,limits,base,z,(base.x-p.x)*z,(base.y-p.y)*z,0,0)
      assert(Math.abs(view.x-p.x)<.01&&Math.abs(view.y-p.y)<.01,p.number)
      assert(m.at(view.x,view.y)===p.tile,p.number)
    }
  }
})

test('local cuts stay joined around every task and fork',()=>{
  for(const state of [blank(),solved])for(const phone of [false,true]){
    const m=world(state,phone)
    for(const p of m.tasks){
      const view={x:p.u,y:p.v,w:phone?440:940,h:phone?630:550}
      const {tiles,anchor,center}=neighborhood(m,p,view)
      assert(anchor.w>=view.w*.95&&anchor.h>=view.h*.95)
      assert.equal(anchor.strips.length,1)
      assert.equal(anchor.extent.left,anchor.left)
      assert.equal(anchor.extent.right,anchor.right)
      const connected=new Set([anchor])
      for(const a of connected)for(const b of tiles)if(!connected.has(b)&&touch(a,b))connected.add(b)
      assert.equal(connected.size,tiles.length,p.key)
      for(const c of center.diagram.cards){
        const original=p.diagram.byId.get(c.id)
        assert(Math.abs(c.x)+c.w/2<=anchor.w/2)
        assert(Math.abs(c.y)+c.h/2<=anchor.h/2)
        assert.equal(c.x+center.u,original.dx+p.u)
        assert.equal(c.y+center.v,original.dy+p.v)
      }
    }
  }
})

test('a drag moves the card at full scale while its level entrance stays put',()=>{
  const state=blank()
  complete(state,0)
  for(const phone of [false,true]){
    const m=world(state,phone),first=m.tiles[0].active
    const frame={x:first.u,y:first.v,w:phone?460:1190,h:phone?730:725}
    const s=neighborhood(m,first,frame)
    for(const key of ['w','h'])assert(Math.abs(s.anchor[key]-frame[key]*.95)<2)
    const [edge]=s.links
    const old=[...edge.knot],card=s.center.diagram.byId.get('t2')
    const original=[card.x,card.y]
    const change=new Map([[card.id,{x:card.dx+s.center.u+23,y:card.dy+s.center.v+17}]])
    assert(followCards(s,change))
    assert.deepEqual([card.x,card.y],[original[0]+23,original[1]+17])
    assert.deepEqual(edge.knot,old)
    assert(!followCards(s,change))
    assert(followCards(s))
    assert.deepEqual([card.x,card.y],original)
    assert.deepEqual(edge.knot,old)
  }
})
