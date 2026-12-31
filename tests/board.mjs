import {visibleLocals} from '../dist/board/term-index.js'
import {portState,matchingPorts} from '../dist/board/port-state.js'
import {lessons,puzzle,targetCase} from './helpers/course.mjs'
import assert from 'node:assert/strict'
import {flowLayout,openingPortrait,openingHeight,openingWidth,portraitLayout,terminalColumns,phoneMinZoom,phoneEdge,phoneScroll,freePosition,desktopTrayLayout,trayLayout,pushCards,separateCards,resizeAnchors,trayLocation} from '../dist/board/flow.js'
import {socketLabels} from '../dist/board/port-display.js'
import {parts} from '../dist/core/components.js'
import {assess} from '../dist/core/proof.js'

// Both auto-placement and dragging must leave the toolbar and run button reachable.
for(const [w,h,runLeft,runTop] of [[789,528,625,456],[980,720,822,650],[1350,920,1180,844]]){
  const area={w,h,runLeft,runTop,top:72}
  for(const width of [96,260,runLeft-28])for(const height of [78,115]){
    const start=trayLocation(area,width,height)
    assert.equal(start.y,h-height-16)
    assert.equal(start.x,Math.min((w-width)/2,runLeft-width-12))
    assert.deepEqual(trayLocation(area,width,height,{x:32,y:150}),{x:32,y:150})
    for(const x of [-80,20,w/2,w,w+120])for(const y of [-45,90,h/2,h-120,h,h+90]){
      const pos=trayLocation(area,width,height,{x,y})
      assert(pos.x>=16&&pos.y>=area.top&&pos.x+width<=w-16&&pos.y+height<=h-16)
      assert(pos.x+width<=runLeft-12||pos.y+height<=runTop-12)
    }
  }
}

// Selection can appear beneath an already parked tray. Slide it left when
// space permits and above the actions when the tray spans the whole row.
{
  const area={w:900,h:600,top:80,runLeft:750,runTop:530,actions:{left:540,top:465}}
  const parked=trayLocation({...area,actions:null},320,100,{x:265,y:484})
  assert.deepEqual(trayLocation(area,320,100,parked),{x:208,y:484})
  assert.deepEqual(trayLocation(area,320,100,{x:500,y:370}),{x:500,y:353})
  assert.deepEqual(trayLocation(area,700,100),{x:100,y:353})
  assert.deepEqual(trayLocation(area,320,100,{x:250,y:90}),{x:250,y:90})
}

for(const width of [390,430,768,1280]){
  const phone=width<1133
  const cards=Array.from({length:48},(_,i)=>{
    const w=140+i%4*12,h=80+i%3*12
    const side=phone?(width-w)/2-8:4800
    return {id:'p'+i,x:0,y:-362,w,h,left:-side,right:side,top:phone?-454+h/2:-4800,bottom:4800,
      gapX:phone?8:28,gapY:phone?28:18}
  })
  for(const [x,y] of [[0,-362],[0,0],[4800,4800],[-4800,-4800]]){
    for(const c of cards)Object.assign(c,{x,y})
    const pos=separateCards(cards,'p47')
    assert(pos)
    const last=cards.at(-1)
    assert.deepEqual(pos.get('p47'),[Math.max(last.left,Math.min(last.right,x)),Math.max(last.top,y)])
    for(const [i,c] of cards.entries()){
      const [u,v]=pos.get(c.id)
      assert(c.left<=u&&u<=c.right&&c.top<=v&&v<=c.bottom)
      for(const other of cards.slice(0,i)){
        const [a,b]=pos.get(other.id)
        assert(Math.abs(u-a)>=(c.w+other.w)/2+c.gapX||Math.abs(v-b)>=(c.h+other.h)/2+c.gapY)
      }
    }
  }
}
// Dragging propagates across physical contacts, independent of DOM and wire order.
for(const vertical of [false,true]){
  const point=(along,across=0)=>vertical?[across,along]:[along,across]
  const card=(id,along,across)=>{
    const [x,y]=point(along,across)
    return {id,x,y,w:80,h:80,left:-500,right:500,top:-500,bottom:500,gapX:10,gapY:10}
  }
  const row=[card('end',220),card('next',110),card('first',0),card('aside',0,110)]
  const before=structuredClone(row)
  for(const distance of [10,20,21,40,41,52,0]){
    const cards=[...row,card('moving',distance-90)]
    const layout=pushCards(cards,'moving')
    assert.deepEqual(layout,pushCards(cards.reverse(),'moving'))
    assert.deepEqual(layout.get('moving'),point(distance-90))
    assert.deepEqual(layout.get('first'),point(distance))
    assert.deepEqual(layout.get('next'),point(Math.max(110,90+distance)))
    assert.deepEqual(layout.get('end'),point(Math.max(220,180+distance)))
    assert.deepEqual(layout.get('aside'),point(0,110))
    assert.deepEqual(row,before)
  }
}
// Resize pressure follows contacts. An explicit group placement can still move a branch.
{
  const card=(id,x,y)=>({id,x,y,w:80,h:60,left:-500,right:500,top:-500,bottom:500,gapX:10,gapY:10})
  const neighbours=[card('p0',90,0),card('s0',90,-100),card('p1',210,-100),card('t0',90,100)]
  const links={'p0.0':'s0','p1.0':'s0','t0.0':'p0','p2.0':'p0'}
  const gate=card('p2',0,0),other=card('p3',-180,0)
  const previous=new Map([[gate.id,gate]])
  const cards=[...neighbours,other,{...gate,w:120}]
  const resized=separateCards(cards,resizeAnchors(cards,previous),links)
  assert.deepEqual(resized.get('p0'),[110,0])
  assert.deepEqual(resized.get('p2'),[0,0])
  for(const c of neighbours.slice(1))assert.deepEqual(resized.get(c.id),[c.x,c.y])
  const smaller=cards.map(c=>({...c,x:resized.get(c.id)[0],w:c.id==='p2'?80:c.w}))
  const shrinking=resizeAnchors(smaller,new Map(cards.map(c=>[c.id,c])))
  assert.deepEqual(shrinking,new Set())
  assert.deepEqual(separateCards(smaller,shrinking,links),resized)
  const layout=separateCards(cards,'p2',links)
  assert.deepEqual(layout.get('p2'),[0,0])
  for(const c of neighbours)assert.deepEqual(layout.get(c.id),[c.x+20,c.y])
  assert.deepEqual(layout.get('p3'),[-180,0])
  assert.deepEqual(pushCards(cards,'p2'),resized)
  const drag=pushCards(cards,'p2')
  assert.deepEqual(drag.get('p0'),[110,0])
  assert.deepEqual(drag.get('s0'),[90,-100])
  const blocked=cards.map(c=>c.id==='p1'?{...c,right:210}:c)
  const shifted=separateCards(blocked,'p2',links)
  assert.equal(shifted.get('p1')[0],210)
  assert.equal(Math.abs(shifted.get('p1')[1]+100),170)
  assert.equal(shifted.get('p0')[1]-shifted.get('p1')[1],100)
  const away=separateCards([...neighbours,{...gate,w:120,y:300}],'p2',links)
  for(const c of neighbours)assert.deepEqual(away.get(c.id),[c.x,c.y])
  const below=card('p0',0,70),edge={...card('s0',100,70),right:100}
  const vertical=[below,edge,{...gate,h:110}]
  const taller=separateCards(vertical,resizeAnchors(vertical,previous),links)
  assert.deepEqual(taller.get('p2'),[0,0])
  assert.deepEqual(taller.get('p0'),[0,95])
  assert.deepEqual(taller.get('s0'),[100,70])
  // A gap between linked cards is still usable, even on a narrow canvas.
  const gap=separateCards([card('s0',0,-100),card('p0',0,100),gate],'p2',links)
  assert.deepEqual(gap.get('s0'),[0,-100])
  assert.deepEqual(gap.get('p0'),[0,100])
}
// In 10-15, wiring reflexivity opens three long substitution alternatives.
// The source above reflexivity must not be sent below the enlarged card.
{
  function card(id,x,y,w,h){
    const side=phoneEdge(390,w,phoneMinZoom)
    return {id,x,y,w,h,flowAxis:'y',left:-side,right:side,top:-292+Math.ceil(h/2),
      bottom:4800,gapX:8,gapY:28}
  }
  const upstream=[card('s0',-152,-255,82,62),card('s1',-21,-256,82,62),
    card('s2',132,-255,111,70),card('s3',-78,-165,82,62),card('s4',39,-161,82,62),
    card('p0',121,-53,198,98)]
  const gate=card('p1',-112,40,359,161),goal=card('t0',0,174,218,62)
  const cards=[goal,gate,...upstream],previous=new Map([['p1',{w:140,h:98}]])
  const enlarged=resizeAnchors(cards,previous)
  const result=separateCards(cards,enlarged)
  assert.deepEqual(separateCards([...cards].reverse(),enlarged),result)
  for(const c of upstream)assert.deepEqual(result.get(c.id),[c.x,c.y])
  const [x,y]=result.get('p1')
  assert(x>=gate.left&&x<=gate.right)
  assert(y>=upstream.at(-1).y+Math.ceil((gate.h+98)/2)+gate.gapY)
  assert(result.get('t0')[1]>=y+Math.ceil((gate.h+goal.h)/2)+goal.gapY)
  const limited=separateCards(cards.map(c=>({...c,y:c.y+4560})),enlarged)
  assert(limited.get('s2')[1]<limited.get('p0')[1])
  assert(limited.get('p1')[1]<limited.get('t0')[1]&&limited.get('t0')[1]===goal.y+4560)
}
// A tray tap fills the first available row without moving the downstream proof.
{
  const part={id:'p1',w:120,h:90,top:-450,bottom:4800,left:-132,right:132,gapX:8,gapY:28}
  const input={...part,id:'s0',x:0,y:-210,w:80,h:60}
  const goal={...input,id:'t0',y:160}
  const later={...part,id:'p0',x:0,y:30}
  const place=(...others)=>trayLayout([...others,part],part.id,-292)
  const layout=place(input,later,goal)
  assert.deepEqual(layout.get('p1'),[0,-107])
  for(const c of [input,later,goal])assert.deepEqual(layout.get(c.id),[c.x,c.y])
  assert.deepEqual(place(input,{...later,x:-16,y:-107},goal).get('p1'),[112,-107])
  const full=place(input,{...goal,y:-70})
  assert.deepEqual(full.get('p1'),[0,-107])
  assert.deepEqual(full.get('t0'),[0,-4])
  assert.deepEqual(place(goal).get('p1'),[0,-247])
  assert.deepEqual(place({...input,x:-125,y:-50},{...input,id:'l0'},goal).get('p1'),[0,-107])
}

// Desktop insertion fills the left gap and wraps to the right at the vertical limit.
{
  const part={id:'p2',x:185,y:0,w:172,h:92,left:-4800,right:4800,top:-4800,bottom:4800,gapX:28,gapY:18}
  const input={...part,id:'s0',x:-418,y:-80,w:138,h:78}
  const local={...input,id:'l1',y:80}
  const goal={...input,id:'t0',x:418,y:0}
  const fixed=[input,local,goal,{...part,id:'p0',x:135,y:-80,h:130},{...part,id:'p1',x:0,y:84}]
  const layout=desktopTrayLayout([...fixed,part],part.id,400)
  assert.deepEqual(layout.get(part.id),[-235,0])
  for(const c of fixed)assert.deepEqual(layout.get(c.id),[c.x,c.y])
  const occupied={...part,id:'p3',x:-235}
  assert.deepEqual(desktopTrayLayout([input,occupied,goal,part],part.id,400).get(part.id),[-235,110])
  assert.deepEqual(desktopTrayLayout([input,occupied,goal,part],part.id,180).get(part.id),[-35,0])
  assert.deepEqual(desktopTrayLayout([goal,part],part.id,400).get(part.id),[0,0])
}

// New local cards stay inside the visible bounds without moving other cards.
{
  const local={id:'l1',x:-480,y:0,w:80,h:60,left:-100,right:100,top:-70,bottom:70,gapX:10,gapY:20}
  const fixed=[{x:-100,y:0,w:80,h:60}]
  assert.deepEqual(freePosition(local,[]),[-100,0])
  assert.deepEqual(freePosition(local,fixed),[-10,0])
  assert.equal(fixed.length,1)
  assert.equal(freePosition({...local,right:-20},fixed),undefined)
}

function check(board,task){
  return [...portState(board,task).invalid]
}
const task={given:['Nat → Nat','Bool','Nat'].map((type,i)=>({type,term:'x'+i})),goals:['Nat']}
const app=links=>check({nodes:[{id:'p0',kind:'app'}],links},task)
assert.deepEqual(app({'p0.0':'s0'}),[])
assert.deepEqual(app({'p0.0':'s0','p0.1':'s1'}),['p0.1'])
assert.deepEqual(app({'p0.0':'s1','p0.1':'s2'}),['p0.0'])
assert.deepEqual(app({'p0.0':'s0','p0.1':'s2'}),[])
assert.deepEqual(app({'t0.0':'s1'}),['t0.0'])
// In Lean a function into a proposition is itself a proof, even with a data parameter.
{
  const board={nodes:[{id:'p0',kind:'pair'}],links:{'p0.0':'s0'}}
  const item=type=>({given:[{term:'f',type}],goals:['P']})
  for(const t of ['Nat → P','∀ n : Nat, P n'])assert.deepEqual(check(board,item(t)),[])
  for(const t of ['Nat → Bool','∀ n : Nat, Fin n'])assert.deepEqual(check(board,item(t)),['p0.0'])
}
assert.deepEqual(check({nodes:[{id:'p0',kind:'succ'},{id:'p1',kind:'succ'}],
  links:{'p0.0':'s1','p1.0':'p0','t0.0':'p1'}},task),['p0.0'])
// Inferring an unconnected subproof must preserve the dependent outer binder.
{
  const c={given:[{term:'a',type:'A'},{term:'f',type:'∀ n : Nat, P n → Q n'}],
    goals:['A ∧ (∀ k : Nat, P k → Q k)']}
  const nodes=['pair','bind','bind','app','app'].map((kind,i)=>({kind,id:'p'+i}))
  const links={'p0.0':'s0','p0.1':'p1','p1.0':'p2','p2.0':'p3',
    'p3.0':'p4','p3.1':'l2','p4.0':'s1','p4.1':'l1'}
  for(const order of [nodes,[...nodes].reverse()]){
    const board={nodes:order,links}
    assert.deepEqual(check(board,c),[])
    assert.match(assess(board,c).values.p1.type,/^∀ (\S+) : Nat, P \1 → Q \1$/u)
    assert.deepEqual(matchingPorts(board,c,'p0',['t0.0']),['t0.0'])
    assert(assess({...board,links:{...links,'t0.0':'p0'}},c).pass)
  }
}
// A missing equality cannot turn a simultaneous swap into one rewrite.
{
  const c=lessons.find(l=>l.number==='5-3').cases[0]
  const nodes=[{id:'p0',kind:'subst'}]
  const links={'t0.0':'p0','p0.1':'s2'}
  assert.deepEqual(check({nodes,links},c),['p0.1'])
  assert.deepEqual(matchingPorts({nodes,links:{'t0.0':'p0'}},c,'s2',['p0.1']),[])
  assert.deepEqual(matchingPorts({nodes,links:{'p0.1':'s2'}},c,'p0',['t0.0']),[])
  for(const goal of ['x = x','y = y','x = y'])
    assert.deepEqual(check({nodes,links},{...c,goals:[goal]}),[])
  const repeated={...c,given:[...c.given,{term:'r',type:'f x = g x'}],goals:['f y = g y']}
  assert.deepEqual(check({nodes,links:{...links,'p0.1':'s3'}},repeated),[])
}
// Reflexive transport is valid independently of the requested goal.
{
  const c=lessons.find(l=>l.number==='5-3').cases[0]
  const nodes=[{id:'p0',kind:'refl'},{id:'p1',kind:'subst'}]
  const links={'p0.0':'s1','p1.0':'p0','p1.1':'s2'}
  const board={nodes,links}
  assert.deepEqual(check(board,c),[])
  assert.equal(assess(board,c).values.p1.type,'x = y')
  assert.deepEqual(matchingPorts({...board,links:{'p0.0':'s1','p1.0':'p0'}},c,'s2',['p1.1']),['p1.1'])
  links['t0.0']='p1'
  assert.deepEqual(check(board,c),['t0.0'])
  assert.equal(assess(board,c).values.p1.type,'x = y')
  const same={...c,goals:['x = y']}
  assert.deepEqual(check(board,same),[])
  assert(assess(board,same).pass)
}
// A lambda used as an ordinary object must keep its own output type.
{
  const level=lessons.find(l=>l.id==='04-03').tasks[1]
  const nodes=['bind','bind','app'].map((kind,i)=>({kind,id:'p'+i}))
  const links={'t0.0':'p0','p0.0':'p2','p2.0':'s0','p2.1':'p1','p1.0':'l0'}
  for(const c of level.cases){
    const domain=c.given[0].type.match(/: (\w+),/)[1]
    for(const order of [nodes,[...nodes].reverse()]){
      const board={nodes:order,links},report=assess(board,c)
      assert(!report.pass)
      assert.equal(socketLabels(report).p1,'□1 → '+domain)
      assert.equal(report.ports['p2.1'].type,domain)
      assert(report.first.msg.includes('需要 '+domain+'，收到 '))
      assert.deepEqual(check(board,c),['p2.1'])
    }
    const shared={nodes:[...nodes,{id:'p3',kind:'app'}],links:{...links,'p3.0':'p1'}}
    assert.deepEqual(check(shared,c),['p2.1'])
    delete shared.links['p2.1']
    assert.deepEqual(check(shared,c),['p0.0'])
    const correct=level.config.referenceAnswer
    assert.deepEqual(check(correct,c),[])
    assert(assess(correct,c).pass)
  }
}
// A mismatch propagated through a lambda belongs only to the function input.
const composition=lessons.find(l=>l.id==='02-03').tasks[0].cases[1]
const chain={nodes:[{id:'p0',kind:'app'},{id:'p1',kind:'bind'}],
  links:{'t0.0':'p1','p1.0':'p0','p0.0':'s0'}}
assert.deepEqual(check(chain,composition),['p0.0'])
assert.deepEqual(check({...chain,links:{...chain.links,'p0.0':'s1'}},composition),[])
const pair={nodes:[{id:'p0',kind:'pair'}],links:{'t0.0':'p0','p0.0':'s0'}}
assert.deepEqual(check(pair,{given:[{type:'Q',term:'h'}],goals:['P ∧ Q']}),['p0.0'])
const partial={nodes:[{id:'p0',kind:'app'}],links:{'p0.0':'s0'}}
const sources=['s0','s1','s2','p0']
assert.deepEqual(matchingPorts(partial,task,'p0.1',sources),['s2'])
assert.deepEqual(matchingPorts(partial,task,'s1',['p0.0','p0.1','t0.0']),[])
assert.deepEqual(matchingPorts(partial,task,'t0.0',sources),['s2','p0'])
assert.deepEqual(matchingPorts(partial,task,'s2',['p0.0','p0.1','t0.0']),['p0.1','t0.0'])
assert.deepEqual(partial.links,{'p0.0':'s0'})
assert.deepEqual(matchingPorts(chain,composition,'s1',['p0.0','p1.0']),['p0.0'])
assert.deepEqual(matchingPorts(chain,composition,'p1',['p0.1']),[])
assert.deepEqual(matchingPorts(chain,composition,'l1',['t0.0']),[])
const incomplete={nodes:[{id:'p0',kind:'pair'}],links:{}}
assert.deepEqual(matchingPorts(incomplete,task,'p0',['t0.0']),[])
// A local assumption is fixed by the goal even if the wrong branch consumes it.
const morgan=lessons.find(l=>l.id==='03-morgan').tasks[0]
const wrongBranch=structuredClone(morgan.config.referenceAnswer)
wrongBranch.nodes.find(n=>n.id==='p6').kind='inl'
for(const nodes of [wrongBranch.nodes,wrongBranch.nodes.toReversed()]){
  const board={...wrongBranch,nodes},task=morgan.cases[0]
  const proof=assess(board,task)
  assert.equal(proof.locals.l4.type,'Q')
  assert.equal(proof.ports['p6.0'].type,'P')
  assert.equal(proof.first.msg,'类型不匹配，需要 P，收到 Q。')
  assert.deepEqual(check(board,task),['p6.0'])
  const open=structuredClone(board)
  delete open.links['p6.0']
  assert.deepEqual(matchingPorts(open,task,'l4',['p6.0']),[])
}
// Renaming a bound variable must preserve free variables and nesting.
{
  const board={nodes:[],links:{'t0.0':'s0'}}
  const goal='∀ x : Nat, ∃ y : Nat, x = y'
  const proof=type=>assess(board,{given:[{term:'h',type}],goals:[goal]})
  assert(proof('∀ a : Nat, ∃ b : Nat, a = b').pass)
  assert(!proof('∀ a : Nat, ∃ b : Nat, b = a').pass)
  assert(!proof('∀ a : Nat, ∃ a : Nat, a = a').pass)
}
// Every socket uses the same decision for live hints and actual wiring.
for(const [kind,part] of Object.entries(parts)){
  const board={nodes:[{id:'p0',kind}],links:{}}
  const inputs=part[3].map((_,i)=>'p0.'+i)
  for(const input of [...inputs,'t0.0']){
    for(const src of input==='t0.0'?['p0']:['s0','s1','s2']){
      const wired={...board,links:{[input]:src}}
      const {invalid}=portState(wired,task)
      const compatible=!invalid.has(input)
      assert.equal(matchingPorts(board,task,input,[src]).length>0,compatible,kind+' '+input)
      assert.equal(matchingPorts(board,task,src,[input]).length>0,compatible,kind+' '+src)
    }
  }
}
{
  const c={given:[{term:'h',type:'Q'},{term:'g',type:'P'}],goals:['P ∧ Q']}
  const board={...pair,links:{...pair.links,'p0.1':'s1'}}
  const wrong=portState(board,c)
  assert.deepEqual([...wrong.invalid],['p0.0','p0.1'])
  assert.equal(wrong.states['p0.0'],'invalid')
  assert.equal(socketLabels(wrong.expected).p0,'P ∧ Q')
  assert.deepEqual(matchingPorts(board,c,'p0.0',['s1']),['s1'])
  const open=portState({...board,links:{'t0.0':'p0'}},c)
  assert.equal(open.states['p0.0'],'awaiting')
  const partial=portState({...board,links:{'p0.0':'s1'}},c)
  assert.deepEqual(partial.states,{'p0.0':'filled','p0.1':'open'})
  const pending=portState({nodes:[...board.nodes,{id:'p1',kind:'left'}],links:{'p0.0':'p1'}},c)
  assert.equal(pending.states['p0.0'],'pending')
}
let cases=0
for(const level of lessons){
  for(const lesson of level.tasks)for(const example of lesson.cases){
    const ref=lesson.config.referenceAnswer
    assert.deepEqual(check(ref,example),[],lesson.id)
    assert.deepEqual(check(lesson.start,example),[],lesson.id+' initial ports')
    assert(!assess(lesson.start,example).pass,lesson.id+' starts solved')
    for(const [input,src] of Object.entries(ref.links)){
      const links={...ref.links}
      delete links[input]
      assert.deepEqual(check({...ref,links},example),[],lesson.id+' disconnected '+input)
      assert.deepEqual(matchingPorts({...ref,links},example,input,[src]),[src],lesson.id+' '+input)
    }
    cases++
  }
}
console.log('Floating tray, 48-card placement, mobile bounds, port mismatches and '+cases+' reference cases passed.')

// Either branch of excluded middle can determine the pending proposition.
{
  const lesson=lessons.find(l=>l.id==='08-dne').tasks[0]
  const {nodes,links}=lesson.config.referenceAnswer
  const task=lesson.cases[0]
  for(const order of [['p2.0','p5.1'],['p5.1','p2.0']]){
    const board={nodes,links:{...links}}
    for(const key of order)delete board.links[key]
    const {expected}=portState(board,task)
    const faces=socketLabels(expected)
    assert.deepEqual(Object.values(expected.locals).map(l=>l.role),['assumption','assumption'])
    assert.deepEqual([faces.l2,faces.l3],['◇1','¬◇1'])
    for(const key of order){
      assert.deepEqual(matchingPorts(board,task,links[key],[key]),[key])
      board.links[key]=links[key]
      const labels=socketLabels(portState(board,task).expected)
      assert.deepEqual([labels.l2,labels.l3],['P','¬P'])
    }
    assert(assess(board,task).pass)
  }
}

// All built-in boards use the same measured flow layout as the arrange action.
for(const level of lessons)for(const task of level.tasks){
  assert.deepEqual(task.start.pos,{},level.id)
  assert.deepEqual(task.config.referenceAnswer.pos,{},level.id)
}

// 13-2: revealing the nonzero assumption used to change a two-column width
// to three columns, wrapping the unchanged right-inverse law on phones.
{
  const task=targetCase('13-2')
  for(const connected of [false,true,false]){
    const board=puzzle(['bind'],connected?{'t0.0':'p0'}:{})
    const {expected}=portState(board,task)
    assert.equal(visibleLocals(expected,board.links).length,Number(connected))
    assert.deepEqual(terminalColumns(expected.ir),{inputs:2,outputs:1})
  }
}

// An unfinished abstraction needs space between its assumption and its body.
{
  const box={x:0,y:0,w:140,h:98,left:-117,right:117,top:-450,bottom:4800,gapX:8,gapY:28}
  const cards=[{...box,id:'l0',y:-242,h:60},{...box,id:'p0',y:-128},{...box,id:'t0',y:-14,h:60},{...box,id:'p1'}]
  const anchor={id:'p0',before:true,cross:0}
  const placed=trayLayout(cards,'p1',-292,anchor)
  const ys=['l0','p1','p0','t0'].map(k=>placed.get(k)[1])
  assert(ys[1]-ys[0]>=107&&ys[2]-ys[1]>=126&&ys[3]-ys[2]>=107)
  const desk=desktopTrayLayout(cards.map(c=>({...c,x:c.y,y:0,left:-4800,right:4800})), 'p1',500,anchor)
  assert(desk.get('l0')[0]<desk.get('p1')[0]&&desk.get('p1')[0]<desk.get('p0')[0])
  const {nodes,links}=lessons.find(l=>l.id==='08-dne').start
  const arranged=flowLayout(nodes.map(n=>({...box,id:n.id})),links,true,390,-292,440)
  assert(arranged.p1[1]<arranged.p0[1])
  const pair=trayLayout([{...box,id:'p0',y:16},{...box,id:'p1',x:-28,y:-128},{...box,id:'p2'}],
    'p2',-292,{...anchor,cross:42,peer:'p1',side:1})
  assert.equal(pair.get('p1')[1],pair.get('p2')[1])
  assert(pair.get('p2')[0]-pair.get('p1')[0]>=148)
}

// Even sources feeding different stages share the outer input layer.
{
  const boxes=['s0','l0','p0','p1','t0','t1'].map(id=>({id,w:96,h:60}))
  const links={'p0.0':'s0','p1.0':'p0','p1.1':'l0','t0.0':'p1','t1.0':'s0'}
  const desk=flowLayout(boxes,links,false,1084,0,1000)
  assert.equal(desk.s0[0],-452)
  assert.equal(desk.l0[0],desk.s0[0])
  assert.equal(desk.t0[0],452)
  assert.equal(desk.t1[0],desk.t0[0])
  const phone=flowLayout(boxes,links,true,390,-292,520)
  assert.equal(phone.s0[1],-254)
  assert.equal(phone.l0[1],phone.s0[1])
  assert.equal(phone.t0[1],206)
  assert.equal(phone.t1[1],phone.t0[1])
  const goals=flowLayout([{id:'t0',w:90,h:60}],{},true,390,-292,520)
  assert.equal(goals.t0[1],206)
}

// Only a changed abstraction signature reveals a new local.
{
  const visible=(level,kinds,links)=>{
    const {expected}=portState(puzzle(kinds,links),targetCase(level))
    return visibleLocals(expected,links).map(([id])=>id)
  }
  assert.deepEqual(visible('6-7',['bind','bind'],{'t0.0':'p0','p0.0':'p1'}),['l0'])
  assert.deepEqual(visible('6-4',['bind'],{}),[])
  assert.deepEqual(visible('6-4',['app','bind'],{'p0.1':'p1'}),[])
  assert.deepEqual(visible('6-4',['bind'],{'p0.0':'s0'}),['l0'])
  assert.deepEqual(visible('6-4',['bind','bind'],{'p0.0':'p1'}),['l0'])
  assert.deepEqual(visible('6-4',['app','bind'],{'p0.1':'l1'}),['l1'])
  const task=targetCase('6-4')
  const board=puzzle(['app','either','bind','bind'],{'t0.0':'p0','p0.0':'p1','p1.0':'p2','p1.1':'p3'})
  assert.deepEqual(visibleLocals(portState(board,task).expected,board.links).map(([id])=>id),['l2','l3'])
}

// Tray drops and widening formulas respect terminal columns.
for(const [id,sign] of [['s0',-1],['l0',-1],['t0',1]]){
  const card={w:80,h:60,top:-300,bottom:300,left:-300,right:300,gapX:10,gapY:10,y:0}
  const terminal={...card,id,x:80},gate={...card,id:'p0',x:0}
  for(const anchor of ['p0',new Set(['p0'])]){
    assert.deepEqual(pushCards([gate,terminal],anchor).get(id),[80,70*sign])
    const edge={...terminal,[sign<0?'top':'bottom']:0}
    assert.deepEqual(pushCards([gate,edge],anchor).get(id),[80,-70*sign])
  }
}

// Unequal formulas still share the same port line. Sparse banks spread
// across the available space, and wrapping keeps the last row usable.
{
  const inputs=Array.from({length:4},(_,i)=>({id:'s'+i,w:90+i,h:60+8*i}))
  const goals=inputs.slice(0,2).map(c=>({...c,id:'t'+c.id[1]}))
  const cards=[...inputs,...goals]
  const pos=flowLayout(cards,{},true,390,0,480)
  assert.equal(pos.s0[1]+30,pos.s1[1]+34)
  assert.equal(pos.s2[1]+38,pos.s3[1]+42)
  assert(pos.s2[1]>pos.s1[1])
  assert.equal(pos.t0[1]-30,pos.t1[1]-34)
  assert(pos.t1[0]-pos.t0[0]>150)
  const desk=flowLayout(cards,{},false,1200,0,900,540)
  assert.equal(desk.s0[0]+45,desk.s2[0]+46)
  assert(desk.t1[1]-desk.t0[1]>150)
  const dense=portraitLayout(cards,{},390,0,190)
  assert.equal(dense.s0[1]+30,dense.s2[1]+38)
  assert(dense.t0[1]<pos.t0[1])
}

// Short phone pages stay put. Long pages stop at the final card, even
// when the opening rows wrap again at higher magnification.
{
  const cards=Array.from({length:12},(_,i)=>({id:'s'+i,w:120,h:70}))
  const start=portraitLayout(cards,{},390,0,310)
  assert.equal(start.s0[1],start.s2[1])
  assert(start.s3[1]>start.s2[1])
  assert.deepEqual(portraitLayout(cards,{},390,0,310,phoneMinZoom),start)
  for(const z of [phoneMinZoom,1,1.4,1.8]){
    const pos=portraitLayout(cards,{},390,0,310,z)
    for(const [x] of Object.values(pos)){
      assert(Math.abs(x)<=phoneEdge(390,120,z))
      assert((phoneEdge(390,120,z)+60)*z<=195-8)
    }
    if(z===1.8)assert(pos.s1[1]>pos.s0[1])
    const height=pos.s11[1]+35
    assert.equal(phoneScroll(1000,20,310,height,z),20)
    assert.equal(phoneScroll(-10000,20,310,height,z),20-(height*z-310))
    assert.equal(phoneScroll(-1000,20,310,100,z),20)
  }
}

// Opening or closing a floating panel can put the current view outside the
// new limits. The first drag must only move by the requested distance.
{
  const pan=(start,dy)=>phoneScroll(start+dy,20,310,510,1,start)
  assert.equal(pan(95,0),95)
  assert.equal(pan(95,-1),94)
  assert.equal(pan(95,10),95)
  assert.equal(pan(-240,0),-240)
  assert.equal(pan(-240,1),-239)
  assert.equal(pan(-240,-10),-240)
  assert.equal(pan(95,-600),-180)
  assert.equal(pan(-240,600),20)
}

// Opening inputs keep their distance from both the toolbar and the goals.
{
  const cards=['s0','t0'].map(id=>({id,w:82,h:62}))
  const limit=openingHeight(68,true)
  assert.equal(limit,256)
  const layout=(w,h)=>openingPortrait(cards,{},w,0,h,phoneMinZoom,limit)
  const start=layout(390,limit)
  assert.deepEqual(start,portraitLayout(cards,{},390,0,limit))
  for(const [w,h] of [[390,448],[430,531],[768,631]]){
    const pos=layout(w,h)
    assert.deepEqual(pos,start)
  }
  const local=[{...cards[0],id:'l0'},cards[1]]
  assert.equal(openingPortrait(local,{},390,0,448,phoneMinZoom,limit).l0[1],start.s0[1])
  const single=height=>openingPortrait([cards[1]],{},390,0,height,phoneMinZoom,limit)
  assert(single(448).t0[1]>single(limit).t0[1])
  const long=Array.from({length:16},(_,i)=>({id:'s'+i,w:140,h:70}))
  assert.deepEqual(openingPortrait(long,{},390,0,448,phoneMinZoom,limit),
    portraitLayout(long,{},390,0,448))
  const desk=w=>flowLayout(cards.map(c=>({...c,w:138})),{},false,w,0,w-84,540,openingWidth)
  assert.equal(openingWidth,749)
  assert.equal(desk(833).t0[0]-desk(833).s0[0],611)
  for(const w of [1094,2192])assert.deepEqual(desk(w),desk(833))
}

// The fare exercise should leave space for two parts without forcing
// players to drag a wire across the full width of an ultrawide display.
{
  const cards=['s0','s1','t0'].map(id=>({id,w:138,h:76}))
  const layout=width=>flowLayout(cards,{},false,width,0,width-84,540)
  const wide=layout(1600)
  assert.deepEqual(layout(3440),wide)
  assert.equal(wide.s0[0],-wide.t0[0])
  const gap=wide.t0[0]-wide.s0[0]-138
  assert(gap>=2*180+3*28&&gap<=560)
  assert(layout(780).t0[0]<wide.t0[0])
  const goal=flowLayout([cards[2]],{},false,3440,0,3356,540)
  assert.equal(goal.t0[0],wide.t0[0])
}
