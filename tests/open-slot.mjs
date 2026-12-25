import assert from 'node:assert/strict'
import {openSlot,phonePair,phoneRow,phoneSlot} from '../dist/board/open-slot.js'

const part={w:100,h:60,gapX:10,gapY:10,left:-4800,right:4800,top:-4800,bottom:4800}
for(const z of [.6,1,1.5]){
  const view={z,left:100,right:600,top:-300,bottom:100}
  assert.deepEqual(openSlot(part,[],view,[]),[350,-100])
  const wire=Array.from({length:101},(_,i)=>({x:350,y:i*4-300}))
  const [x,y]=openSlot(part,[],view,wire,[350,-100])
  assert(Math.abs(x-350)>part.w/2)
  assert(y>=-270&&y<=70)
  const occupied=[{x:220,y:-100,w:200,h:400}]
  const [right]=openSlot(part,occupied,view,wire)
  assert(right>=380&&right<=550)
  assert.equal(openSlot(part,[{x:350,y:-100,w:500,h:400}],view,[]),null)
  const gap=[{x:200,y:-100,w:156,h:400},{x:510,y:-100,w:224,h:400}]
  assert.equal(openSlot(part,gap,view,[])[0],338)
}

const phone={z:1,left:-179,right:179,top:0,bottom:480}
const small={...part,id:'p9',w:140,gapX:8}
const wide={...small,w:210,h:80}
const gates=[]
for(let i=0;i<4;i++){
  const pair=phonePair(small,gates,phone,[],{})
  assert.equal(!!pair,i%2===1)
  assert(!pair?.move)
  const [x,y]=pair?.slot??phoneRow(small,gates,phone,[])
  assert(x>=-109&&x<=109)
  if(i%2){
    assert.equal(y,gates[i-1].y)
    assert(x-gates[i-1].x>=148)
  }else if(i)assert(Math.abs(y-gates[0].y)>=70)
  gates.push({...small,id:'p'+i,x,y})
}

// A wider second card may need every pixel of the row.
const first=gates[0]
const mixed=phonePair(wide,[first],phone,[],{})
assert.equal(mixed.move.x,-109)
assert.deepEqual(mixed.slot,[74,first.y])
assert.equal(phonePair(wide,[first],{...phone,right:178},[],{}),null)
assert.equal(phonePair(wide,[first],phone,[],{'t0.0':first.id}),null)
const large={...wide,id:'p1',x:0,y:150}
assert.equal(phonePair(wide,[large],phone,[],{}),null)
assert(Math.abs(phoneRow(wide,[large],phone,[])[1]-large.y)>=90)
const right={...first,x:90}
assert(phonePair(small,[right],phone,[],{}).slot[0]<=-58)
assert.equal(phonePair(small,[right,{...first,id:'t0'}],phone,[],{}),null)

const input={...small,id:'s0',x:0,y:40}
const goal={...small,id:'t0',x:0,y:145}
const place=(others,view=phone)=>phoneSlot(small,others,view,[],[0,110],{},{id:'s0',before:false})
const opened=place([input,goal])
assert.equal(opened.slot[1],110)
assert.equal(opened.layout.get(goal.id)[1],180)
const shifted={...goal,y:180}
const middle={...first,x:opened.slot[0],y:110}

// The source wins even if it takes two contacts to open the requested row.
const second=place([input,shifted,middle])
assert.equal(second.slot[1],110)
assert.deepEqual(second.layout.get(middle.id),[middle.x,180])
assert.deepEqual(second.layout.get(goal.id),[0,250])
const beforeGoal=phoneSlot(small,[input,shifted,middle],phone,[],[0,110],{},{id:'t0',before:true})
assert.equal(beforeGoal.slot[1],170)
assert.equal(beforeGoal.layout.get('t0')[1],240)

// An empty band outside the proof still outranks a half-filled row.
const outside=place([input,shifted,middle,{...input,id:'l0',y:250}],{...phone,bottom:370})
assert(outside.slot[1]>=320)
const full=place([input,shifted,middle],{...phone,bottom:215})
assert.equal(full.slot[1],middle.y)
assert(Math.abs(full.slot[0]-middle.x)>=148)
assert(!full.layout)

// Staggered terminals leave usable space beyond the innermost rows.
const staggered=[input,{...input,id:'s1',y:310},{...goal,y:240},{...goal,id:'t1',y:430}]
const high=phoneSlot(small,staggered,phone,[],[-80,110],{})
assert(high.slot[1]>=110&&high.slot[1]<170)
assert(!high.layout)
const low=phoneSlot(small,[input,{...goal,y:180},{...goal,id:'t1',y:430}],phone,[],[80,345],{})
assert(low.slot[1]>300&&low.slot[1]<=360)
assert(!low.layout)

// A full, short viewport can still fit one row by sharing the slack.
const short={...phone,bottom:200}
const tight=phoneSlot(small,[{...input,y:55},goal],short,[],[0,100],{})
assert(tight.layout)
assert.deepEqual(tight.layout.get('s0'),[0,30])
assert.deepEqual(tight.layout.get('t0'),[0,170])

// A wire between rows should pass through the gap between columns.
const vertical=Array.from({length:121},(_,i)=>({x:0,y:i*4}))
const clear=phoneSlot(small,[input,{...goal,y:300}],phone,vertical,[-45,110],{})
assert(clear.slot[0]<=-70)
const stretched=phoneSlot(small,[input,goal],phone,[{x:0,y:72}],[-45,110],{})
assert(stretched.slot[0]<=-70)

// A wired application sits below two curved leads. Keep its row in place
// when the free column is nearer the open port than a new row at the edge.
for(const side of [-1,1]){
  const card={...small,h:98,gapY:28}
  const source={...card,id:'s1',x:0,y:50,w:82,h:62}
  const app={...card,id:'p6',x:side*90,y:193}
  const bounds={...phone,z:.7,left:-280,right:280,bottom:620}
  const leads=Array.from({length:20},(_,i)=>({x:side*(125-i*3),y:85+3*i}))
  leads.push(...Array.from({length:20},(_,i)=>({x:side*(i*8-100),y:85+3*i})))
  const links={'p6.0':'s0','p6.1':'l3'}
  const near=phoneSlot(card,[source,app],bounds,leads,[0,158],links,{id:'s1',before:false})
  assert.deepEqual(near.slot,[-side*58,app.y])
  assert(!near.move&&!near.layout)
  const blocked=phoneSlot(card,[source,app],bounds,[...leads,{x:-side*58,y:app.y}],
    [0,158],links,{id:'s1',before:false})
  assert(blocked.slot[1]!==app.y||Math.abs(blocked.slot[0]+side*58)>=card.w/2)
}

// 11-1: a known fact on the left leaves a pocket between two wired rows.
// The new gate fits beside the fact even though no full row can be opened.
{
  const gate={...small,w:124,h:86,gapY:28}
  const top={...gate,x:0,y:45,w:400,h:90,id:'p0'}
  const fact={...gate,id:'s4',x:-58,y:169,w:114,h:98}
  const right={...gate,id:'p3',x:60,y:292,w:214}
  const left={...gate,id:'p2',x:-125,y:330,w:140}
  const bottom={...top,y:450,id:'p4'}
  const cards=[top,fact,right,left,bottom]
  const view={...phone,left:-209,right:209,bottom:495}
  const links={'p2.1':'p3','p4.1':'p2'}
  const put=(cards,view)=>phoneSlot(gate,cards,view,[],[0,430],links)
  const result=put(cards,view)
  assert(result.slot&&!result.layout&&!result.move)
  const [x,y]=result.slot
  assert(x>=69&&x<=147&&y>=161&&y<=178)
  assert.equal(put([...cards,{...gate,id:'p5',x,y}],view).slot,null)
}

// 11-2: selecting the other given must not push the two projections down
// when the new gate fits alongside them. Check both sides of the board.
for(const side of [1,-1]){
  const gate={...small,h:98,gapY:28}
  const view={z:.85,left:-240,right:240,top:-292,bottom:257}
  const cards=[
    {...gate,id:'s0',x:-84*side,y:-250,w:93,h:62},
    {...gate,id:'s1',x:162*side,y:-250,w:82,h:62},
    {...gate,id:'p0',x:-170*side,y:-135},
    {...gate,id:'p1',x:-22*side,y:-135},
    {...gate,id:'t0',x:0,y:225,w:82,h:62}
  ]
  const links={'p0.0':'s0','p1.0':'s0'}
  const aim=[162*side,-142]
  const guide={explicit:true,cost:(x,y)=>3*Math.hypot(x-aim[0],y-aim[1])}
  const anchor={id:'s1',before:false}
  const result=phoneSlot(gate,cards,view,[],aim,links,anchor,guide)
  assert(!result.layout&&!result.move)
  assert(result.slot[0]*side>=126&&result.slot[0]*side<=170)
  assert.equal(result.slot[1],-135)

  // On a narrower screen keep the wired row and use the space below it.
  const inset=cards.map(c=>c.id.startsWith('p')?{...c,x:c.x+30*side}:c)
  const narrow=phoneSlot(gate,inset,{...view,left:-210,right:210},[],aim,links,anchor,guide)
  assert(!narrow.layout&&!narrow.move)
  assert(narrow.slot[1]>=-9&&narrow.slot[1]<=117)
}

// 11-4: adding symmetry after wiring cases to application. The output of
// application is near the tray, but a whole row is vacant above cases.
for(const width of [390,440]){
  const half=(width/2-16)/.85
  const view={z:.85,left:-half,right:half,top:-292,bottom:260}
  const gate={...small,id:'p2',h:98,gapY:28}
  const cards=[
    ...[-158,0,158].map((x,i)=>({...gate,id:'s'+i,x,y:-250,w:95,h:62})),
    {...gate,id:'p1',x:-19,y:82,w:155},
    {...gate,id:'p0',x:0,y:218,w:210,h:114},
    {...gate,id:'t0',x:0,y:354,w:82,h:62}
  ]
  const wires=Array.from({length:64},(_,i)=>({x:-i*.9,y:-219+4*i}))
  const links={'p1.0':'s1','p0.0':'p1','t0.0':'p0'}
  for(const explicit of [true,false]){
    const guide={explicit,cost:(x,y)=>Math.hypot(x,y-352)*(explicit?3:1)}
    const result=phoneSlot(gate,cards,view,wires,[0,352],links,{id:'p0',before:false},guide)
    assert(!result.layout&&!result.move)
    const [x,y]=result.slot
    assert(y>=-142&&y<=-44,'use the gap between givens and cases')
    assert(!wires.some(p=>Math.abs(p.x-x)<70&&Math.abs(p.y-y)<49))
  }
}

// A clear position anywhere in the viewport should beat moving a wired
// branch or covering a lead. Vary scale, scroll, card size and the active end.
for(const z of [.85,1,1.4,1.8])for(const top of [-250,170]){
  const half=199/z
  const view={left:-half,right:half,top,bottom:top+550/z,z}
  const gate={...small,w:Math.min(174,Math.floor(half*1.25)),h:86,gapY:28}
  const cards=[
    {...gate,id:'s0',x:0,y:top+32,w:110,h:62},
    {...gate,id:'p0',x:0,y:top+140},
    {...gate,id:'p1',x:0,y:top+390},
    {...gate,id:'t0',x:0,y:top+500,w:90,h:62}
  ]
  const links={'p0.0':'s0','p1.0':'p0','t0.0':'p1'}
  for(const sign of [-1,1]){
    const wires=Array.from({length:60},(_,i)=>({x:sign*(half-15-i%4),y:top+8*i}))
    wires.push(...Array.from({length:15},(_,i)=>({x:-sign*i,y:top+65+i*2})))
    for(const before of [false,true]){
      const aim=[0,top+(before?26:504)]
      const anchor={id:before?'p0':'p1',before}
      const result=phoneSlot(gate,cards,view,wires,aim,links,anchor)
      assert(openSlot(gate,cards,view,wires,aim))
      assert(result.slot&&!result.move&&!result.layout)
      const [x,y]=result.slot
      assert(Math.abs(x)+gate.w/2<=half&&y-gate.h/2>=top&&y+gate.h/2<=view.bottom)
      for(const c of cards)assert(Math.abs(c.x-x)>=(c.w+gate.w)/2+gate.gapX||Math.abs(c.y-y)>=(c.h+gate.h)/2+gate.gapY)
      assert(!wires.some(p=>Math.abs(p.x-x)<gate.w/2&&Math.abs(p.y-y)<gate.h/2))
    }
  }
}
