import assert from 'node:assert/strict'
import test from 'node:test'
import {route} from '../tools/course/route.mjs'
import {course} from '../dist/course/lessons.js'
import {starred} from '../dist/course/advanced.js'
import {canEnter,nextUnfinished,nextTutorial,recordTask,routeProgress,taskKey,taskStatus} from '../dist/course/progress.js'
import {buildLibrary,resumeCourse,submitSolution,withLibrary} from '../dist/course/library.js'
import {assessTask,validate} from '../dist/core/proof.js'

const {lessons,chapters,sources}=course(route())
const index=id=>lessons.findIndex(l=>l.id===id)
const level=id=>lessons[index(id)]
const main=lessons.filter(l=>!l.optional)
const keys=lessons.flatMap(l=>l.tasks.map(t=>taskKey(l,t)))
const blank=()=>({done:[],taskDone:[],taskAt:{},notebook:{},sets:{},grants:[]})
const solution=t=>t.config.referenceAnswer

test('each series spends 30–40% of its tasks introducing new topics',()=>{
  assert.equal(chapters.length,57)
  assert.equal(keys.length,556)
  assert.equal(new Set(keys).size,keys.length)
  assert.equal(new Set(main.map(l=>l.config.tutorial)).size,main.length)
  const ids=new Set(chapters.map(c=>c.series.id))
  assert.equal(ids.size,9)
  for(const id of ids){
    const group=lessons.filter(l=>l.config.series.id===id)
    const teaching=group.filter(l=>!l.optional&&!['apply','finale'].includes(l.config.phase))
    const ratio=teaching.flatMap(l=>l.tasks).length/group.flatMap(l=>l.tasks).length
    assert(ratio>=.3&&ratio<=.4,'series '+id+' '+ratio)
  }
  for(const c of chapters){
    assert(c.count<=10,c.title)
    const group=lessons.slice(c.start,c.start+c.count)
    assert(!group[0].optional,c.title)
    assert.equal(group.some(l=>l.optional),c!==chapters.at(-1),c.title)
    for(const l of group){
      if(!l.optional){
        assert(!starred(l)&&l.ancestors.every(i=>!lessons[i].optional),l.id)
        assert(l.tasks.every(t=>t.config.tutorial===l.config.tutorial),l.id)
      }else{
        assert(l.config.applies?.length,l.id)
        for(const id of l.config.applies){
          assert(l.ancestors.includes(index(id))&&!level(id).optional,l.id+' applies '+id)
        }
        assert(!l.unlock.length&&!l.config.teaches?.length,l.id)
      }
    }
  }
})

test('related lessons stay together when a topic spans chapters or series',()=>{
  for(const ids of [
    ['02-01','02-nested','02-05'],['lab-watch','02-03','lab-callbacks'],
    ['lab-both','03-elim','03-project','03-03','lab-fan','lab-dispatch'],
    ['lab-either','03-04','03-cases','03-mirror','03-morgan'],
    ['lab-iff-directions','lab-bridge','lab-equiv','03-iff'],
    ['05-subst','05-trans','05-symm'],['05-congr','05-chain','lab-retract'],
    ['lab-outside','lab-included','lab-image'],['09-relation','09-quot','09-final'],
    ['07-and','07-or','lab-different','lab-carry'],['07-induct','lab-principle','lab-mutual'],
    ['lab-left-zero','lab-shift','lab-swap','lab-through','lab-nest'],['lab-peel','lab-cancel','lab-suffix','lab-repairs'],
    ['s2-2-mul','s2-2-power','lab-power-tiles'],
    ['lab-unit-sides','lab-left-inverse','lab-undo-pair','lab-unique','lab-identify'],
    ['lab-divide','lab-inside','lab-refine'],['lab-lists','lab-fold','lab-length','lab-total','lab-inventory'],
    ['s2-6-prefix','lab-descent','lab-least'],['lab-digits','lab-overflow','lab-bit-depth'],
    ['lab-square-sign','lab-square-even','lab-split-even','lab-smaller','lab-scale-down','lab-half-root','lab-seed','lab-drop','s2-6-sqrt']
  ])assert.equal(new Set(ids.map(id=>level(id).chapter)).size,1,ids.join(', '))
  assert.equal(level('s2-6-strong').tasks[0].config.introFigure.items[0].description,'强归纳与递降')
  assert.deepEqual(chapters.filter(c=>c.title.startsWith('归纳')).map(c=>[c.series.id,c.title]),
    [[1,'归纳 I'],[1,'归纳 II']])
})

test('both modes can advance along the entire main path without visiting a side',()=>{
  for(const difficulty of ['normal','hard']){
    const state={...blank(),difficulty}
    let current=nextTutorial(state,lessons)
    for(const l of main){
      assert.equal(lessons[current],l)
      for(const t of l.tasks)recordTask(state,l,current,t)
      current=nextTutorial(state,lessons,current)
    }
    assert.equal(current,-1)
    const progress=routeProgress(state,lessons)
    assert.deepEqual(progress,{main:{done:164,total:164},side:{done:0,total:242},stars:{done:0,total:52}})
  }
})

test('each branch is playable with only its ancestors, including actual proofs and player parts',()=>{
  for(const [i,l] of lessons.entries()){
    const state={...blank(),done:[...l.ancestors]}
    assert(canEnter(state,lessons,i),l.id)
    for(const t of l.tasks){
      for(const {kind} of [...solution(t).nodes,...t.start.nodes]){
        const origin=sources.get(kind)
        if(origin&&origin.level!==l.id)assert(l.ancestors.includes(origin.index),l.id+' needs '+kind)
      }
      for(const c of t.cases)for(const g of [...c.given,...Object.values(c.laws||{})]){
        for(const src of g.origins||[])assert(src.index===i||l.ancestors.includes(src.index),l.id)
      }
      assert(validate(t.start,t)&&!assessTask(t.start,t).pass,l.id)
    }
    if(!l.optional)continue
    const next=nextUnfinished(state,lessons,i)
    if(next>=0){
      assert(next!==i&&canEnter(state,lessons,next))
      assert(!lessons[next].ancestors.includes(i))
    }
  }
})

test('the optional directory can still follow every open level in order',()=>{
  const state=blank()
  for(const [i,l] of lessons.entries()){
    assert(canEnter(state,lessons,i),l.id)
    for(const t of l.tasks)recordTask(state,l,i,t)
    assert.equal(nextUnfinished(state,lessons,i),i+1<lessons.length?i+1:-1,l.id)
  }
  assert.equal(nextUnfinished(state,lessons),-1)
})

test('skipping a side bypasses only locked stops and never loops back',()=>{
  const at=index('06-inj')
  const state={...blank(),done:[...lessons[at].ancestors]}
  assert.equal(canEnter(state,lessons,at+1),false)
  assert.equal(canEnter(state,lessons,index('09-relation')),true)
  assert.equal(nextUnfinished(state,lessons,at),index('09-relation'))
  assert.equal(nextUnfinished(blank(),lessons,0),0)
})

test('only adjacent doors open, including after losing an earlier proof',()=>{
  const state=blank()
  const open=()=>lessons.filter((l,i)=>!state.done.includes(i)&&canEnter(state,lessons,i)).map(l=>l.id)
  const pass=id=>{
    assert(canEnter(state,lessons,index(id)))
    for(const t of level(id).tasks)recordTask(state,level(id),index(id),t,solution(t),'Personal')
  }
  assert.deepEqual(open(),['01-01'])
  pass('01-01')
  assert.deepEqual(open(),['01-02'])
  pass('01-02')
  assert.deepEqual(open(),['01-03'])
  pass('01-03')
  assert.deepEqual(open(),['01-letters','01-04'])
  pass('01-04')
  assert.deepEqual(open(),['01-letters','02-01'])
  pass('02-01')
  assert.deepEqual(open(),['01-letters','02-nested','lab-watch'])
  pass('lab-watch')
  resumeCourse(state,lessons)
  assert.deepEqual(open(),['01-letters','02-nested','02-03'])
  delete state.notebook['lab-watch']
  resumeCourse(state,lessons)
  assert.deepEqual(open(),['01-letters','02-nested','lab-watch'])
  assert(state.done.includes(index('02-01')))
})

test('practice branches have at least three levels and no route skips over a parent',()=>{
  const next=new Map(),children=lessons.map(()=>[])
  for(const [i,l] of lessons.entries()){
    assert.equal(l.requires.length,i===0?0:1,l.number)
    assert(l.proofRequires.every(j=>l.ancestors.includes(j)),l.number)
    for(const j of l.proofRequires)
      assert(!l.proofRequires.some(k=>lessons[k].proofAncestors.includes(j)),l.number+' redundant proof '+j)
    assert.equal(l.ancestors.length,l.requires.length?lessons[l.requires[0]].ancestors.length+1:0)
    for(const j of l.requires){
      assert(!l.requires.some(k=>lessons[k].ancestors.includes(j)),l.number+' repeats '+lessons[j].number)
      children[j].push(i)
    }
    if(l.after===undefined)continue
    assert(l.optional&&l.requires.includes(l.after),l.number)
    assert(!next.has(l.after),l.number)
    next.set(l.after,i)
    assert(!canEnter({...blank(),done:l.ancestors.filter(j=>j!==l.after)},lessons,i),l.number)
  }
  const visited=new Set(),depth=[]
  for(const [i,l] of lessons.entries()){
    if(l.optional&&!lessons[l.after]?.optional){
      let size=0
      for(let j=i;j!==undefined;j=next.get(j)){
        assert(!visited.has(j),l.number)
        visited.add(j)
        size++
      }
      assert(size>=3,l.number)
    }
    assert(children[i].length<=(l.optional?1:2),l.id)
    if(children[i].length===2)assert.equal(children[i].filter(j=>lessons[j].optional).length,1,l.id)
    depth[i]=1+Math.max(0,...l.requires.filter(j=>children[j].length===1).map(j=>depth[j]))
    if(!children[i].length)assert(depth[i]>=3,l.number)
  }
  assert.equal(visited.size,lessons.length-main.length)
  assert.equal(children.filter(list=>!list.length).length,57)
  assert.equal(main.length,164)
  assert.equal(main.at(-1).id,'s9-5-line')
  assert.deepEqual(main.at(-1).ancestors,main.slice(0,-1).map(l=>index(l.id)))
})

test('chapter five grows from projections to reusable paired proofs, then splits once',()=>{
  const ids=['03-project','03-02','03-neg','03-03','lab-fan','lab-dispatch','lab-negative-chain','03-06']
  const [start,a,b,c,fan,branch]=ids.map(index)
  assert.equal(lessons[a].number,'5-4')
  assert.equal(lessons[fan].number,'5-7')
  assert.deepEqual(lessons[fan].tasks.map(t=>t.config.creates),['forkImp','mapAnd'])
  for(const part of lessons[fan].rewards)
    assert(lessons[branch].tasks.some(t=>solution(t).nodes.some(n=>n.kind===part)),part)
  const pass=(state,i)=>{
    for(const t of lessons[i].tasks)recordTask(state,lessons[i],i,t,solution(t),'Personal')
  }
  const fresh=blank()
  for(const i of [...lessons[start].ancestors,start])pass(fresh,i)
  const old=structuredClone(fresh)
  for(const i of [a,b,c,fan]){
    assert(canEnter(fresh,lessons,i))
    assert(!canEnter(fresh,lessons,i+1))
    assert(!canEnter(fresh,lessons,index('lab-either')))
    pass(fresh,i)
  }
  assert(canEnter(fresh,lessons,index('lab-either')))
  for(const id of ids.slice(5)){
    const i=index(id)
    assert(canEnter(fresh,lessons,i))
    if(id!=='03-06')assert(!canEnter(fresh,lessons,i+1))
    pass(fresh,i)
  }

  // A draft or pass flag is not a proof. A rechecked submission is
  // retained even if a new exercise was inserted before its old location.
  const key=taskKey(lessons[c],lessons[c].tasks[0])
  old.sets[key]={index:0,saves:[{board:solution(lessons[c].tasks[0])}]}
  old.taskDone.push(key)
  resumeCourse(old,lessons)
  assert(!canEnter(old,lessons,c)&&!canEnter(old,lessons,fan))
  pass(old,c)
  resumeCourse(old,lessons)
  assert(old.done.includes(c)&&!old.done.includes(b)&&!old.done.includes(a))
  assert(canEnter(old,lessons,c)&&canEnter(old,lessons,fan))
  delete old.notebook['03-project']
  resumeCourse(old,lessons)
  assert(!old.done.includes(c)&&!canEnter(old,lessons,fan))
  assert(old.notebook[key])
})

test('a journal containing only the path to a single goal can solve it',()=>{
  for(const [i,l] of lessons.entries()){
    const state=blank()
    for(const j of [...l.ancestors,i]){
      const base=lessons[j]
      for(const t of base.tasks)state.notebook[taskKey(base,t)]={name:'Personal',board:solution(t)}
    }
    resumeCourse(state,lessons)
    assert(state.done.includes(i),l.id)
    assert.equal(state.done.length,l.ancestors.length+1,l.id)
  }
})

// A starter can use different card numbers than a finished solution. Match
// cards one-to-one, renaming each binder's local input along with the card.
function extendsBoard(start,end){
  const rename=new Map(),used=new Set()
  const wires=Object.entries(start.links).map(([pin,from])=>[...pin.split('.'),from])
  const mapped=id=>/^[st]/.test(id)?id:rename.get(id)
  function match(i){
    for(const [card,port,source] of wires){
      const to=mapped(card),from=mapped(source)
      if(!to)continue
      const actual=end.links[to+'.'+port]
      if(!actual||from&&actual!==from)return false
    }
    const card=start.nodes[i]
    if(!card)return true
    for(const {id,kind} of end.nodes){
      if(kind!==card.kind||used.has(id))continue
      const local='l'+card.id.slice(1)
      rename.set(card.id,id).set(local,'l'+id.slice(1))
      used.add(id)
      if(match(i+1))return true
      used.delete(id)
      rename.delete(card.id)
      rename.delete(local)
    }
    return false
  }
  return match(0)
}

test('only explicit repair exercises require removing starter cards or wires',()=>{
  const repairs=[]
  for(const l of lessons)for(const t of l.tasks){
    const answers=[solution(t),t.config.alternativeAnswer].filter(Boolean)
    if(!answers.some(b=>extendsBoard(t.start,b)))repairs.push(l.id+'@'+t.taskId)
  }
  assert.deepEqual(repairs,['02-nested@2','s9-4-audit@2'])
})

test('long proofs do not lead straight into short wiring drills on a guided route',()=>{
  // A pair of applications fits in eight actions. At eighteen the player
  // could already have built both halves of an equivalence. Count each
  // placed gate and wire once, allowing for the initial scaffold.
  const size=b=>b.nodes.length+Object.keys(b.links).length
  const work=t=>Math.min(...[solution(t),t.config.alternativeAnswer].filter(Boolean).map(size))-size(t.start)
  // Check the actual entrance to both branches, including return visits.
  for(const l of lessons)for(const [i,t] of l.tasks.entries()){
    const previous=i?l.tasks[i-1]:lessons[l.requires[0]]?.tasks.at(-1)
    const id=t.id+'@'+t.taskId,count=work(t)
    assert(count<=30,id)
    if(!['02-nested@2','s9-4-audit@2'].includes(id))assert(count>0,id)
    if(previous&&work(previous)>=18)assert(count>8,previous.id+' → '+id)
  }
  for(const [id,ids] of Object.entries({
    '03-morgan':['2','1'],'09-quot':['2','warmup','1'],'lab-fibres':['3','1','2'],
    'lab-timer':['1','2'],'s3-1-cancel':['2','1'],'s6-5-identity':['1','islands']
  }))assert.deepEqual(level(id).tasks.map(t=>t.taskId),ids)
  assert(index('lab-reduce')<index('lab-digits'))
  assert(index('lab-meet-order')<index('lab-strict')&&index('lab-strict')<index('lab-strict-chain'))
  assert(!level('lab-memory').optional&&level('lab-mutual').optional)
})

test('a moved task keeps its draft, its submitted circuit and the active cursor',()=>{
  const state=blank()
  for(const l of lessons)for(const t of l.tasks){
    const key=taskKey(l,t)
    state.notebook[key]={name:key,board:structuredClone(solution(t))}
  }
  const moved=['lab-memory@2','lab-repairs@2','lab-repairs@3','lab-repairs@4','lab-strict@2','lab-refine@3','lab-refine@4']
  for(const key of moved)state.sets[key]={index:0,saves:[{name:'草稿',board:{links:{}}}]}
  state.at='lab-memory'
  state.taskAt[state.at]='2'
  resumeCourse(state,lessons)
  assert.equal(state.at,'lab-mutual')
  assert.equal(state.taskAt[state.at],'1')
  assert.equal(state.done.length,lessons.length)
  for(const key of moved){
    const l=lessons.find(l=>l.tasks.some(t=>t.config.formerLevel===key))
    assert(l&&state.taskDone.includes(key))
    assert.equal(state.notebook[key].name,key)
    assert.equal(state.sets[key].saves[0].name,'草稿')
  }
})

test('a previously solved task that moved later is replayed once the new first task passes',()=>{
  const state=blank(),l=level('lab-edge'),i=index(l.id)
  const [first,later]=l.tasks
  for(const j of l.ancestors)for(const t of lessons[j].tasks){
    state.notebook[taskKey(lessons[j],t)]={name:'旧解法',board:solution(t)}
  }
  state.notebook[taskKey(l,later)]={name:'原第一题',board:solution(later)}
  resumeCourse(state,lessons)
  assert.equal(taskStatus(state,l,1,true),'locked')
  const live=withLibrary(first,state,buildLibrary(lessons,state,i))
  assert(assessTask(solution(first),live).pass)
  submitSolution(state,lessons,i,live,solution(first),'新第一题')
  assert.equal(taskStatus(state,l,1,true),'done')
  assert(state.done.includes(i))
  assert.deepEqual(routeProgress(state,lessons,i,1).side,{done:1,total:1})
})

test('a multi-task challenge counts once, only after its last task passes',()=>{
  const state=blank(),i=index('lab-callbacks'),l=lessons[i]
  assert(l.tasks.length>1&&starred(l))
  const progress=()=>routeProgress(state,lessons,i,1)
  for(const task of l.tasks.slice(0,-1))recordTask(state,l,i,task)
  assert.deepEqual(progress().side,{done:0,total:1})
  assert.deepEqual(progress().stars,{done:0,total:1})
  recordTask(state,l,i,l.tasks.at(-1))
  recordTask(state,l,i,l.tasks.at(-1))
  assert.deepEqual(progress().side,{done:1,total:1})
  assert.deepEqual(progress().stars,{done:1,total:1})
})
