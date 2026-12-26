import test from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {course,playableTask} from '../dist/course/lessons.js'
import {route} from '../tools/course/route.mjs'
import {boardFor} from './helpers/board.mjs'
import {validate,assessTask,loop,escapesScope,checkGraph} from '../dist/core/proof.js'
import * as M from '../dist/core/workshop/exact.js'
import {observe} from '../dist/core/workshop/experiment.js'
import {matchingPorts} from '../dist/board/port-state.js'
import {proofPath} from '../dist/ui/proof-summary.js'
import {wireTerms} from '../dist/board/port-pattern.js'
import {mastery} from '../dist/course/advanced.js'
import {buildLibrary,resumeCourse} from '../dist/course/library.js'
import {taskKey} from '../dist/course/progress.js'
import {archiveKey,readArchive,writePlayer,loadPlayer} from '../dist/course/profiles.js'
import {referenceDeclaration,verifiedCourse} from '../dist/ui/reference-data.js'
import {workshopSource} from '../tools/verification/workshop-source.mjs'
import {digest,checkRelease} from '../tools/verification/verification-inputs.mjs'

const cfg=route()
const {lessons,chapters}=course(cfg)
const level=id=>lessons.find(l=>l.id===id)
const task=(id,i=0)=>level(id).tasks[i]
const first=lessons.filter(l=>l.config.series.id<=2)
const newTasks=lessons.filter(l=>l.config.proofWorkspace==='workshop').flatMap(l=>l.tasks)
const ref=t=>t.config.referenceAnswer
const read=file=>readFileSync('dist/generated/'+file,'utf8')
const data=file=>JSON.parse(read(file+'.json'))
const blank=()=>({done:[],taskDone:[],taskAt:{},notebook:{},sets:{},grants:[],developer:false})
function tryBoard(t,...answers){
  return assessTask(boardFor(t,...answers),t)
}

test('active course has independent, sequential, unavoidable chapter challenges',()=>{
  const seen=new Set()
  for(const chapter of chapters.filter(c=>c.series.id<=2)){
    const group=first.filter(l=>l.chapter===chapter)
    assert(group.some(mastery),chapter.title)
    assert(mastery(group.at(-1)))
    for(const l of group){
      if(!l.optional)for(const k of seen)assert(l.ancestors.includes(k),l.id)
      if(!mastery(l))continue
      assert(!l.optional)
      seen.add(lessons.indexOf(l))
      for(const t of l.tasks){
        assert(t.cases.every(c=>c.independent))
        assert(!t.hints.length&&!t.start.nodes.length&&!Object.keys(t.start.links).length)
        assert(!t.config.assessment)
        assert(t.config.objective)
        assert.equal(!!t.outro,t===l.tasks.at(-1))
      }
    }
  }
  for(const l of lessons.slice(first.length))for(const k of seen)assert(l.ancestors.includes(k),l.id)
  const t=task('lab-ledger'),c=t.cases[0]
  const candidates=c.given.map((_,i)=>'s'+i)
  assert.deepEqual(matchingPorts(t.start,c,'t0.0',candidates),candidates)
  assert(!assessTask({...ref(t),links:{...ref(t).links,'t0.0':'s0'}},t).pass)
  assert(!assessTask({...ref(t),links:{...ref(t).links,'t0.0':'s2'}},t).pass)
})

test('a supplier return changes warehouse stock, and two successful checks still open the door',()=>{
  const ledger=task('lab-ledger')
  const receipt=(change,increased)=>assessTask({...ledger.start,links:{
    't0.0':'s1','t1.0':change,'t2.0':increased
  }},ledger)
  assert.match(ledger.task,/退给供应商/)
  assert(receipt('s3','s5').pass) // The warehouse sends two items out.
  assert(!receipt('s2','s5').pass)
  assert(!receipt('s3','s4').pass)

  const door=task('lab-claims',1)
  const either=['pOr','a','b']
  const exclusive=['pAnd',either,['pIf',['pAnd','a','b'],['pFalse']]]
  assert(tryBoard(door,['pAnd','c',either]).pass)
  const wrong=tryBoard(door,['pAnd','c',exclusive])
  assert(!wrong.pass)
  assert.match(wrong.first.msg,/a = 真，b = 真，c = 真/)
})

test('examples, diagrams and encyclopedia formulas keep the premises of the given rules',()=>{
  const carry=task('04-carry').config,induct=task('07-invariant').config
  const exists=[...carry.inputs.map(i=>'('+i.type+')'),carry.outputs[0].type].join(' → ').replaceAll(' : A','')
  const step=induct.inputs.find(i=>i.term==='step').type.replace('∀ n : Nat, ','').replace('Nat.succ n','n+1')
  for(const [id,expected] of [['04-carry',exists],['07-invariant',step]]){
    const t=task(id).config
    assert.equal(t.example,expected)
    assert.equal(t.introFigure.caption,expected)
    assert.equal(level(id).config.encyclopedia.formula,expected)
  }
})

test('no earlier reference board can be submitted unchanged in a new exercise',()=>{
  const previous=[]
  for(const l of first)for(const t of l.tasks){
    if(newTasks.includes(t))for(const [name,b] of previous){
      if(Object.keys(b.links).filter(k=>k.startsWith('t')).length!==t.cases[0].goals.length)continue
      assert(!validate(b,t)||!assessTask(b,t).pass,name+' → '+taskKey(l,t))
    }
    for(const b of [ref(t),t.config.alternativeAnswer])if(b)previous.push([taskKey(l,t),b])
  }
})

test('all installed boards, alternatives, missing links, observations and proof graphs',()=>{
  const done=lessons.map((_,i)=>i)
  for(const l of lessons)for(const t of l.tasks){
    const label=taskKey(l,t)
    assert(!assessTask(t.start,t).pass,label)
    assert(validate(ref(t),t)&&assessTask(ref(t),t).pass,label)
    const alternate=t.config.alternativeAnswer
    if(alternate){
      const active=playableTask(t,done)
      assert(validate(alternate,active)&&assessTask(alternate,active).pass,label)
    }
    if(!newTasks.includes(t))continue
    for(const b of [ref(t),alternate].filter(Boolean)){
      const report=assessTask(b,t)
      const {ir}=report
      assert.deepEqual(checkGraph(ir).ir,ir)
      assert(!report.code.includes('undefined'))
      assert(ir.goals.every(g=>proofPath(report).steps.some(s=>s.id===g.root)),label)
      if(ir.workshop){
        assert(report.certificate.scope)
        const rows=observe(ir,[],6)
        assert(rows.length&&rows.every(row=>row.length===1+ir.goals.length),label)
        assert(!rows.some(row=>row.includes('—')),label+' '+JSON.stringify(rows))
        for(const goal of ir.goals)assert(!wireTerms(ir)(goal.root).includes('undefined'))
      }
      for(const key of Object.keys(b.links)){
        const links={...b.links}
        delete links[key]
        assert(!assessTask({...b,links},t).pass,label+' missing '+key)
      }
    }
  }
})

test('every port participates in cycle and binder checks, including third theorem arguments',()=>{
  const t=task('lab-drop')
  const nodes=['bind','scaleDown','app'].map((kind,i)=>({kind,id:'p'+i}))
  const board={nodes,uid:3,links:{'p1.2':'p2','p2.0':'p1'},pos:{}}
  assert(loop(board.links,'p2','p2',true))
  assert(!validate(board,t))
  board.links={'p1.2':'l0','t0.0':'p1'}
  assert(escapesScope(board))
  assert(!validate(board,t))
  board.links={'p1.2':'l0','p0.0':'p1','t0.0':'p0'}
  assert(validate(board,t))
  assert(!assessTask(board,t).pass)
})

test('old journals, completion flags, and developer demonstrations never fill a personal library',()=>{
  const storage=new Map([['qed.profiles.v1','old'],['qed.terms.v2','older']])
  const store={getItem:k=>storage.get(k),setItem:(k,v)=>storage.set(k,v)}
  const init=readArchive(store)
  assert.deepEqual(loadPlayer(init).done,[])
  const play={...blank(),done:lessons.map(l=>l.id),taskDone:first.flatMap(l=>l.tasks.map(t=>taskKey(l,t)))}
  resumeCourse(play,lessons)
  assert.deepEqual(play.done,[])
  assert.equal(buildLibrary(lessons,play).parts.size,0)
  writePlayer(store,1,{...play,developer:true,open:true,done:['lab-left-inverse']})
  const dev=loadPlayer(readArchive(store))
  assert(dev.open&&dev.developer)
  const normal=loadPlayer(writePlayer(store,1,dev,['developer',false]))
  assert(!normal.developer&&!normal.open&&!normal.done.length)
  assert(storage.has(archiveKey))
  assert.equal(storage.get('qed.profiles.v1'),'old')
  assert.equal(storage.get('qed.terms.v2'),'older')
})

test('a type-correct circuit still needs the mathematics, including negative and tied cases',()=>{
  const wrong=tryBoard(task('lab-claims'),['pIf','b','a'])
  assert(!wrong.pass&&/a = 假，b = 真/.test(wrong.first.msg))
  const twice=task('lab-watch')
  const r=assessTask(ref(twice),twice)
  const watch=r.ir.nodes.find(n=>n.op==='testWire')
  const rows=observe(r.ir,[watch.id])
  assert.equal(rows.length,8)
  assert(rows.some(([,a,b])=>a!==b))
  assert(!tryBoard(twice,'x').pass)
  const locks=task('lab-depend')
  assert(!tryBoard(locks,x=>y=>['eqBit',x,x]).pass)
  assert(tryBoard(locks,x=>y=>['pNot',['eqBit',x,y]]).pass)
  const carry=task('lab-carry')
  assert(!tryBoard(carry,['xor','a','b'],['boolAnd','a','b']).pass)
  assert(!tryBoard(task('lab-cross'),['balance',
    ['mulNat',['credit','a'],['credit','b']],['mulNat',['debt','a'],['debt','b']]]).pass)
  const clamp=task('lab-clamp',2)
  assert.equal(assessTask(ref(clamp),clamp).certificate.scope,'符号验证 · 13 类输入')
  assert(!tryBoard(clamp,['maxN',['minN','a','x'],['minN','b','x']]).pass)
  assert(!tryBoard(task('lab-hole'),['oneQ'],['oneQ']).pass)
  const inside=task('lab-inside')
  assert(!tryBoard(inside,'a').pass)
  const interior=assessTask(ref(inside),inside).certificate
  assert.match(interior.work,/a = x，b = x \+ d（d > 0）/)
  assert.match(interior.work,/d\/2 > 0、d\/2 > 0/)
  assert.match(assessTask(ref(task('lab-refine')),task('lab-refine')).certificate.work,/d\/4 > 0、d\/4 > 0/)
  // Another solution not present in the published alternatives.
  const one=['oneQ'],two=['plusQ',one,one],three=['plusQ',two,one]
  const twoThirds=['divQ',['plusQ','a',['timesQ',two,'b']],three]
  assert(tryBoard(inside,twoThirds).pass)
  const ratio=task('lab-refine',1)
  assert(tryBoard(ratio,twoThirds).pass)
  assert(!tryBoard(ratio,['betweenQ','a','b']).pass)
  // 2b − a also has the requested distance ratio, but lies beyond b.
  const outside=tryBoard(ratio,['plusQ',['timesQ',two,'b'],['negQ','a']])
  assert(!outside.pass)
  assert.match(outside.first.msg,/右端点/)
  assert(!tryBoard(task('lab-inventory',1),['pushL',['one'],'xs']).pass)
})

test('only sound symbolic reductions count, even if a guess passes every displayed example',()=>{
  const x=M.variable('x'),p=M.variable('p','!'),zero=M.num(0),one=M.num(1)
  assert.throws(()=>M.div(x,x),/为零/)
  assert(M.identical(M.div(p,p),one))
  assert.equal(M.print(M.div(M.mul(x,M.num(-2)),M.num(-8))),'x/4')
  assert.equal(M.print(M.div(x,M.mul(M.num(2),p))),'x/(2p)')
  assert(M.identical(M.div(one,zero),zero))
  assert.throws(()=>M.equal(x,zero))
  assert.throws(()=>M.lt(zero,M.mul(x,x)))
  assert(M.le(zero,M.mul(x,x)))
  assert(M.lt(zero,M.mul(p,p)))
  assert(M.identical(M.add(M.div(one,M.num(3)),M.div(M.num(2),M.num(3))),one))
  const half=task('lab-halves')
  const unit=['one'],four=['twice',['twice',unit]]
  const firstFive=tryBoard(half,['recur',['zero'],n=>r=>['addNat',
    ['app',['choose',['succ',r],r],['evenB',n]],['subN',n,four]]])
  assert.deepEqual(observe(firstFive.ir),observe(assessTask(ref(half),half).ir))
  assert(!firstFive.pass)
  const t=task('lab-digits')
  for(const next of [n=>n,n=>['succ',n]]){
    const cyclic=tryBoard(t,['earlier',['zero'],n=>h=>['succ',['app',h,next(n)]]])
    assert(!cyclic.pass&&/小|递归/.test(cyclic.first.msg))
  }
  const linear=tryBoard(t,['earlier',['zero'],n=>h=>['succ',['app',h,['predNat',n]]]])
  assert(!linear.pass)
  const sum=task('lab-total')
  assert(!tryBoard(sum,['foldL',['zero'],n=>r=>['succ',r]]).pass)
})

test('reusable contracts cannot be weakened in a level or by an unrelated proof',()=>{
  function change(id,edit){
    const configs=cfg.map(l=>l.id===id?structuredClone(l):l)
    edit(configs.find(l=>l.id===id).tasks[0])
    return ()=>course(configs)
  }
  assert.throws(change('lab-inside',t=>t.workshop.rules.pop()),/产出任务/)
  assert.throws(change('lab-total',t=>t.workshop.recurrence.step=0),/产出任务/)
  assert.throws(change('lab-left-inverse',t=>t.outputs[0].type='1 = 1'),/完整证明/)
  assert.throws(change('lab-claims',t=>t.components.unlock.push('pNot')),/基础元件/)
  assert.throws(change('lab-left-inverse',t=>t.inputs[0].term='q_lab_unique_1_0_0'),/未完成/)
})

test('published problems, current Lean source, case lookup and exact checksums agree',()=>{
  checkRelease()
  assert.deepEqual(data('course'),JSON.parse(JSON.stringify(cfg)))
  const bank=data('verification'),lab=data('workshop-check')
  const {source,checks,rows,packets}=workshopSource()
  assert.equal(source,read('Workshop.lean'))
  assert.equal(lab.referencesSHA256,digest(JSON.stringify(packets)))
  assert.equal(lab.declarations,checks.length)
  assert.deepEqual(lab.rows,rows.map(row=>({...row,workspace:'workshop'})))
  assert(!/\b(sorry|admit|axiom|unsafe)\b/.test(source.replace(/^--.*$/gm,'')))
  for(const k of checks){
    assert(referenceDeclaration(source,k).includes(' '+k+' '))
    assert(lab.axioms[k].every(a=>['propext','Quot.sound','Classical.choice'].includes(a)))
  }
  const report=verifiedCourse(lessons,bank,lab)
  assert.equal(report.rows.length,lessons.flatMap(l=>l.tasks.flatMap(t=>t.cases)).length)
  assert(report.rows.filter(r=>r.level==='s2-6-sqrt').every(r=>r.workspace==='workshop'))
  assert.throws(()=>verifiedCourse(lessons,bank))
  assert.throws(()=>verifiedCourse(lessons,bank,lab,lab))
})
