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
import {mastery,levelTags,starred} from '../dist/course/advanced.js'
import {measurements} from '../dist/ui/experiment.js'
import {caseCount,casePicker,verifiedCases} from '../dist/ui/case-picker.js'
import {buildLibrary,resumeCourse,submitSolution} from '../dist/course/library.js'
import {taskKey} from '../dist/course/progress.js'
import {archiveKey,readArchive,writePlayer,loadPlayer} from '../dist/course/profiles.js'
import {referenceDeclaration,verifiedCourse} from '../dist/ui/reference-data.js'
import {workshopSource} from '../tools/verification/workshop-source.mjs'
import {digest,checkRelease} from '../tools/verification/verification-inputs.mjs'

const cfg=route()
const {lessons,chapters}=course(cfg)
const level=id=>lessons.find(l=>l.id===id)
const task=(id,i=0)=>level(id).tasks[i]
const withBranches=(t,...ids)=>playableTask(t,ids.map(id=>lessons.indexOf(level(id))))
const first=lessons.filter(l=>l.config.series.id<=2)
const newTasks=lessons.filter(l=>l.config.proofWorkspace==='workshop').flatMap(l=>l.tasks)
const ref=t=>t.config.referenceAnswer
const read=file=>readFileSync('dist/generated/'+file,'utf8')
const data=file=>JSON.parse(read(file+'.json'))
const blank=()=>({done:[],taskDone:[],taskAt:{},notebook:{},sets:{},grants:[],developer:false})
function tryBoard(t,...answers){
  return assessTask(boardFor(t,...answers),t)
}

test('unrestricted trays use reference parts and paired choices across every series',()=>{
  const complete=lessons.map((_,i)=>i)
  const partner={left:'right',right:'left',inl:'inr',inr:'inl'}
  for(const l of lessons)for(const t of l.tasks){
    if(t.fixedTray)continue
    const expected=new Set()
    if(t.canAdd)for(const {kind} of ref(t).nodes){
      expected.add(kind)
      if(partner[kind])expected.add(partner[kind])
    }
    for(const tray of [t.tray,playableTask(t,complete).tray]){
      assert.deepEqual(tray.toSorted(),[...expected].sort(),l.number+'@'+t.taskId)
    }
  }
  assert.deepEqual(task('lab-watch').tray,['app'])
  assert(task('lab-watch').tools.includes('low'))
  assert.deepEqual(task('03-project').tray,['constant','split','bind'])
  assert.deepEqual(task('03-project',1).tray,['identity','constant','split'])
})

test('prescribed trays show the full allowed list in order, including earned alternatives',()=>{
  const complete=lessons.map((_,i)=>i)
  const order=task('lab-meet-order')
  assert.deepEqual(order.tray,['minN','equalN'])
  const withMax=withBranches(order,'lab-upper')
  assert.deepEqual(withMax.tray,['minN','maxN','equalN'])
  assert.equal(order.fixedTray,true)
  assert.equal(task('lab-meet-order',1).fixedTray,false)
  assert.equal(task('lab-watch').fixedTray,false)
  assert(assessTask(order.config.alternativeAnswer,withMax).pass)
  assert(!task('lab-strict').tray.includes('pIff'))
  assert(playableTask(task('lab-strict'),complete).tray.includes('pIff'))
  for(const l of lessons)for(const t of l.tasks.filter(t=>t.fixedTray)){
    const {only,recommended}=t.config.components
    assert.deepEqual(recommended,only)
    assert.match(t.task,/用给定的元件/)
    assert.doesNotMatch(t.task,/「|可用的运算/)
    for(const active of [t,playableTask(t,complete)]){
      assert.deepEqual(active.tray,only.filter(k=>active.tools.includes(k)))
      assert.deepEqual(active.tray.toSorted(),active.tools.toSorted())
    }
  }
})

test('introductory topics keep their independent challenges off the main path',()=>{
  const seen=new Set()
  const topic=l=>l.config.series.id+'/'+l.chapter.title.replace(/ [IV]+$/,'')
  for(const title of new Set(first.map(topic))){
    const group=first.filter(l=>topic(l)===title)
    assert(group.some(mastery),title)
    for(const l of group){
      if(!mastery(l))continue
      assert(l.optional)
      assert(starred(l))
      assert.match(levelTags(l),/^(支线|选做)$/)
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
  assert.equal(seen.size,22)
  for(const l of lessons.filter(l=>!l.optional))for(const k of seen)assert(!l.ancestors.includes(k),l.id)
  const t=task('lab-ledger'),c=t.cases[0]
  const candidates=c.given.map((_,i)=>'s'+i)
  assert.deepEqual(matchingPorts(t.start,c,'t0.0',candidates),candidates)
  assert(!assessTask({...ref(t),links:{...ref(t).links,'t0.0':'s0'}},t).pass)
  assert(!assessTask({...ref(t),links:{...ref(t).links,'t0.0':'s2'}},t).pass)
})

test('the route teaches implication and assumptions before either compound connective',()=>{
  assert.deepEqual(chapters.slice(3,8).map(c=>c.title),['命题逻辑 I','命题逻辑 II','命题逻辑 III','命题逻辑 IV','谓词与量词'])
  assert.equal(chapters.find(c=>c.series.id===2).number,16)
  assert.deepEqual(lessons.filter(l=>l.chapter.title==='命题逻辑 I').map(l=>l.id),[
    'lab-claims','lab-fixed-truth','lab-denial','lab-absurd','lab-deny-proof',
    'lab-reverse-promise','lab-apply-evidence','lab-assume','lab-broken-promise'
  ])
  for(const [part,firstUse] of [['pIf','lab-claims'],['pFalse','lab-fixed-truth'],['pAnd','lab-both'],['pOr','lab-either']])
    assert.equal(lessons.find(l=>l.tasks.some(t=>t.tools.includes(part))).id,firstUse)
  assert.deepEqual(level('lab-both').tasks.map(t=>taskKey(level('lab-both'),t)),['lab-both','03-01','03-false'])
  assert.deepEqual(level('lab-both').tasks.map(t=>t.unlock),[['pAnd'],['pair'],['truthIntro']])
  assert(level('03-04').ancestors.includes(lessons.indexOf(level('lab-either'))))
  assert.equal(task('lab-denial').config.creates,'pNot')
  assert.deepEqual(task('lab-encode-or').tools.toSorted(),['pFalse','pIf'])
  for(const id of ['lab-claims','lab-apply-evidence','lab-assume','lab-fixed-truth','lab-denial','lab-both','lab-either'])
    assert(task(id).config.introPages.length)
  const truth=id=>observe(assessTask(ref(task(id)),task(id)).ir).map(row=>row.slice(1).join(''))
  assert.deepEqual(truth('lab-claims'),['真','真','假','真'])
  assert.deepEqual(truth('lab-fixed-truth'),['真假','真假'])
  assert.deepEqual(truth('lab-denial'),['真','假'])
  assert.deepEqual(truth('lab-either'),['假假','真假','真假','真真'])
  assert(!assessTask(ref(task('lab-access')),task('lab-access',1)).pass)
})

test('old door and observation circuits survive a chapter split without skipping new work',()=>{
  const state=blank(),door=lessons.indexOf(level('lab-access'))
  for(const [i,l] of lessons.entries()){
    if(i===door)break
    if(l.optional)continue
    for(const t of l.tasks)if(taskKey(l,t)!=='lab-both')
      state.notebook[taskKey(l,t)]={name:l.id,board:structuredClone(ref(t))}
  }
  const watch=state.notebook['lab-watch'].board
  const first=watch.links['p0.1']
  watch.nodes.push({kind:'testWire',id:'p2'},{kind:'testWire',id:'p3'})
  watch.uid=4
  Object.assign(watch.links,{'p2.0':first,'p3.0':'p2','p0.1':'p3'})
  state.sets['lab-watch']={saves:[{board:structuredClone(watch)}]}
  state.at='lab-claims'
  state.taskAt[state.at]='2'
  state.notebook['lab-claims@2']={name:'旧门禁',board:structuredClone(ref(task('lab-access')))}
  state.sets['lab-claims@2']={saves:[structuredClone(state.notebook['lab-claims@2'])]}
  resumeCourse(state,lessons)
  assert.equal(state.at,'lab-access')
  assert.equal(state.sets['lab-access'].saves[0].name,'旧门禁')
  assert.equal(state.sets['lab-watch'].saves[0].board.links['p0.1'],first)
  assert(state.taskDone.includes('lab-watch'))
  assert(!state.taskDone.includes('03-01'))
  submitSolution(state,lessons,lessons.indexOf(level('lab-both')),task('lab-both'),ref(task('lab-both')),'补课')
  assert(state.taskDone.includes('03-01'))
  assert(state.taskDone.includes('lab-access'))
  assert(!state.done.includes(door))
  assert(!state.taskDone.includes('lab-access@2'))
})

test('observations follow the live gates and current case without a probe part',()=>{
  assert(!lessons.some(l=>l.tasks.some(t=>t.tools.includes('testWire'))))
  const t=task('lab-watch')
  const report=assessTask(ref(t),t)
  const rows=measurements(report.ir)
  assert.equal(rows.length,8)
  const flip=rows.find(row=>row.label==='x = 假，f = 10')
  const root=report.ir.goals[0].root
  assert.deepEqual(['s0',ref(t).links[root+'.1'],root,'t0'].map(id=>flip.current.get(id)),['假','真','假','假'])
  const partial=measurements(assessTask(t.start,t).ir)
  assert.equal(partial[0].current.get('t0'),'—')
  for(const l of first)for(const base of l.tasks){
    if(!base.hasCases)continue
    const report=assessTask(ref(base),base)
    const c=base.cases[0]
    const count=caseCount(base,c,report)
    assert(count>0,l.id)
    const preview=casePicker(base,c,0,report,false)
    assert.doesNotMatch(preview,/case-nav|data-do="case:/,l.id)
    assert.match(preview,/^<section [^>]+><div class="case-grid"/,l.id)
    assert.equal(preview.split('aria-label="查看案例 ').length-1,count,l.id)
    const checked=verifiedCases(base,c,report)
    assert(!checked.includes('undefined'),l.id)
    assert.match(checked,/class="result-row"/)
  }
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

  const door=task('lab-access')
  const either=['pOr','a','b']
  const exclusive=['pAnd',either,['pIf',['pAnd','a','b'],['pFalse']]]
  assert(tryBoard(door,['pAnd','c',either]).pass)
  const wrong=tryBoard(withBranches(door,'lab-fixed-truth'),['pAnd','c',exclusive])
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
  const watch=r.ir.nodes.find(n=>n.op==='app'&&n.id!==r.ir.goals[0].root)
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
  const outside=tryBoard(withBranches(ratio,'lab-opposite'),['plusQ',['timesQ',two,'b'],['negQ','a']])
  assert(!outside.pass)
  assert.match(outside.first.msg,/右端点/)
  assert(!tryBoard(task('lab-inventory'),['pushL',['one'],'xs']).pass)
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
  const half=withBranches(task('lab-halves'),'lab-join','s2-2-count','lab-cut')
  const unit=['one'],four=['twice',['twice',unit]]
  const firstFive=tryBoard(half,['recur',['zero'],n=>r=>['addNat',
    ['app',['choose',['succ',r],r],['evenB',n]],['subN',n,four]]])
  const correct=assessTask(ref(half),half).ir
  assert.deepEqual(observe(firstFive.ir,[],5),observe(correct,[],5))
  assert.notDeepEqual(observe(firstFive.ir),observe(correct))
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
  assert.throws(change('lab-left-inverse',t=>Object.values(t.components.laws)[0].term='q_lab_unique_1_0_0'),/未完成/)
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
  for(const t of lessons.flatMap(l=>l.tasks).filter(t=>t.config.pair)){
    const rows=report.rows.filter(r=>r.level===t.id&&r.task===t.taskId)
    assert.equal(rows.length,t.cases.length)
    for(const row of rows){
      const parts=t.config.pair.map(p=>bank.rows.find(r=>r.level===t.id&&r.task===p.taskId&&r.case===row.case))
      assert.deepEqual(row.targets,parts.flatMap(p=>p.targets))
      assert.deepEqual(row.checks,parts.flatMap(p=>p.checks))
      assert(row.checks.every(k=>Array.isArray(report.axioms[k])))
    }
  }
  for(const t of lessons.flatMap(l=>l.tasks).filter(t=>t.config.bankForm==='alternative')){
    const match=r=>r.level===t.id&&r.task===t.taskId
    const original=bank.rows.filter(match),shown=report.rows.filter(match)
    assert.deepEqual(shown.map(r=>r.targets),original.map(r=>r.alternatives))
    assert.deepEqual(shown.map(r=>r.alternatives),original.map(r=>r.targets))
  }
  assert.throws(()=>verifiedCourse(lessons,bank))
  assert.throws(()=>verifiedCourse(lessons,bank,lab,lab))
})
