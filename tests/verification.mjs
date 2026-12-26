import {lessons,chapters,targetCase,reference,puzzle,player} from './helpers/course.mjs'
import {readFileSync} from 'node:fs'
import {proofPackage} from '../dist/core/proof-package.js'
import assert from 'node:assert/strict'
import {assess,infer,checkGraph} from '../dist/core/proof.js'
import {preview} from '../dist/core/lean-preview.js'
import {proofPath,formatLean,summaryKind} from '../dist/ui/proof-summary.js'
import {checkRelease,projects} from '../tools/verification/verification-inputs.mjs'
import {referenceDeclaration} from '../dist/ui/reference-data.js'
import {applyProgress} from '../dist/course/progress.js'

const cases=lessons.flatMap(l=>l.tasks.flatMap(t=>t.cases)).length
let replays=0,openExercises=0
for(const level of lessons)for(const t of level.tasks){
  const b=t.config.referenceAnswer
  const packet=JSON.parse(JSON.stringify(proofPackage(lessons,t,b)))
  assert(packet.policy.boardValid)
  assert.equal(packet.task,t.taskId)
  for(const {proof:ir,index,exercisePassed,judgments} of packet.cases){
    const c=t.cases[index],original=assess(b,c)
    assert(exercisePassed)
    const kind=summaryKind(t,original)
    if(judgments.length)assert.equal(kind,'subgoals')
    else assert.equal(kind,t.taskKind)
    assert.equal(ir.version,1)
    assert.equal(ir.verification.lean,'unchecked')
    assert.deepEqual(ir,original.ir)
    assert.deepEqual(infer({...b,pos:{},uid:9999},c).ir,ir)
    assert.equal(preview(ir).code,original.code)
    const {steps,given}=proofPath(original)
    assert(steps.length&&ir.goals.every(g=>steps.some(s=>s.id===g.root)))
    assert(given.every(g=>!g.local))
    steps.forEach(({title,text,refs},i)=>{
      assert(title&&text.length&&text.every(part=>typeof part==='string'||typeof part.math==='string'))
      assert(refs.every(n=>n>0&&n<=i))
    })
    const formatted=formatLean(original.code)
    assert(formatted.includes(':=\n  '))
    assert.equal(formatted.replace(/\s+/g,' '),original.code.replace(/\s+/g,' '))
    assert(!original.code.includes('undefined'))
    assert.deepEqual(checkGraph(ir).ir,ir)
    for(const n of ir.nodes){
      assert(n.args.every(k=>k===null||ir.facts[k]))
      if(n.binds)assert(!ir.facts[n.id].free.includes(n.binds))
    }
    for(const goal of ir.goals)assert(ir.types[goal.type])
    if(c.assessment==='subgoals'){
      assert(!ir.verification.local&&judgments.length&&ir.goals.every(g=>g.status==='open'))
      openExercises++
    }else assert(ir.verification.local)
    replays++
  }
}
assert.equal(replays,cases)
const unused={...reference('2-4'),nodes:[...reference('2-4').nodes,{id:'p99',kind:'em'}]}
const detached=infer(unused,targetCase('2-4')).ir
assert(!detached.rules.includes('em'))
assert(!proofPath(infer(unused,targetCase('2-4'))).steps.some(s=>s.id==='p99'))
const reversal=proofPath(assess(reference('3-6'),targetCase('3-6')))
assert.deepEqual(reversal.steps.map(s=>s.title),['引入假设','取右','取左','合并条件','引入蕴含'])
assert.deepEqual(reversal.steps.map(s=>s.refs),[[],[1],[1],[2,3],[1,4]])
assert.equal(proofPath(assess(reference('4-3'),targetCase('4-3'))).steps.at(-1).title,'全称引入')
const forged=structuredClone(detached)
forged.goals[0].root=null
forged.verification.lean='verified'
const checkedAgain=checkGraph(forged)
assert(!checkedAgain.pass&&checkedAgain.ir.verification.lean==='unchecked')
assert.throws(()=>checkGraph({...detached,version:2}))
console.log('Proof graph round trips:',replays,'cases including',openExercises,'open exercises.')
let cuts=0
for(const l of lessons)for(const t of l.tasks)for(const c of t.cases){
  const b=t.config.referenceAnswer
  for(const key of Object.keys(b.links)){
    const partial=structuredClone(b)
    delete partial.links[key]
    const {ir,code}=infer(partial,c)
    assert.equal(preview(JSON.parse(JSON.stringify(ir))).code,code)
    assert.equal(formatLean(code).replace(/\s+/g,' '),code.replace(/\s+/g,' '))
    cuts++
  }
}
console.log('Partially disconnected graphs rendered:',cuts)

checkRelease()
const verified=JSON.parse(readFileSync('dist/generated/verification.json'))
assert.equal(verified.levels,lessons.length)
assert.equal(verified.cases,cases)
assert.equal(verified.tasks,lessons.reduce((n,l)=>n+l.tasks.length,0))
assert.equal(verified.subgoals,openExercises)
assert.equal(verified.rows.length,cases)
assert.deepEqual(verified.rows.map(r=>[r.level,r.task,r.case]),lessons.flatMap(l=>l.tasks.flatMap(t=>t.cases.map((c,i)=>[l.id,t.taskId,i+1]))))
assert(verified.rows.every(r=>r.checks.length&&r.checks.every(k=>Array.isArray(verified.axioms[k]))))
assert.equal(verified.declarations,Object.keys(verified.axioms).length)
assert.deepEqual(Object.keys(verified.projects),Object.keys(projects))
for(const [id,project] of Object.entries(projects)){
  const source=readFileSync('dist/generated/'+project.module+'.lean','utf8')
  const rows=verified.rows.filter(r=>r.workspace===id)
  assert.equal(rows.flatMap(r=>r.checks).length,verified.projects[id].declarations)
  for(const row of rows){
    const level=lessons.find(l=>l.id===row.level)
    assert.equal(level.config.proofWorkspace??'course',id)
    const task=level.tasks.find(t=>t.taskId===row.task)
    assert.equal(row.targets.length,task.cases[row.case-1].goals.length)
    for(const name of row.targets.concat(row.alternatives||[])){
      assert(row.checks.includes(name))
      const text=referenceDeclaration(source,name)
      assert(text.includes(' '+name+' ')&&text.includes(' :=')&&!text.includes('#print'),name)
    }
  }
}
const frontier=verified.projects.frontier
const replay=JSON.parse(readFileSync('dist/generated/frontier-check.json'))
assert.equal(replay.root,frontier.trace.root)
assert.equal(replay.sourceSHA256,frontier.sourceSHA256)
assert.equal(replay.mode,'verified')
assert.equal(replay.checker,'con-leche')
assert(frontier.trace.steps.includes('q_s9_5_residue_1_0_0'))
assert(frontier.trace.steps.includes('q_s9_5_power_3_0_0'))
assert(frontier.trace.steps.includes('q_s9_5_gap_2_0_0'))
assert(frontier.trace.steps.includes('q_s9_5_transfer_2_0_0'))
assert(frontier.trace.steps.every(n=>verified.axioms[n]&&!n.includes('epsilon')&&!n.includes('weight')))
assert(frontier.trace.required.includes('New.eventually_primeRemainder_le_mul_rpow'))
assert(frontier.trace.required.includes('New.LFunction_ne_zero_of_primeRemainder_le'))
assert(frontier.trace.excluded.includes('New.grh'))
const end=lessons.at(-1).tasks.at(-1)
assert.equal(end.id,'s9-5-line')
assert(!end.cases[0].given.some(g=>!g.constant))
assert.deepEqual(end.cases[0].goals,['RiemannHypothesis'])
assert.deepEqual(verified.rows.at(-1).targets,[frontier.trace.root])
assert.match(referenceDeclaration(readFileSync('dist/generated/Frontier.lean','utf8'),frontier.trace.root),
  /^theorem q_s9_5_line_2_0_0\s+: RiemannHypothesis := Q\.assemble /)
const arithmetic=lessons.filter(l=>l.config.series.id===2)
assert.equal(arithmetic.length,49)
assert.deepEqual(arithmetic.filter(l=>!l.optional).map(l=>l.id),['s2-1-step','s2-1-unit'])
assert.equal(chapters.length,63)
assert.deepEqual(chapters.slice(0,8).map(c=>c.title),['类型与项','函数与证明','命题逻辑','谓词与量词','等式与代换','经典逻辑','集合与关系','归纳类型与数学归纳法'])
assert.equal(new Set(lessons.map(l=>l.number)).size,lessons.length)
assert(!lessons.filter(l=>l.config.series.id===1).some(l=>l.tools.some(k=>['succ','predNat','leChain','leAnti','strong'].includes(k))))
const dev2=player()
applyProgress(dev2,lessons,arithmetic[0],'unlockSeries')
assert.deepEqual(dev2.grants,arithmetic.map(l=>l.id))
assert.deepEqual(dev2.done,[])
assert.equal(Object.keys(dev2.sets).length,1)
applyProgress(dev2,lessons,arithmetic[0],'finishSeries')
assert.deepEqual(dev2.done.map(i=>lessons[i].id),arithmetic.map(l=>l.id))
for(const id of ['s2-2-count','s2-6-fix']){
  const c=lessons.find(l=>l.id===id).cases[0]
  const identity=puzzle(['bind'],{'p0.0':'l0','t0.0':'p0'})
  assert(assess(identity,{...c,behavior:null}).pass)
  assert(!assess(identity,c).pass)
}
const gate=lessons.find(l=>l.id==='s2-6-parity')
assert.deepEqual(gate.requires.map(i=>lessons[i].id),['s2-1-unit'])
console.log('Arithmetic paths, isolated progress, calculation laws and offline verification manifest passed.')

const scoped=verified.rows.filter(r=>r.scope)
for(const row of scoped){
  const task=lessons.find(l=>l.id===row.level).tasks.find(t=>t.taskId===row.task)
  const packet=proofPackage(lessons,task,task.config.referenceAnswer)
  assert.equal(row.scope,packet.scope)
  const expected=task.cases[row.case-1].given.filter(g=>!g.local&&!g.constant)
  assert.deepEqual(row.assumptions,expected.map(({term,type})=>({term,type})))
  if(row.scope==='conditional')assert(row.assumptions.length>0)
}
assert.deepEqual(scoped.filter(r=>r.scope==='conditional'&&r.level.startsWith('s8-')).map(r=>r.level),
  ['s8-8-explicit','s8-8-explicit'])
const rvm=lessons.find(l=>l.id==='s8-9-rvm').tasks[2]
assert(rvm.cases[0].given.every(g=>g.constant))
assert.deepEqual(rvm.cases[0].goals,['∃ c : Real, ∀ t : Real, Q.large t → Q.countError t ≤ Q.logBound c t'])

// The existential counterexample must actually depend on all three learner steps.
const quintic=referenceDeclaration(readFileSync('dist/generated/References.lean','utf8'),'q_s4_8_radicals_4_0_0')
assert.match(quintic,/ : ∃ x : Complex, IsAlgebraic Rat x ∧ \(x ∈ solvableByRad Rat Complex → False\) :=/)
for(const i of [1,2,3])assert(quintic.includes('q_s4_8_radicals_'+i+'_0_0'))
assert(!quintic.includes('not_solvable_by_rad'))
