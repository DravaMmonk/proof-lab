import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {lessons,puzzle} from './helpers/course.mjs'
import {compile} from '../dist/course/lessons.js'
import {assess,infer,choiceSource} from '../dist/core/proof.js'
import {proofPackage} from '../dist/core/proof-package.js'
import {checkGroups} from '../dist/ui/reference-data.js'

const audit=lessons.find(l=>l.id==='s9-4-audit')
const [,review,rebuild]=audit.tasks
const c=review.cases[0],wrong=assess(review.start,c)
assert(infer(review.start,c).pass)
assert(wrong.ir.verification.local&&!wrong.pass)
assert.equal(wrong.first.id,'s2')
assert.match(wrong.first.msg,/草稿甲.*选择公理/)
assert.equal(proofPackage(lessons,review,review.start).cases[0].exercisePassed,false)
const repaired=structuredClone(review.start)
repaired.links['p1.0']='s3'
repaired.nodes.push({id:'p2',kind:'em'})
const right=assess(repaired,c)
assert(right.pass)
assert(!right.ir.used.includes('p2')&&!right.ir.used.includes('s2'))
assert(right.ir.used.includes('s3'))
assert(!choiceSource(right.ir))

// The classic shortcut also works when hidden under a binder.
for(const rule of ['app','dne']){
  const links={'t0.0':'p0','p0.0':'p1','p1.0':'p2','p1.1':'p3','p2.0':'s1','p2.1':'l0'}
  const b=puzzle(['bind','app','either',rule],{...links,...(rule==='app'?{'p3.0':'s2','p3.1':'s0'}:{'p3.0':'s0'})})
  const test=assess(b,rebuild.cases[0])
  assert(test.ir.verification.local&&!test.pass)
  assert.equal(test.first.id,rule==='app'?'s2':'p3')
}
const em=assess(puzzle(['em'],{'t0.0':'p0'}),{...c,goals:['P ∨ (P → False)']})
assert(em.ir.verification.local&&!em.pass)
assert.equal(em.first.id,'p0')

const incomplete=structuredClone(audit.config)
delete incomplete.tasks[1].inputs[2].axioms
assert.throws(()=>compile(incomplete),/公理依赖/)
const {rows,axioms}=JSON.parse(readFileSync('dist/generated/verification.json'))
for(const task of [review,rebuild]){
  const row=rows.find(r=>r.level===audit.id&&r.task===task.taskId)
  const [target,candidates]=checkGroups(row,axioms)
  assert.deepEqual(target.dependencies,[])
  assert(candidates.dependencies.includes('Classical.choice'))
  for(const item of task.config.inputs.filter(g=>g.role==='constant')){
    assert.deepEqual(axioms[row.checks.find(k=>k.endsWith('_'+item.id))].toSorted(),item.axioms.toSorted())
  }
  assert.deepEqual(axioms[row.checks.find(k=>k.endsWith('_0'))],[])
}
const choices=rows.find(r=>r.level==='02-nested'&&r.task==='choose')
assert.deepEqual(checkGroups(choices,axioms).map(g=>g.title),['参考答案','另一种答案'])
console.log('Axiom checks distinguish reachable dependencies from unused terms and well-typed shortcuts.')
