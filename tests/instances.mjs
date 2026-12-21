import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {assess,validate} from '../dist/core/proof.js'
import {lessons,puzzle,reference,targetCase} from './helpers/course.mjs'

const key='3·1-1',trial=targetCase(key)
const plug=(witness,evidence)=>{
  const b=structuredClone(reference(key))
  b.links['p0.0']='s'+witness
  b.links['p1.0']='s'+evidence
  return assess(b,trial)
}
for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  const result=plug(i,j)
  assert.equal(result.pass,i===2&&j===2)
  assert.equal(result.values.p1.detail,trial.given[j].trial.detail)
}
const forged=puzzle(['probe','succ'],{'p1.0':'s0','p0.0':'p1','t0.0':'p0'})
assert.match(assess(forged,trial).first.msg,/可检验/)
const {axioms}=JSON.parse(readFileSync('dist/generated/verification.json'))
let trials=0
for(const l of lessons)for(const t of l.tasks){
  if(!t.cases.some(c=>c.given.some(g=>g.trial))){
    assert(!validate(puzzle(['probe']),t),l.id)
    continue
  }
  for(const [j,c] of t.cases.entries()){
    const choices=c.given.filter(v=>v.trial)
    assert(choices.length>=2,l.id)
    for(const [i,v] of c.given.entries())if(v.trial){
      trials++
      const key='q_'+l.id.replaceAll('-','_')+'_'+t.taskId+'_'+j+'_trial_s'+i
      assert(Array.isArray(axioms[key]),key)
      const test=puzzle(['probe'],{'p0.0':'s'+i})
      const result=assess(test,c)
      assert(!result.pass&&result.values.p0.detail===v.trial.detail&&!result.values.p0.msg,key)
      assert.equal(result.ir.facts.p0.valid,true,key)
    }
  }
}
console.log(trials,'positive and negative trial certificates checked.')
