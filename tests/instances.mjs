import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {assess,validate} from '../dist/core/proof.js'
import {lessons,puzzle,reference,targetCase} from './helpers/course.mjs'

const key='15-1',trial=targetCase(key)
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

// Typed numerals must survive printing and stay distinct across domains.
const neg=assess(reference('19-1',1),targetCase('19-1',1))
assert(neg.pass&&neg.code.includes('3 ∣ (4 : Int)'),neg.code)
const wrongDomain=structuredClone(targetCase('19-1',1))
wrongDomain.given[3].type='3 ∣ (4 : Nat) → False'
assert(!assess(reference('19-1',1),wrongDomain).pass)

const both=lessons.find(l=>l.id==='s3-2-factor').tasks[0]
assert(assess(both.config.referenceAnswer,both.cases[0]).pass)
assert(assess(both.config.alternativeAnswer,both.cases[0]).pass)
const switched=structuredClone(both.config.referenceAnswer)
switched.links['p0.0']='s3'
assert(!assess(switched,both.cases[0]).pass)

import {notation} from '../dist/board/notation.js'
const count=notation(targetCase('17-1'))
assert.equal(count.full('Q.Count (12 * 18) 2 = 3'),'v_{2}((12 * 18)) = 3')
assert.equal(count.full('fQ.Count 1 2'),'fQ.Count 1 2')
assert.equal(notation(targetCase('21-3')).full('Q.Residue p q ∧ Q.Residue q p'),'(∃t ∈ ℤ, t² ≡ p (mod q)) ∧ (∃t ∈ ℤ, t² ≡ q (mod p))')

const triangle=targetCase('23-1')
for(const [i,point] of triangle.given.entries()){
  const b=structuredClone(reference('23-1'))
  b.links['p0.0']=b.links['p1.0']='s'+i
  assert.equal(assess(b,triangle).pass,point.term!=='3')
}
const plane=targetCase('27-3')
assert.equal(plane.given[1].type,'Q.Vec')
assert.equal(notation(plane).givenLabel(1,'ℚ²'),'(1,0) : ℚ²')

const radius=notation(targetCase('37-1'))
assert.equal(radius.full('Q.geomValue Q.halfReal = 2'),'1/(1−½) = 2')
assert.equal(radius.full('HasSum (Q.powers Q.halfReal) (Q.geomValue Q.halfReal)'),'∑ (½ⁿ)ₙ = 1/(1−½)')
assert.equal(radius.full('HasSum (Q.powers §0§) (Q.geomValue §1§)'),'∑ (§0§ⁿ)ₙ = 1/(1−§1§)')

const character=notation(targetCase('54-1'))
assert.equal(character.full('Q.charSeq c 5 = 1'),'χ(5) = 1')
const hardy=lessons.find(l=>l.id==='s8-9-hardy').tasks[0]
const gap=structuredClone(hardy.config.referenceAnswer)
const power=gap.nodes.find(n=>n.kind==='probe')
gap.links[power.id+'.0']='s0'
assert.equal(assess(gap,hardy.cases[0]).pass,false)

// Zero is outside both open components. It cannot witness disagreement there.
const islands=lessons.find(l=>l.id==='s6-5-identity').tasks[0]
const outside=structuredClone(islands.config.referenceAnswer)
outside.links['p3.0']='s1'
const missing=assess(outside,islands.cases[0])
assert(!missing.pass)
assert.match(missing.first.msg,/0 ∉ Q.islands/)

// The estimate away from zero heights does not by itself cover all heights.
const zeroCount=lessons.find(l=>l.id==='s8-9-rvm').tasks[2]
const partial=assess(puzzle([],{'t0.0':'s0'}),zeroCount.cases[0])
assert(!partial.pass)
assert.match(partial.first.msg,/Q.goodHeight/)

// Replacing the other occurrence gives a true equality with the wrong orientation.
const weight=lessons.find(l=>l.id==='s9-5-weight').tasks[1]
const reversed=structuredClone(weight.config.referenceAnswer)
reversed.nodes.find(n=>n.kind==='subst').positions=[0]
const mismatch=assess(reversed,weight.cases[0])
assert(!mismatch.pass)
assert.match(mismatch.first.msg,/1 \/ x - 1 \/ Q.realIndex n/)

// One candidate satisfies only the size bound, another only the arithmetic test.
// A different witness cannot reuse the successful candidate's certificate.
const quintic=lessons.find(l=>l.id==='s4-8-radicals').tasks[1]
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
  const b=structuredClone(quintic.config.referenceAnswer)
  const input=kind=>b.nodes.find(n=>n.kind===kind).id+'.0'
  b.links[input('witness')]='s'+i
  b.links[input('probe')]='s'+j
  assert.equal(assess(b,quintic.cases[0]).pass,i===2&&j===2)
}
