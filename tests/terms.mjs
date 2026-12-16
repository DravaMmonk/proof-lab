import {lessons} from './helpers/course.mjs'
import {portDisplay,inputLabel} from '../dist/board/port-display.js'
import assert from 'node:assert/strict'
import {assess} from '../dist/core/proof.js'
import {termIndex} from '../dist/board/term-index.js'
import {pendingFormula} from '../dist/ui/dom.js'

const formula=pendingFormula('?h₁ : ?A₂ → A₂')
assert.equal(formula.replace(/<[^>]+>/g,''),'h₁ : A₂ → A₂')
assert.equal(formula.match(/class="pending-symbol"/g).length,2)
assert.equal(pendingFormula('?₁₂ : ?'),'?₁₂ : ?')
assert.equal(pendingFormula('?'),'?')
assert.equal(pendingFormula('?₁ : ?A₂',true),'?₁ : 待定 A₂')
assert.equal(pendingFormula('P < Q?'),'P &lt; Q?')

const open=(role,type,face='?h₁')=>inputLabel(role,{type,connected:false},face)
assert.equal(open('函数体','?B₁'),'函数体')
assert.equal(open('函数体','A'),'函数体 A')
assert.equal(open('函数','?A₁ → ?B₁','?f₁'),'函数')
assert.equal(open('参数','Nat','?x₁'),'参数 Nat')
assert.equal(open('左证据','P ∧ Q','P ∧ Q'),'P ∧ Q')
assert.equal(open('见证','Nat','n'),'n')
assert.equal(open('假值分支','Bool'),'假值分支')
assert.equal(open('真值分支','Bool'),'真值分支')
assert.equal(open('归纳步骤','∀ n : Nat, P n → P (n + 1)','∀ n : Nat, P n → P (n + 1)'),'归纳步骤')
assert.equal(inputLabel('函数体',{connected:true,type:'A'},'x'),'x')

const levels=lessons.filter(l=>l.features.named)
assert.equal(levels[0].id,'02-01')
let count=0
for(const level of levels)for(const lesson of level.tasks)for(const task of lesson.cases){
  const ref=lesson.config.referenceAnswer
  for(const board of [lesson.start,ref,...Object.keys(ref.links).map(key=>{
    const links={...ref.links};delete links[key];return {...ref,links}
  })]){
    const r=assess(board,task),{rows,names}=termIndex(task,board,r)
    assert.equal(new Set(rows.map(row=>row.term+' : '+row.type)).size,rows.length)
    if(count===0)assert(rows.some(row=>row.term==='A'&&row.type==='Type'&&row.ports.has('t0.0')))
    if(count===1)assert(rows.some(row=>row.term==='x'&&row.local&&row.ports.has('p0.0')))
    assert(rows.length)
    for(const row of rows)assert(row.term&&row.type&&!row.term.includes('undefined'))
    for(const id of Object.keys(r.ports))assert(names[id])
    for(const [key,source] of Object.entries(board.links))if(!key.startsWith('t'))assert.equal(names[key],names[source])
    const faces=portDisplay(r,Object.freeze(names))
    for(const [key,source] of Object.entries(board.links))if(!key.startsWith('t')&&board===ref)assert.equal(faces[key],faces[source],level.id+' '+key)
    for(const [key,v] of Object.entries({...r.values,...r.ports})){
      if(['Nat','Bool','Int','Rat','Prop','Nat → Nat','Q.Body','Q.Shrinks → Q.Body'].includes(v.type))assert.equal(faces[key],names[key])
      if(['P','Q','P x','P 0','P []','Q.Shrinks','Q.FieldLaws','True','False'].includes(v.type))assert.equal(faces[key],v.type)
      if(v.type==='A'&&task.context.includes('(A B : Prop)'))assert.equal(faces[key],'A')
      if(v.type==='A'&&task.context.includes('(A B : Type)'))assert.equal(faces[key],names[key])
    }
    if(level.number==='3-3'&&lesson===level.tasks[0]&&task===lesson.cases[0]&&board===lesson.start){
      assert.deepEqual([faces.s0,faces.s1,faces['p0.0'],faces['p0.1'],faces.p0],['Q','P','P','Q','P ∧ Q'])
      assert.equal(names['p0.0'],'?h₁')
    }
    count++
  }
}
console.log(count,'type lookup checks')
