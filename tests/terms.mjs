import {lessons} from './helpers/course.mjs'
import {parts} from '../dist/core/components.js'
import {portDisplay,portSymbols,socketLabels} from '../dist/board/port-display.js'
import assert from 'node:assert/strict'
import {assess} from '../dist/core/proof.js'
import {termIndex,slotIndex} from '../dist/board/term-index.js'
import {slotFormula} from '../dist/ui/dom.js'

const slots=slotIndex()
assert.equal(slots('?h₁ : ?A₂ → A₂'),'○1 : □1 → A₂')
assert.equal(slots('?₁ : ?B₂ → ?A₂'),'○2 : □2 → □1')
assert.equal(slots('?x₁ = ?f₁ ?h₁'),'○3 = ○4 ○1')
assert.equal(slots('?P₁ ∨ ?P₁'),'◇1 ∨ ◇1')
assert.equal(slotFormula(slots('?₁ : ?A₂'),true),'待定项 2 : 待定类型 1')
assert.equal(slotFormula(slots('P < Q?')),'P &lt; Q?')
assert.match(slotFormula('○12'),/data-compact/)

for(const [kind,def] of Object.entries(parts)){
  const symbols=portSymbols(kind)
  assert.equal(symbols.length,def[3].length+1,kind)
  for(const symbol of symbols)assert(!/[?一-龥]|\b[APQxyfh]\b/u.test(symbol),symbol)
}
assert.deepEqual(portSymbols('bind'),['□1 → □2','□2'])
assert.deepEqual(portSymbols('app'),['□2','□1 → □2','□1'])
assert.deepEqual(portSymbols('pair'),['◇1 ∧ ◇2','◇1','◇2'])
assert.deepEqual(portSymbols('trans'),['○1 = ○3','○1 = ○2','○2 = ○3'])
assert.deepEqual(portSymbols('refl'),['○1 = ○1','○1'])
assert.equal(slotFormula('A₁ → A₂'),'A₁ → A₂')
assert.equal(slotFormula('□1 → □2').match(/<svg /g).length,2)
for(const [shape,role] of [['○','项'],['□','类型'],['◇','命题']]){
  const html=slotFormula(shape+'2')
  assert(html.includes('aria-label="'+role+' 2"')&&html.includes('>2</text>'))
}
const identity=lessons.find(l=>l.id==='02-01').tasks[0]
function labelsFor(links){
  const task=identity.cases[0],board={...identity.start,links},r=assess(board,task)
  const labels=socketLabels(r,termIndex(task,board,r).names)
  return [labels['p0.0'],labels.p0]
}
assert.deepEqual(labelsFor({}),['□2','□1 → □2'])
assert.deepEqual(labelsFor({'t0.0':'p0'}),['A','A → A'])
assert.deepEqual(labelsFor({'t0.0':'p0','p0.0':'l0'}),['x','λ x. x'])

function partial(number,kinds,links){
  const task=lessons.find(l=>l.number===number).tasks[0].cases[0]
  const board={nodes:kinds.map((kind,i)=>({id:'p'+i,kind})),links}
  const report=assess(board,task)
  return socketLabels(report,termIndex(task,board,report).names)
}
const chain=partial('2-4',['app','app'],{'p1.1':'p0'})
assert.deepEqual([chain.p0,chain['p1.1'],chain.p1],['□2','□1','□2'])
assert.equal(partial('3-1',['pair'],{'p0.0':'s0'}).p0,'Q ∧ ◇2')
const trans=partial('5-5',['trans'],{'p0.0':'s0'})
assert.deepEqual([trans['p0.1'],trans.p0],['y = ○3','x = ○3'])

const levels=lessons.filter(l=>l.features.named)
assert.equal(levels[0].id,'02-01')
let count=0
for(const level of levels)for(const lesson of level.tasks)for(const task of lesson.cases){
  const ref=lesson.config.referenceAnswer
  for(const board of [lesson.start,ref,...Object.keys(ref.links).map(key=>{
    const links={...ref.links};delete links[key];return {...ref,links}
  })]){
    const r=assess(board,task),{rows,names,slots}=termIndex(task,board,r)
    assert.equal(new Set(rows.map(row=>row.term+' : '+row.type)).size,rows.length)
    if(count===0)assert(rows.some(row=>row.term==='A'&&row.type==='Type'&&row.ports.has('t0.0')))
    if(count===1)assert(rows.some(row=>row.term==='x'&&row.local&&row.ports.has('p0.0')))
    assert(rows.length)
    for(const row of rows)assert(!slots(row.term+row.type).includes("?"))
    for(const row of rows)assert(row.term&&row.type&&!row.term.includes('undefined'))
    for(const id of Object.keys(r.ports))assert(names[id])
    for(const [key,source] of Object.entries(board.links))if(!key.startsWith('t'))assert.equal(names[key],names[source])
    const faces=portDisplay(r,Object.freeze(names))
    const labels=socketLabels(r,names)
    for(const key of [...board.nodes.map(n=>n.id),...Object.keys(r.ports)]){
      assert(labels[key]&&!labels[key].includes('?'),level.id+' '+key+' '+labels[key])
      if(board.links[key]&&!/[□◇○]/u.test(labels[board.links[key]]))assert.equal(labels[key],labels[board.links[key]])
    }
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
