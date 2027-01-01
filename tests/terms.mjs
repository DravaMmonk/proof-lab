import {portState} from '../dist/board/port-state.js'
import {notation,compact} from '../dist/board/notation.js'
import {lessons} from './helpers/course.mjs'
import {ops} from '../dist/core/workshop/operators.js'
import {parts} from '../dist/core/components.js'
import {portSymbols,inputLabel,portDetail,socketLabels,pendingTerm} from '../dist/board/port-display.js'
import assert from 'node:assert/strict'
import {assess,displayType} from '../dist/core/proof.js'
import {termIndex,slotIndex} from '../dist/board/term-index.js'
import {portRun} from '../dist/board/port-glyphs.js'
import {slotFormula} from '../dist/ui/dom.js'

for(const [type,expected] of [
  ['True','⊤'],['False → P','⊥ → P'],['P → False','¬P'],['(P → False) → False','¬¬P'],
  ['P ∨ Q → False','¬(P ∨ Q)'],['(P → Q) → False','¬(P → Q)'],['P → Q → False','P → ¬Q'],
  ['∀ x : A, P x → False','∀ x : A, ¬P x'],['(∃ x : A, P x) → False','¬(∃ x : A, P x)'],
  ['true = false → False','¬(true = false)'],['True.intro','True.intro'],['False.elim h','False.elim h']
])assert.equal(displayType(type),expected)
assert.equal(parts.absurd[0],'爆炸定理')

const run=portRun('∀x → P x → R')
assert.equal(run.match(/<svg /g).length,1)
assert.equal(run.match(/<path /g).length,7)
assert.match(run,/∀x → P x → R<svg aria-hidden="true"/)
assert.match(portRun('x < y'),/x &lt; y/)
assert.equal(portRun('自然数'),'自然数')

const slots=slotIndex()
assert.equal(slots('?h₁ : ?A₂ → A₂'),'○1 : □1 → A₂')
assert.equal(slots('?₁ : ?B₂ → ?A₂'),'○2 : □2 → □1')
assert.equal(slots('?x₁ = ?f₁ ?h₁'),'○3 = ◎4 ○1')
assert.equal(slots('?f₂ ?x₁ = ?f₁ ?x₂'),'◎5 ○3 = ◎4 ○6')
assert.equal(slotIndex()('?f₁ ?x₁ = ?f₂ ?x₂'),'◎1 ○2 = ◎3 ○4')
assert.equal(slots('?P₁ ∨ ?P₁'),'◇1 ∨ ◇1')
assert.equal(slotFormula(slots('?₁ : ?A₂'),true),'待定项 2 : 待定类型 1')
assert.equal(slotFormula(slots('P < Q?')),'P &lt; Q?')
assert.match(slotFormula('□12'),/data-compact/)

for(const [kind,def] of Object.entries(parts)){
  const symbols=portSymbols(kind)
  assert.equal(symbols.length,def[3].length+1,kind)
  for(const symbol of symbols){
    if(ops[kind])assert(symbol&&!/\?|undefined|q_lab_|\$\d/.test(symbol),symbol)
    else assert(!/[?一-龥a-zA-Z]/u.test(symbol.replace(/Bool|false|true|(?:S|max|递归|迭代)\(/g,'')),symbol)
  }
}
assert.deepEqual(portSymbols('bind'),['□1 → □2','□2'])
assert.deepEqual(portSymbols('app'),['□2','□1 → □2','□1'])
assert.deepEqual(portSymbols('pair'),['◇1 ∧ ◇2','◇1','◇2'])
assert.deepEqual(portSymbols('trans'),['○1 = ○3','○1 = ○2','○2 = ○3'])
assert.deepEqual(portSymbols('congr'),['◎3 ○1 = ◎3 ○2','◎3 : □1 → □2','○1 = ○2'])
assert.deepEqual(portSymbols('refl'),['○1 = ○1','○1'])
function reflexivityLabels(links){
  const task=lessons.find(l=>l.id==='04-03').cases[0]
  const report=assess({nodes:[{id:'p0',kind:'bind'},{id:'p1',kind:'refl'}],links:{'t0.0':'p0',...links}},task)
  const labels=socketLabels(report)
  return [inputLabel(report,'p1.0',labels['p1.0']),labels.p1]
}
assert.deepEqual(reflexivityLabels({}),['○1','○1 = ○1'])
assert.deepEqual(reflexivityLabels({'p1.0':'l0'}),['x : Nat','x = x'])
assert.deepEqual(reflexivityLabels({'p0.0':'p1'}),['x : Nat','x = x'])
assert.equal(slotFormula('A₁ → A₂'),'A₁ → A₂')
assert.equal(slotFormula('□1 → □2').match(/<svg /g).length,2)
for(const [shape,role] of [['□','类型'],['◇','命题'],['○','项'],['◎','函数']]){
  const html=slotFormula(shape+'2')
  assert(html.includes('aria-label="'+role+' 2"')&&html.includes('>2</text>'))
}
const identity=lessons.find(l=>l.id==='02-01').tasks[0]
function labelsFor(links){
  const task=identity.cases[0],board={...identity.start,links},r=assess(board,task)
  const labels=socketLabels(r)
  return [labels['p0.0'],labels.p0]
}
assert.deepEqual(labelsFor({}),['□2','□1 → □2'])
assert.deepEqual(labelsFor({'t0.0':'p0'}),['A','A → A'])
assert.deepEqual(labelsFor({'t0.0':'p0','p0.0':'l0'}),['A','A → A'])

function partial(number,kinds,links,index=0){
  const task=lessons.find(l=>l.number===number).tasks[index].cases[0]
  const board={nodes:kinds.map((kind,i)=>({id:'p'+i,kind})),links}
  const report=assess(board,task)
  return socketLabels(report)
}
const applied=partial('2-1',['app'],{'p0.0':'s0','p0.1':'s1'})
assert.deepEqual([applied['p0.0'],applied['p0.1'],applied.p0],['A → B','A','B'])
assert.equal(partial('2-1',['app'],{'p0.1':'s1'})['p0.0'],'A → □2')
assert.equal(partial('2-1',['app'],{'p0.0':'s0'}).p0,'B')
const wrong={nodes:[{id:'p0',kind:'app'}],links:{'p0.0':'s0','p0.1':'s0'}}
const example=lessons.find(l=>l.number==='2-1').tasks[0].cases[0]
const {expected}=portState(wrong,example)
assert.equal(socketLabels(expected)['p0.1'],'A')
const chain=partial('2-8',['app','app'],{'p1.1':'p0'})
assert.deepEqual([chain.p0,chain['p1.1'],chain.p1],['□2','□1','□2'])
assert.equal(partial('3-1',['pair'],{'p0.0':'s0'}).p0,'Q ∧ ◇2')
const trans=partial('5-5',['trans'],{'p0.0':'s0'})
assert.deepEqual([trans['p0.1'],trans.p0],['y = ○3','x = ○3'])

const apps={nodes:[{id:'p0',kind:'app'},{id:'p1',kind:'app'}],links:{}}
const task=identity.cases[0]
const index=termIndex(task,apps,assess(apps,task))
assert.deepEqual(['p0.0','p1.0','t0.0'].map(id=>index.slots(index.names[id])),['◎3','◎5','◎7'])

const predicateTask={...task,goals:['A → Prop']}
const predicateIndex=termIndex(predicateTask,apps,assess(apps,predicateTask))
assert.equal(predicateIndex.slots(predicateIndex.names['t0.0']),'◎7')

const assumptionTask=lessons.find(l=>l.id==='04-none').tasks[0]
const assumption=assess(assumptionTask.config.referenceAnswer,assumptionTask.cases[0])
assert.equal(inputLabel(assumption,'p3.1',socketLabels(assumption)['p3.1']),'P x')
assert.equal(inputLabel(assumption,'p3.1','P y'),'P y')

const carry=lessons.find(l=>l.id==='04-carry').cases[0]
for(const links of [{},{'t0.0':'p0'},{'p0.0':'s0'},{'p0.0':'s0','t0.0':'p0'}]){
  const report=assess({nodes:[{id:'p0',kind:'unpack'}],links},carry)
  const view=notation(carry,report)
  const labels=socketLabels(report,view.full)
  const name=links['p0.0']?'x':'○1'
  const predicate=links['p0.0']?'P x':'◎3 ○1'
  assert.equal(compact(labels['p0.0']),'∃'+name+' → '+predicate)
  const nested=links['p0.0']?'(∃y → Q y)':'(∃x → Q x)'
  const conclusion=links['t0.0']?nested:'◇2'
  assert.equal(compact(labels.p0),links['t0.0']?'∃x → Q x':'◇2')
  assert.equal(compact(labels['p0.1']),'∀'+name+' → '+predicate+' → '+conclusion)
  if(links['t0.0']&&!links['p0.0']){
    const port=report.ports['p0.1']
    const tip=portDetail(null,port.type,port,view.full,slotIndex(),labels['p0.1'])
    assert.equal(compact(tip.text),'○ : ∀○1 → ◎3 ○1 → (∃x → Q x)')
  }
}
assert.equal(partial('4-5',['unpack'],{'t0.0':'p0'})['p0.1'],'∀○1 → ◎3 ○1 → R')

function referenceLabels(id,index=0){
  const lesson=lessons.find(l=>l.id===id).tasks[index],task=lesson.cases[0]
  const r=assess(lesson.config.referenceAnswer,task)
  const view=notation(task,r)
  return socketLabels(r,view.full,view.visible)
}
// A local instance uses a, while the same quantified statement keeps x on both ends.
const reflexive=referenceLabels('04-03')
assert.equal(reflexive['p1.0'],'a = a')
assert.equal(reflexive.p1,'∀ x : Nat, x = x')
const none=referenceLabels('04-none',1)
assert.equal(none['p1.0'],none.l0)
assert.equal(none['p1.1'],none.s0)
assert.equal(none.l0,'∃ x : A, P x')
assert.equal(none.s0,'∀ x : A, ¬P x')
const carried=referenceLabels('04-carry')
assert.equal(carried.p1,carried['p0.1'])
assert.equal(carried.l2,'P a')
assert.equal(carried['p3.1'],'Q a')
const induct=referenceLabels('07-induct')
assert.equal(induct.p0,'∀ x : Nat, P x')
assert.equal(induct['p0.1'],'∀ x : Nat, P x → P (Nat.succ x)')
const strong=referenceLabels('s2-6-strong',1)
assert.equal(strong['p0.0'],'∀ x : Nat, (∀ y : Nat, y < x → P y) → P x')
const congrTask=lessons.find(l=>l.id==='05-chain').cases[0]
function congrLabels(links){
  const r=assess({nodes:[{id:'p0',kind:'congr'}],links},congrTask)
  const view=notation(congrTask,r),labels=socketLabels(r,view.full)
  const face=inputLabel(r,'p0.0',labels['p0.0'],view.full)
  const port=r.ports['p0.0']
  const detail=portDetail(r.values[links['p0.0']],port.type,port,view.full,slotIndex(),face)
  assert.equal(detail.text,face)
  const visible=socketLabels(r,view.full,view.visible)
  assert.equal(inputLabel(r,'p0.0',visible['p0.0'],view.full),face)
  return [face,labels.p0]
}
assert.deepEqual(congrLabels({}),['◎3 : □1 → □2','◎3 ○1 = ◎3 ○2'])
assert.deepEqual(congrLabels({'p0.1':'s1'}),['◎3 : A → □2','◎3 a = ◎3 b'])
assert.deepEqual(congrLabels({'p0.0':'s0'}),['f : A → B','f ○1 = f ○2'])
assert.deepEqual(congrLabels({'t0.0':'p0'}),['f : A → B','f a = f c'])

const order=lessons.find(l=>l.id==='04-03').tasks[1]
const proof=assess(order.config.referenceAnswer,order.cases[0])
const notationForOrder=notation(order.cases[0],proof)
assert.equal(compact(notationForOrder.full(proof.values.s0.type)),'∀x → ∀y → R x y')
assert.equal(compact(notationForOrder.full(proof.values.p0.type)),'∀x → ∀y → R y x')
assert.equal(notationForOrder.full(proof.locals.l0.name),'a')
assert.equal(notationForOrder.full(proof.locals.l1.name),'b')
assert.equal(notationForOrder.full('∀ y : A, P x'),'∀ x : A, P a')
assert.equal(notationForOrder.full('P x₂'),'P b')
const withGiven=notation({...order.cases[0],given:[{term:'a',type:'A'}]},proof)
assert.equal(withGiven.full('R x x₂'),'R b c')
assert.equal(withGiven.full('(∀ y : A, P y) → (∃ z : A, Q z)'),'(∀ x : A, P x) → (∃ x : A, Q x)')
assert.match(proof.code,/fun \(x : A\) => fun \(x₂ : A\) => h x₂ x$/)
const detail=(v,type,port)=>portDetail(v,type,port,notationForOrder.full,slotIndex()).text
assert.equal(detail(proof.values.l1,'A'),'b : A')
assert.equal(detail(proof.values.s0,proof.values.s0.type),'h₁ : ∀ x : A, ∀ y : A, R x y')
assert.equal(detail(null,'Nat'),'○ : Nat')
assert.equal(portDetail(null,'Nat',{name:'?x₁'},w=>w,slotIndex(),'○1 : Nat').text,'○1 : Nat')
const iteration=portSymbols('iterate')[0]
assert.equal(pendingTerm(iteration,'Nat → ?A₁'),'迭代(○1, ◎2)')
assert.equal(portDetail(null,'Nat → ?A₁',null,w=>w,slotIndex(),iteration).text,iteration)
assert.equal(detail(null,'A',{name:'x₂',connected:false}),'b : A')
assert.equal(detail({term:'hn'},'P → False'),'hn : ¬P ≡ P → ⊥')
const witnesses=notation(lessons.find(l=>l.id==='04-02').cases[0])
assert.equal(witnesses.full('P m ∧ P n'),'P a ∧ P b')
assert.equal(compact(witnesses.full('∃ n : Nat, P n')),'∃x → P x')
assert.equal(compact('¬(∃ x : A, P x)'),'¬(∃x → P x)')
assert.deepEqual(portSymbols('witness'),['∃○2 → ◎3 ○2','○1','◎3 ○1'])
assert.match(slotFormula('◎3 x'),/<circle.*<\/svg> x/)
assert.equal(slotFormula('◎3 x',true),'待定函数 3 x')
assert.equal(slotFormula('P x ∧ R x y'),'P(x) ∧ R(x, y)')
assert.equal(slotFormula('P ?'),'P ?')
assert.equal(slotFormula('○ : □1 → □2',true),'待定项 : 待定类型 1 → 待定类型 2')
assert.equal(slotFormula(portSymbols('induction')[2],true),'待定函数 3 作用于 待定项 1 → 待定函数 3 S(待定项 1)')
assert.doesNotMatch(slotFormula(portSymbols('induction')[2]),/○/)
const existential=lessons.find(l=>l.id==='04-02').cases[0]
function witnessInputs(links){
  const report=assess({nodes:[{id:'p0',kind:'witness'}],links},existential)
  const labels=socketLabels(report,witnesses.full)
  return ['p0.0','p0.1'].map(key=>inputLabel(report,key,labels[key],witnesses.full))
}
assert.deepEqual(witnessInputs({}),['○1','◎3 ○1'])
const application=slotFormula('◎3 ○1')
assert.equal(application.match(/<svg /g).length,1)
assert.equal(application.match(/<path /g).length,2)
assert.equal(application.match(/<circle /g).length,1)
for(const chain of ['○1 ○2','◎1 ◎2','◎1 ○2 ○3']){
  const icon=slotFormula(chain)
  assert.doesNotMatch(icon,/NaN|undefined/)
  assert.equal(icon.match(/<circle /g).length,chain.endsWith('◎2')?2:1)
}
assert.match(application,/data-slot="3".*data-slot="1"/)
assert.equal(slotFormula(portSymbols('witness')[2]),application)
assert.equal(slotFormula(portSymbols('congr')[0]).split(' = ')[0],application)
assert.equal(slotFormula('○3 = ○1').match(/<svg /g).length,2)
assert.equal(slotFormula(portSymbols('congr')[1],true),'待定函数 3 : 待定类型 1 → 待定类型 2')
assert.equal(slotFormula('◎3 ○1',true),'待定函数 3 作用于 待定项 1')
assert.equal(slotFormula('◎3 a').match(/<circle/g).length,2)
assert.deepEqual(witnessInputs({'p0.0':'s0'}),['a : Nat','◎3 a'])
assert.deepEqual(witnessInputs({'t0.0':'p0'}),['○1 : Nat','P ○1'])
assert.deepEqual(witnessInputs({'t0.0':'p0','p0.0':'s0'}),['a : Nat','P a'])
assert.deepEqual(witnessInputs({'t0.0':'p0','p0.1':'s2'}),['b : Nat','P b'])
const objects=notation(lessons.find(l=>l.id==='05-congr').cases[0])
const universal=lessons.find(l=>l.id==='04-01').cases[0]
const applyAll=assess({...wrong,links:{'p0.0':'s0'}},universal)
assert.equal(inputLabel(applyAll,'p0.1',applyAll.ports['p0.1'].type),'○1 : Nat')
assert.equal(inputLabel(expected,'p0.1','A'),'A')
assert.equal(inputLabel(expected,'t0.0','B'),'B')
assert.equal(inputLabel(proof,'p2.1','A',notationForOrder.full),'a : A')
assert.equal(inputLabel(proof,'p3.1','A',notationForOrder.full),'b : A')
// The argument can be wired first, before application becomes specialization.
const pending=structuredClone(order.config.referenceAnswer)
delete pending.links['p2.0']
for(const [source,label] of [['l0','a : A'],['l1','b : A']]){
  pending.links['p2.1']=source
  const r=assess(pending,order.cases[0]),view=notation(order.cases[0],r)
  assert.notEqual(r.values.p2.rule,'代入特例')
  const face=socketLabels(r,view.full)['p2.1']
  assert.equal(inputLabel(r,'p2.1',face,view.full),label)
  assert.equal(inputLabel(r,'p2.1','B',view.full),'B')
}
assert.equal(notation(example).givenLabel(1,'A'),'a : A')
for(const [id,label] of [['05-congr','f : A → B'],['05-chain','f : A → B'],['06-embed','g : B → A'],['09-final','k : B → C']]){
  const task=lessons.find(l=>l.id===id).cases[0]
  assert.equal(notation(task).givenLabel(0,task.given[0].type),label)
}
assert.equal(notation({context:'',given:[{term:'f',type:'A → B'}],goals:['foo x = foo y']}).givenLabel(0,'A → B'),'A → B')
const special=notation(universal)
assert.equal(special.givenLabel(1,'Nat'),'a : Nat')
assert.equal(special.givenLabel(2,'Nat'),'b : Nat')
for(const [src,name] of [['s1','a'],['s2','b']]){
  const result=assess({...wrong,links:{'p0.0':'s0','p0.1':src}},universal)
  assert.equal(inputLabel(result,'p0.1','Nat',special.full),name+' : Nat')
  assert.equal(special.full(result.values.p0.type),'P '+name)
}
assert.equal(objects.full('f x = f y'),'f a = f b')
assert.equal(objects.full('(∀ x : A, P x) → P x'),'(∀ x : A, P x) → P a')

const levels=lessons.filter(l=>l.features.named)
assert.equal(levels[0].id,'01-04')
let count=0
for(const level of levels)for(const lesson of level.tasks)for(const task of lesson.cases){
  const ref=lesson.config.referenceAnswer
  for(const board of [lesson.start,ref,...Object.keys(ref.links).map(key=>{
    const links={...ref.links};delete links[key];return {...ref,links}
  })]){
    const r=assess(board,task),{rows,names,slots}=termIndex(task,board,r)
    assert.equal(new Set(rows.map(row=>row.term+' : '+row.type)).size,rows.length)
    if(lesson===identity&&task===identity.cases[0]&&board===lesson.start)assert(rows.some(row=>row.term==='A'&&row.type==='Type'&&row.ports.has('t0.0')))
    if(lesson===identity&&task===identity.cases[0]&&board===ref)assert(rows.some(row=>row.term==='x'&&row.local&&row.ports.has('p0.0')))
    assert(rows.length)
    for(const row of rows)assert(!slots(row.term+row.type).includes("?"))
    for(const row of rows)assert(row.term&&row.type&&!row.term.includes('undefined'))
    for(const id of Object.keys(r.ports))assert(names[id])
    for(const [key,source] of Object.entries(board.links))if(!key.startsWith('t'))assert.equal(names[key],names[source])
    const view=notation(task,r)
    if(board===ref){
      const faces=socketLabels(r,view.full,view.visible,names)
      for(const label of Object.values(faces))assert.doesNotMatch(label,/\bq_s2_/)
      for(const [key,src] of Object.entries(board.links)){
        if(key.startsWith('t'))continue
        const given=src.startsWith('s')
        if(!given&&!/[∀∃]/.test(faces[src]))continue
        const source=given?view.givenLabel(Number(src.slice(1)),faces[src]):faces[src]
        assert.equal(faces[key],source,level.id+' '+key)
      }
    }
    const rendered=socketLabels(r,view.full)
    for(const label of Object.values(rendered))assert.doesNotMatch(compact(label),/[∀∃] \S+ :/)
    const labels=socketLabels(r,undefined,view.visible)
    for(const [key,v] of Object.entries({...r.values,...r.ports})){
      assert(labels[key],level.id+' '+key)
      assert(!labels[key].includes('?'),level.id+' '+key+' '+labels[key])
      if(board===ref&&!v.type.includes('?')){
        const type=displayType(v.type)
        const src=board.links[key]||key
        const named=view.visible.has(src)&&(key.includes('.')||key.startsWith('p')||r.locals[key]?.role==='parameter')
        assert.equal(labels[key],named?r.values[src].term+' : '+type:type,level.id+' '+key)
      }
    }
    if(level.number==='3-3'&&lesson===level.tasks[0]&&task===lesson.cases[0]&&board===lesson.start){
      assert.deepEqual([labels.s0,labels.s1,labels['p0.0'],labels['p0.1'],labels.p0],['R','Q','P','Q ∧ R','P ∧ Q ∧ R'])
      assert.equal(names['p0.0'],'?h₁')
    }
    count++
  }
}
console.log(count,'type lookup checks')

const branches=referenceLabels('07-select',1)
assert.equal(branches['p0.0'],'a : A')
assert.equal(branches['p0.1'],'b : A')
const recursive=referenceLabels('07-rec')
assert.equal(recursive['p0.0'],'a : A')
assert.equal(recursive['p0.1'],'step : Nat → A → A')
assert.equal(referenceLabels('04-01').p0,'P b')

// Only the authored display policy changes. Both boards check identically.
{
  const task={context:'(A : Type)',given:[{term:'f',type:'A → A'}],goals:['A → A'],goalTerms:['g'],showTerms:true}
  const board={nodes:['bind','app','app'].map((kind,i)=>({id:'p'+i,kind})),links:{'t0.0':'p0','p0.0':'p1','p1.0':'s0','p1.1':'p2','p2.0':'s0','p2.1':'l0'}}
  const render=c=>{
    const report=assess(board,c),view=notation(c,report)
    const labels=socketLabels(report,view.full,view.visible)
    return [view.givenLabel(0,labels.s0),view.goalLabel(0),labels.p2,labels['p1.1']]
  }
  assert.deepEqual(render(task),['f : A → A','g : A → A','f x : A','f x : A'])
  assert.deepEqual(render({...task,showTerms:false}),['A → A','A → A','A','A'])
  assert.equal(notation(lessons.find(l=>l.id==='05-refl').tasks[2].cases[0]).goalLabel(0),'f a = f a')
}

// Both inputs can have the same value, so identify them by role, not by number.
{
  const [compute,prove]=lessons.find(l=>l.id==='s2-2-machine').tasks
  for(const c of compute.cases){
    const [a,n]=c.given
    assert.deepEqual([a.label,n.label],['底数 a','指数 n'])
    assert.equal(c.sample.label,'底数 a = '+a.term+'，指数 n = '+n.term)
    assert.equal(notation(c).goalLabel(0),a.term+' ^ '+n.term+' + 1 : Nat')
  }
  const view=notation(prove.cases[0])
  assert.equal(view.givenLabel(1,'Nat'),'n : Nat')
  assert.equal(view.goalLabel(0),'a ^ n + 1 = 1 + a ^ n')
}

// Exercises in the same level can switch from evidence to a concrete witness.
for(const [id,step,i,expected] of [
  ['01-04',0,0,'f : A → B'],['05-refl',2,1,'f : A → B'],
  ['07-option',0,1,'Option.some : A → Option A'],
  ['s2-2-addEq',0,2,'a + c : A'],['s2-2-mulEq',0,2,'a * c : A'],
  ['s2-2-frame',0,2,'(a + b) * (c + d) : Nat'],
  ['s2-5-dense',0,0,'a < b'],['s2-5-dense',1,1,'mid a b : Rat'],
  ['s2-6-fix',0,1,'Q.bitsBody : Q.Shrinks → Q.Body'],
  ['s2-6-fix',1,0,'bits : Nat → Nat'],['s2-6-sqrt',1,0,'q.den : Nat']
]){
  const c=lessons.find(l=>l.id===id).tasks[step].cases[0],view=notation(c)
  assert.equal(view.givenLabel(i,view.full(displayType(c.given[i].type))),expected,id)
}

// The board renders the same canonical proof with mathematical notation.
assert.equal(slotFormula('∀ x : Nat, P (Nat.succ x)'),'∀x ∈ ℕ, P(S(x))')
assert.equal(slotFormula('Nat.pred (Nat.succ a) = f (g a)'),'max(S(a)−1,0) = f(g(a))')
assert.equal(slotFormula('q_07_rec_iterate_0_0 _ 1 (Function.comp Nat.succ Nat.succ) 3'),'iterate 1 (S ∘ S) 3')
assert.equal(slotFormula('R x y → P x'),'R(x, y) ⇒ P(x)')
assert.equal(slotFormula('Int → Rat'),'ℤ → ℚ')

// Desktop outlines must cover every character in a mixed formula.
assert.match(portRun('∀∃∄∧∨¬→↔↦⇒⇔⊢⊨⊥⊤≡≠≤≥∈∉ℕℤℚℝℂ𝔹'),/<svg /)
assert.match(portRun('a / b'),/<svg /)
assert.equal(slotFormula('Nat.pred ○1 = b 或 Nat.pred a = ○1',true),'max(待定项 1−1,0) = b 或 max(a−1,0) = 待定项 1')
assert.equal(slotFormula('○1 / 2 = x ^ 2 或 a / 2 = ○1 ^ 2',true),'待定项 1 / 2 = x² 或 a / 2 = 待定项 1²')
assert.equal(slotFormula('P ∧ Q 或 A → B'),'P ∧ Q 或 A → B')
