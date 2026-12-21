import assert from 'node:assert/strict'
import {lessons,atNumber,puzzle} from './helpers/course.mjs'
import {definitionExamples} from '../dist/core/computation.js'
import {caseValues} from '../dist/ui/case-picker.js'
import {assess,assessTask,validate} from '../dist/core/proof.js'
import {resumeTasks,restoreLevelIds,canEnter,taskKey} from '../dist/course/progress.js'

const totals={construction:0,definition:0,proof:0}
for(const level of lessons)for(const task of level.tasks){
  const {referenceAnswer:board}=task.config
  const label=level.number+' / '+task.taskId
  totals[task.taskKind]++
  const report=assessTask(board,task)
  assert(report.pass,label)
  assert(!assessTask(task.start,task).pass,label)
  for(const goal of task.cases[0].goals.keys()){
    const open=structuredClone(board)
    delete open.links['t'+goal+'.0']
    assert(!assessTask(open,task).pass,label)
  }
  if(task.taskKind==='proof'){
    assert(!report.examples&&!report.ir.behavior,label)
    assert(report.ir.verification.local,label)
  }else{
    assert.equal(report.examples.length,task.cases.length,label)
    if(task.taskKind==='definition'){
      const previews=definitionExamples(task.config.behavior)
      assert(new Set(previews.map(row=>row.input)).size>1,label)
      for(const [result] of report.examples){
        assert(result.checks.length,label)
        assert.deepEqual(result.calls,previews,label)
      }
    }else{
      assert(report.examples.length>=2,label)
      const previews=new Set()
      for(const c of task.cases){
        const values=caseValues(c)
        assert(values.every(v=>v&&!v.includes('undefined')),label)
        previews.add(values.join(' → '))
        const selected=assessTask(board,task,c)
        assert(selected.pass,label)
        assert.deepEqual(selected.ir,assess(board,c).ir,label)
        assert.deepEqual(selected.examples,report.examples,label)
      }
      assert.equal(previews.size,task.cases.length,label)
    }
  }
}
console.log('Player grading and missing outputs checked for every task',totals)

// A numeric regression must fail even when the selected case still passes.
for(const level of lessons)for(const task of level.tasks){
  const last=task.cases.at(-1)
  if(!last.sample)continue
  for(const i of last.goals.keys()){
    const broken=structuredClone(task)
    broken.cases.at(-1).sample.expected[i]++
    const report=assessTask(task.config.referenceAnswer,broken,broken.cases[0])
    assert(!assessTask(task.config.referenceAnswer,broken,broken.cases.at(-1)).pass)
    assert(!report.pass)
    assert.equal(report.first.id,'t'+i)
    assert.match(report.first.msg,/案例未通过/)
  }
}
const option=atNumber('8-1')
const [pack,wrap,nonempty]=option.tasks
const empty=puzzle([],{'t0.0':'s2'})
const alwaysEmpty=puzzle(['bind'],{'p0.0':'s1','t0.0':'p0'})
for(const [task,board] of [[pack,empty],[wrap,alwaysEmpty]]){
  assert(validate(board,task))
  assert(assess(board,{...task.cases[0],behavior:null}).pass)
  assert(!assessTask(board,task).pass)
}
assert.deepEqual(caseValues(pack.cases[3]),['0','some 0'])
assert.deepEqual(caseValues(atNumber('2-2').tasks[1].cases[2]),['从 8 减去 3','5，中间函数(2) = 6'])
const packed=assessTask(pack.config.referenceAnswer,pack)
assert.deepEqual(packed.examples.map(rows=>rows[0].output),['some a','some d','some 85','some 0','some true','some "Hello"'])
// Eta reduction and beta expansion must not change acceptance.
const direct=puzzle([],{'t0.0':'s0'})
assert(assessTask(direct,wrap).pass)
const indirect=puzzle(['bind','app'],{'p0.0':'l0','p1.0':'p0','p1.1':'s0','t0.0':'p1'})
assert(assessTask(indirect,wrap).pass)
for(const task of [pack,wrap,nonempty]){
  const cases=[task.cases[0],{...task.cases[0],goals:['False']}]
  const r=assessTask(task.config.referenceAnswer,{...task,cases})
  if(task===nonempty)assert(r.pass)
  else{
    assert(!r.pass)
    assert.match(r.first.msg,/第 2 个案例/)
    assert.equal(r.first.id,'t0')
  }
}
const [fare,price,flip,choice]=['8-2','8-3'].flatMap(n=>atNumber(n).tasks)
assert.deepEqual([fare,price,flip,choice].map(t=>t.config.formerLevel??t.id),['07-fare','07-price','07-select','07-bool'])
assert.deepEqual(fare.cases.map(caseValues),[['普通配送（false）','2'],['加急配送（true）','7']])
assert.deepEqual(assessTask(fare.config.referenceAnswer,fare).examples.map(([r])=>r.output),['2','7'])
assert(assess(direct,fare.cases[0]).pass)
assert(!assessTask(direct,fare).pass)
assert(!assessTask(puzzle(['choose'],{'p0.0':'s1','p0.1':'s0','t0.0':'p0'}),price).pass)
assert.deepEqual(definitionExamples('price').map(r=>r.output),['2','7'])
const constantTrue=puzzle(['bind'],{'p0.0':'s1','t0.0':'p0'})
assert.match(assessTask(constantTrue,flip).first.msg,/true.*false.*true/)
const task=atNumber('2-1').tasks[0]
const sameType={...task.cases[0],context:'(A : Type)',goals:['A'],given:[{term:'f',type:'A → A'},{term:'a',type:'A'}]}
assert(!assess(puzzle([],{'t0.0':'s1'}),sameType).pass)
assert(assess(task.config.referenceAnswer,sameType).pass)

// Previously completed Option players retain access, without credit for new tasks.
const next=lessons.indexOf(atNumber('8-2'))
const old={done:lessons[next].ancestors.map(i=>lessons[i].id),grants:[],taskDone:option.ancestors.flatMap(i=>lessons[i].tasks.map(t=>taskKey(lessons[i],t))).concat('07-option')}
for(let pass=0;pass<2;pass++){
  restoreLevelIds(old,lessons)
  resumeTasks(old,lessons)
  assert(canEnter(old,lessons,next))
  assert(!old.taskDone.includes(taskKey(option,wrap)))
  old.done=old.done.map(i=>lessons[i].id)
}

// Old chapter progress keeps access without granting the new exercises.
const legacy={done:[...lessons[next].ancestors.map(i=>lessons[i].id),'07-bool'],grants:[]}
restoreLevelIds(legacy,lessons)
assert(canEnter(legacy,lessons,lessons.indexOf(atNumber('8-3'))))
assert(!canEnter(legacy,lessons,lessons.indexOf(atNumber('8-4'))))
assert(!legacy.taskDone.includes('07-fare')&&!legacy.taskDone.includes('07-price'))

// At the visible type A → A both orders type-check. Only one computes g ∘ f.
{
  const t=atNumber('2-8').tasks[0]
  const reversed=structuredClone(t.config.referenceAnswer)
  for(const k in reversed.links){
    if(reversed.links[k]==='s0')reversed.links[k]='s1'
    else if(reversed.links[k]==='s1')reversed.links[k]='s0'
  }
  assert(assess(reversed,{...t.cases[0],behavior:null}).pass)
  assert(!assess(reversed,t.cases[0]).pass)
}
