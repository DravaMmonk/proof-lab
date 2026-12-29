import test from 'node:test'
import assert from 'node:assert/strict'
import {route} from '../tools/course/route.mjs'
import {course} from '../dist/course/lessons.js'
import {assessTask} from '../dist/core/proof.js'
import {casePicker,caseCount} from '../dist/ui/case-picker.js'
import {readings} from '../dist/ui/experiment.js'
import {matchingPorts,portState} from '../dist/board/port-state.js'
import {readArchive,writePlayer,loadPlayer} from '../dist/course/profiles.js'

const tasks=course(route()).lessons.flatMap(level=>level.tasks)
const task=(id,behavior)=>tasks.find(t=>t.id===id&&(!behavior||t.config.behavior===behavior))

test('all case columns have live readings on every card, independent of answer visibility',()=>{
  for(const t of tasks){
    const c=t.cases[0]
    for(const board of [t.start,t.config.referenceAnswer]){
      const report=assessTask(board,t)
      const samples=readings(t,report)
      if(t.taskKind==='proof'){
        assert.deepEqual(samples,[])
        continue
      }
      const count=caseCount(t,c,report)
      assert.equal(samples.length,c.workshop||t.taskKind==='definition'?count:1,t.id)
      const normal=casePicker(t,c,0,report,report.pass)
      const hard=casePicker(t,c,0,report,report.pass,true)
      for(const html of [normal,hard]){
        assert.match(html,/aria-label="案例"/)
        assert.doesNotMatch(html,/case-note|undefined|NaN/)
        assert.equal(html.split('aria-label="查看案例 ').length-1,count,t.id)
      }
      assert.match(normal,/result-row/)
      assert.doesNotMatch(hard,/result-row|预期/)
      for(const [i,{current}] of samples.entries()){
        for(const id of [...Object.keys(report.ir.facts),...c.goals.map((_,j)=>'t'+j)]){
          assert.equal(typeof current.get(id),'string',t.id+' '+id)
        }
        if(report.pass&&report.results[0].calls)
          assert.equal(current.get('t0'),report.results[0].calls[i].output,t.id)
      }
    }
  }
})

test('local inputs and intermediate gates follow each call, even in unfinished functions',()=>{
  const t=task('02-03','compose')
  const open=readings(t,assessTask(t.start,t))
  assert.deepEqual(open.map(s=>s.current.get('l0')),['0','2','5'])
  assert(open.every(s=>s.current.get('t0')==='—'))
  const report=assessTask(t.config.referenceAnswer,t)
  const {current}=readings(t,report)[1]
  assert.deepEqual(['l2','p0','p1','p2','t0'].map(id=>current.get(id)),['2','3','6','6','6'])
})

test('wrong but well-typed circuits display their own results without leaking expected answers',()=>{
  const t=task('07-fare','fare')
  const board=structuredClone(t.config.referenceAnswer)
  const gate=board.nodes.find(n=>n.kind==='choose').id
  board.links[gate+'.1']=board.links[gate+'.0']
  const c=t.cases[1],report=assessTask(board,t,c)
  assert(!report.pass)
  assert.equal(readings(t,report)[0].current.get('t0'),'2')
  assert.match(casePicker(t,c,1,report,false),/>7</)
  assert.doesNotMatch(casePicker(t,c,1,report,false,true),/>7</)
})

test('hard mode accepts the same connections and grades the same circuit without type hints',()=>{
  const t=task('01-01'),c=t.cases[0],sinks=['t0.0','t2.0']
  assert.deepEqual(matchingPorts(t.start,c,'s0',sinks),[])
  assert.deepEqual(matchingPorts(t.start,c,'s0',sinks,true),sinks)
  const board={...t.start,links:{...t.start.links,'t0.0':'s0'}}
  const report=assessTask(board,t)
  assert(portState(board,c,report).invalid.has('t0.0'))
  const hard=portState(board,c,report,true)
  assert.equal(hard.invalid.size,0)
  const app=task('01-04','apply'),bad=structuredClone(app.config.referenceAnswer)
  bad.links['p0.0']='s1'
  const failed=assessTask(bad,app)
  assert.equal(portState(bad,app.cases[0],failed).states['p0.0'],'invalid')
  assert.equal(portState(bad,app.cases[0],failed,true).states['p0.0'],'filled')
  assert.equal(hard.expected.pass,false)
  assert.deepEqual(hard.links,board.links)
})

test('difficulty defaults to normal and stays with each save profile',()=>{
  let raw
  const storage={getItem:()=>raw,setItem:(_,value)=>{raw=value}}
  const player=loadPlayer(readArchive(storage))
  assert.equal(player.difficulty,'normal')
  player.difficulty='hard'
  writePlayer(storage,1,player,['create',null,'第二档案'])
  const archive=readArchive(storage)
  assert.equal(loadPlayer(archive,1).difficulty,'hard')
  assert.equal(loadPlayer(archive).difficulty,'normal')
})
