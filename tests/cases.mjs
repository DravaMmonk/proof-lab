import test from 'node:test'
import assert from 'node:assert/strict'
import {route} from '../tools/course/route.mjs'
import {course} from '../dist/course/lessons.js'
import {buildLibrary,withLibrary} from '../dist/course/library.js'
import {assessTask} from '../dist/core/proof.js'
import {icon} from '../dist/assets/art.js'
import {casePicker,caseRows,caseCount,verifiedCases,conditionPanel} from '../dist/ui/case-picker.js'
import {conditions,exampleOutput} from '../dist/board/conditions.js'
import {glyphs} from '../dist/assets/fonts/port-glyphs.js'
import {notation,caseExpression} from '../dist/board/notation.js'
import {toggleWatch} from '../dist/board/workspace.js'
import {submission} from '../dist/board/submission.js'
import {readings,observationRows,caseObservation} from '../dist/ui/experiment.js'
import {matchingPorts,portState} from '../dist/board/port-state.js'
import {circuitFaces} from '../dist/board/faces.js'
import {mathText} from '../dist/board/math-text.js'
import {wireTerms} from '../dist/board/port-pattern.js'
import {explainStep,proofPath} from '../dist/ui/proof-summary.js'
import {readArchive,writePlayer,loadPlayer} from '../dist/course/profiles.js'

const {lessons}=course(route())
const tasks=lessons.flatMap(level=>level.tasks)
const task=(id,behavior)=>tasks.find(t=>t.id===id&&(!behavior||t.config.behavior===behavior))

test('the opening chapter checks the displayed wiring alone, including its challenge',()=>{
  const opening=lessons.filter(l=>l.chapterIndex===0).flatMap(l=>l.tasks)
  assert.equal(opening.length,8)
  for(const lesson of opening){
    assert.equal(lesson.hasCases,false)
    assert.equal(lesson.cases.length,1)
    assert.equal(submission({lesson}).label,'检查接线')
    assert(!lesson.hints.some(text=>text.includes('案例')))
    assert(assessTask(lesson.config.referenceAnswer,lesson).pass)
  }
  for(const l of lessons.filter(l=>l.chapterIndex>0))for(const t of l.tasks)
    assert.equal(t.hasCases,t.taskKind!=='proof',l.number)
})

test('all case columns have live readings on every card, independent of answer visibility',()=>{
  for(const t of tasks){
    const c=t.cases[0]
    for(const board of [t.start,t.config.referenceAnswer]){
      const report=assessTask(board,t)
      const samples=readings(t,report)
      if(!t.hasCases){
        assert.deepEqual(samples,[])
        assert.equal(caseCount(t,c,report),0)
        assert.equal(casePicker(t,c,0,report,report.pass),'')
        assert.equal(verifiedCases(t,c,report),'')
        continue
      }
      const count=caseCount(t,c,report)
      assert.equal(samples.length,c.workshop||t.taskKind==='definition'?count:1,t.id)
      const normal=casePicker(t,c,0,report,report.pass)
      const hard=casePicker(t,c,0,report,report.pass,true)
      for(const html of [normal,hard]){
        assert.match(html,/aria-label="案例"/)
        assert.doesNotMatch(html,/case-note|undefined|NaN|<thead|序号|scope="col"/)
        assert.equal(html.split('aria-label="查看案例 ').length-1,count,t.id)
      }
      const goals=normal.split('class="result-row"').length-1
      assert(goals>0)
      assert.equal(normal.split(icon('flag',16)).length-1,goals,t.id)
      if(report.pass)assert(verifiedCases(t,c,report).includes(icon('check',16)),t.id)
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
  assert.equal(open.length,20)
  assert.deepEqual(open.slice(0,3).map(s=>s.current.get('l0')),['0','2','5'])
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

test('the first input names the whole case with a single tab stop and no extra header',()=>{
  const t=task('s2-2-count'),c=t.cases[0]
  const report=assessTask(t.config.referenceAnswer,t)
  const calls=report.results[0].calls
  assert.equal(calls.length,20)
  assert(new Set(calls.map(call=>call.fields.a)).size>3)
  assert(new Set(calls.map(call=>call.fields.n)).size>3)
  const samples=readings(t,report)
  for(const [i,{fields:{a,n},output}] of calls.entries()){
    assert.equal(samples[i].current.get('s0'),String(a))
    assert.equal(samples[i].current.get('t0'),String(a+n))
    assert.equal(output,String(a+n))
  }
  for(const checked of [false,true]){
    const html=casePicker(t,c,12,report,checked)
    assert.equal(html.match(/<button type="button" class="sample-value/g).length,calls.length)
    assert.equal(html.match(/tabindex="0"/g).length,1)
    assert.match(html,/data-do="sample:12"><button [^>]*aria-label="查看案例 a [^"]+" aria-pressed="true" tabindex="0"><code>/)
    assert.match(html,/<th scope="row">a<\/th>/)
    assert.match(html,/<th scope="row">n<\/th>/)
    assert.equal(html.match(/<tbody>/g).length,1)
    for(const row of html.split('<tbody>')[1].matchAll(/<tr[^>]*>(.*?)<\/tr>/g))assert.equal(row[1].match(/<td\b/g).length,calls.length)
    const summary=verifiedCases(t,c,report)
    assert.doesNotMatch(summary,/<thead|序号|scope="col"|<button/)
    assert.equal(summary.match(/<tbody>/g).length,1)
    assert.equal(html.match(/aria-pressed="true"/g).length,1)
    assert.equal(html.match(/<td class="current"/g).length,3)
  }
})

test('every finished card displays a computation or explains a proof in the current course',()=>{
  for(const t of tasks){
    const c=t.cases[0],board=t.config.referenceAnswer,report=assessTask(board,t)
    const {view,faces,formulas,terms}=circuitFaces(t,board,c,report,false,false)
    if(c.workshop)c.goals.forEach((_,i)=>assert.doesNotMatch(view.goalLabel(i),/^φ |↦ φ\(/u))
    for(const {id} of board.nodes){
      const label=t.id+' '+id
      if(view.proofs.has(id)){
        const step=explainStep(report,id,formulas)
        if(report.judgments){assert.equal(step,undefined);continue}
        assert(step?.some(piece=>piece.math===report.values[id].type),label)
        continue
      }
      assert(formulas[id],label)
      assert.doesNotMatch(mathText(faces[id]),/\bq_|\bfun |undefined|…|^t[₀-₉]/u,label)
      if(terms)assert.equal(terms.names[id],formulas[id],label)
    }
  }
})

test('function application, composition and recursive steps show the actual operands',()=>{
  for(const [id,expected] of [
    ['01-04','f(a)'],['lab-callbacks','x ↦ f(g(f(x)))'],
    ['lab-staircase','(u₀ = 1, uₙ₊₁ = S(S(uₙ)))'],
    ['lab-total','(u([]) = 0, u(x∷s) = x + u(s))'],
    ['lab-digits','(u(0) = 0, u(n) = S(u(⌊n/2⌋)) (n > 0))']
  ]){
    const t=task(id),board=t.config.referenceAnswer,report=assessTask(board,t)
    const {formulas,view}=circuitFaces(t,board,t.cases[0],report,false,false)
    const root=board.links['t0.0']
    assert.equal(view.full(formulas[root]),expected,id)
    if(id!=='01-04')assert(proofPath(report).steps.find(s=>s.id===root).text.some(p=>p.math===formulas[root]),id)
  }
  const t=tasks.find(t=>t.id==='01-04'&&t.taskKind==='proof')
  const board=structuredClone(t.config.referenceAnswer)
  assert.deepEqual(explainStep(assessTask(board,t),'p0').filter(e=>e.math).map(e=>e.math),['P → Q','P','Q'])
  delete board.links['p0.1']
  assert.equal(explainStep(assessTask(board,t),'p0'),undefined)
})

test('shared data expressions stay bounded and refer to the upstream cards by name',()=>{
  const ir={nodes:[],facts:{s0:{name:'a',valid:true}}},labels=new Map()
  let previous='s0'
  for(let i=1;i<=80;i++){
    const id='p'+i
    ir.facts[id]={valid:true}
    ir.nodes.push({id,op:'addNat',args:[previous,previous]})
    labels.set(id,'自然数加法 '+i)
    previous=id
  }
  const read=wireTerms(ir,72,{},labels)
  assert.match(read(previous),/「自然数加法 \d+」/)
  for(const {id} of ir.nodes){
    assert(read(id).length<=72)
    assert.doesNotMatch(read(id),/…|undefined/)
  }
})

test('recursion formulas follow the wired step, including unused and swapped inputs',()=>{
  const t=task('s2-1-pred'),board=structuredClone(t.config.referenceAnswer)
  function check(step,next){
    const report=assessTask(board,t)
    const {faces,terms,view}=circuitFaces(t,board,t.cases[0],report,false,false)
    const recurrence='(u₀ = 0, uₙ₊₁ = '+next+')'
    assert.equal(mathText(faces.p0),recurrence+' : ℕ → ℕ')
    assert.equal(mathText(faces['p0.0']),'0 : ℕ')
    assert.equal(faces['p0.1'],faces.p1)
    assert.equal(mathText(faces.p1),step+' : ℕ → ℕ → ℕ')
    assert.equal(view.full(terms.names.p1),step)
    assert(terms.rows.some(row=>row.term===recurrence&&row.ports.has('t0.0')))
    return readings(t,report)[6].current.get('t0')
  }
  assert.equal(check('x ↦ (_ ↦ x)','n'),'5')
  board.nodes.find(n=>n.id==='p2').kind='bind'
  assert.equal(check('x ↦ (y ↦ x)','n'),'5')
  board.links['p2.0']='l2'
  assert.equal(check('x ↦ (y ↦ y)','uₙ'),'0')
  delete board.links['p2.0']
  const {faces}=circuitFaces(t,board,t.cases[0],assessTask(board,t),false,false)
  assert.doesNotMatch(faces.p0,/uₙ₊₁ = n/)
})

test('recursion uses the requested call even when the step has other local parameters',()=>{
  for(const t of tasks.filter(t=>t.cases[0].workshop?.recurrence)){
    const load=board=>readings(t,assessTask(board,t))
    const labels=load(t.start).map(row=>row.label)
    assert.equal(new Set(labels).size,20,t.id)
    for(const board of [t.config.referenceAnswer,t.config.alternativeAnswer].filter(Boolean)){
      const rows=load(board)
      assert.deepEqual(rows.map(row=>row.label),labels)
      for(const {current,outputs} of rows){
        assert.doesNotMatch(outputs[0],/、|—|函数/)
        assert.equal(current.get('t0'),outputs[0])
        assert.equal(current.get(board.links['t0.0']),outputs[0])
      }
    }
  }
  const t=task('lab-cut'),c=t.cases[0],report=assessTask(t.config.referenceAnswer,t)
  const pairs=readings(t,report).map(({label,outputs})=>{
    const [,a,n]=label.match(/^a = (\d+)，n = (\d+)$/).map(Number)
    assert.equal(outputs[0],String(Math.max(0,a-n)))
    return Math.sign(a-n)
  })
  assert.deepEqual(new Set(pairs),new Set([-1,0,1]))
  assert.match(casePicker(t,c,0,report,true),/max\(a−n,0\)/)
  assert.doesNotMatch(casePicker(t,c,0,report,true,true),/max\(|截断减法|result-row/)
})

test('the timer repeats after showing zero, with the reset value held outside the local step',()=>{
  const [tick,timer]=tasks.filter(t=>t.id==='lab-timer')
  for(const t of [tick,timer]){
    const board=t.config.referenceAnswer,report=assessTask(board,t)
    assert(report.pass)
    const rows=readings(t,report)
    if(t===timer)assert.deepEqual(rows.slice(0,7).map(r=>r.outputs[0]),['2','1','0','2','1','0','2'])
    for(const {label,outputs} of rows){
      const [,a,n]=label.match(/^a = (\d+)，n = (\d+)$/).map(Number)
      const value=t===tick?n===0?a:n-1:a-n%(a+1)
      assert.deepEqual(outputs,[String(value)])
    }
    const bad=structuredClone(board)
    const test=bad.nodes.find(n=>n.kind==='isZeroB')
    bad.links[test.id+'.0']='s0'
    assert(!assessTask(bad,t).pass)
  }
})

test('finite inputs include every combination even beyond the previous column limit',()=>{
  const t=tasks.find(t=>t.cases[0].goalTerms[0]==='集合'&&t.cases[0].workshop)
  const samples=readings(t,assessTask(t.config.referenceAnswer,t))
  assert.equal(samples.length,4*4*4*2)
  assert.equal(new Set(samples.map(s=>s.label)).size,samples.length)
  const html=casePicker(t,t.cases[0],127,assessTask(t.start,t),false)
  assert.equal(html.match(/<tbody>/g).length,1)
  for(const row of html.split('<tbody>')[1].matchAll(/<tr[^>]*>(.*?)<\/tr>/g)){
    const cells=row[1].match(/<td\b.*?<\/td>/g)
    assert.equal(cells.length,samples.length)
    assert.match(cells.at(-1),/class="current"/)
    assert.match(cells.at(-1),/data-do="sample:127"/)
  }
})

test('numeric practice columns are checked on the live circuit and preserve the proof bank',()=>{
  const state={done:lessons.map((_,i)=>i),taskDone:[],developer:true}
  const library=buildLibrary(lessons,state)
  for(const t of tasks.filter(t=>t.taskKind==='construction'&&!t.cases[0].workshop)){
    const count=t.cases.length
    const active=withLibrary(t,state,library)
    assert.equal(t.cases.length,count)
    const c=active.cases.at(-1)
    const variable=c.behavior==='pack'||c.sample&&c.given.some(g=>/^\d+$/.test(g.term))&&
      !c.given.some(g=>g.type==='Bool')
    assert.equal(active.cases.length,variable?20:count,t.id)
    if(!variable)continue
    const report=assessTask(t.config.referenceAnswer,active,c)
    assert(report.pass,t.id)
    assert.equal(report.examples.length,20)
    const html=casePicker(active,c,19,report,true)
    assert.doesNotMatch(html,/undefined|NaN/)
    assert.match(html,/data-do="sample:19"><button [^>]+aria-pressed="true"/)
  }
})

test('watch letters survive removing a neighbour and cover a full board',()=>{
  const watched=new Map()
  for(let i=0;i<48;i++)toggleWatch('p'+i,watched)
  assert.equal(new Set(watched.values()).size,48)
  assert.equal(watched.get('p26'),'AA')
  assert.equal(toggleWatch('p0',watched),null)
  assert.equal(watched.get('p1'),'B')
  assert.equal(toggleWatch('p50',watched),'A')
  for(let i=0;i<5;i++)toggleWatch('s'+i,watched)
  assert.equal(watched.get('s4'),'BA')
  assert.equal(toggleWatch('t0',watched),'BB')
})

test('watched values follow every case even on an incorrect or unfinished board',()=>{
  const watched=new Map([['p0','A'],['p1','B']])
  const compose=task('02-03','compose')
  const board=compose.config.referenceAnswer
  const report=assessTask(board,compose)
  const rows=observationRows(compose,board,compose.cases[0],report,watched)
  assert.deepEqual(rows.map(r=>[r.name,r.values.length,r.values[1]]),[['A',20,'3'],['B',20,'6']])
  const html=casePicker(compose,compose.cases[0],1,report,false,true,rows)
  assert.match(html,/data-do="unwatch:p0" class="watch-label" aria-label="取消观察 A">A</)
  assert.doesNotMatch(html,/result-row|预期/)
  const fare=task('07-fare','fare'),c=fare.cases[1]
  const wrong=structuredClone(fare.config.referenceAnswer)
  const id=wrong.nodes.find(n=>n.kind==='choose').id
  wrong.links[id+'.1']=wrong.links[id+'.0']
  const get=()=>observationRows(fare,wrong,c,assessTask(wrong,fare,c),new Map([[id,'A']]))[0]
  assert.deepEqual(get().values,fare.cases.map(example=>readings(fare,assessTask(wrong,fare,example))[0].current.get(id)))
  assert.equal(get().values[1],'2')
  delete wrong.links[id+'.0']
  assert(get().values.every(v=>v==='—'))
  const cut=task('lab-cut'),answer=cut.config.referenceAnswer
  const result=assessTask(answer,cut)
  const [root]=observationRows(cut,answer,cut.cases[0],result,new Map([[answer.links['t0.0'],'C']]))
  assert.deepEqual(root.values,readings(cut,result).map(s=>s.outputs[0]))
})

test('input and output watches show actual values while the flags keep their targets',()=>{
  const t=task('lab-cut'),c=t.cases[0]
  const expected=assessTask(t.config.referenceAnswer,t)
  const open=assessTask(t.start,t)
  const samples=readings(t,expected)
  const watched=new Map([['s0','A'],['t0','B']])
  const [a,b]=observationRows(t,t.start,c,open,watched)
  assert.deepEqual(a.values,samples.map(row=>row.current.get('s0')))
  assert(b.values.every(v=>v==='—'))
  const rows=observationRows(t,t.config.referenceAnswer,c,expected,watched)
  assert.deepEqual(rows[1].values,samples.map(row=>row.outputs[0]))
  assert.equal(casePicker(t,c,0,open,false),casePicker(t,c,0,expected,true))
  const multi=task('lab-collapse')
  const html=casePicker(multi,multi.cases[0],0,assessTask(multi.start,multi),false)
  for(const name of ['读数','甲','乙'])assert(html.includes('aria-label="合格示例 · '+name+'">'+icon('flag',16)+'</th>'))
})

test('mathematical conditions follow the public goals without disclosing a solution in a challenge',()=>{
  for(const t of tasks)for(const c of t.cases)if(c.workshop){
    const rows=conditions(c)
    assert(rows.length&&rows.every(v=>v&&!/\$[0-9]|undefined|NaN|\bq_/.test(v)),t.id)
    for(const row of rows)for(const ch of mathText(row)){
      if(!/[\s\p{Script=Han}\u3000-\u303f\uff00-\uffef]/u.test(ch))
        assert(Object.hasOwn(glyphs,ch),t.id+' '+ch)
    }
    assert(!conditionPanel(c,true)&&!conditionPanel(c,true,true))
    assert.equal(!!conditionPanel(c,false),!c.independent&&exampleOutput(c),t.id)
    assert(conditionPanel(c,false,true))
  }
  const price=task('lab-negative-price').cases[0]
  assert.match(notation(price).goalLabel(1),/^倒数 : /)
  assert.equal(caseExpression(price,1),'倒数')
  assert(conditions(price).includes('倍率 × 倒数 = 1'))
  assert.deepEqual(conditions(task('lab-fixed-truth').cases[0]),['恒真 ⇔ 真','¬恒假'])
  assert.deepEqual(conditions(task('lab-fraction').cases[0]),['0 < 内点 < 1'])
  assert.deepEqual(conditions(task('lab-total').cases[0]),['u([]) = 0','u(x∷s) = x + u(s)'])
  assert.equal(mathText(conditions(task('lab-total').cases[0])[1]),'u(x::s) = x + u(s)')
  assert.equal(mathText(conditions(task('lab-earlier').cases[0])[0]),'向前递归(n) = T(a, b, n, n)')
})

test('a different valid result replaces the example with the submitted values in the case picker',()=>{
  const t=task('lab-inside'),c=t.cases[0]
  const report=assessTask(t.config.alternativeAnswer,t)
  assert(report.pass&&exampleOutput(c))
  const before=caseRows(t,c,report,false,false).at(-1)
  const after=caseRows(t,c,report,true,false).at(-1)
  assert.match(before.name,/合格示例/)
  assert.match(after.name,/^结果/)
  assert.notDeepEqual(before.values,after.values)
  assert.deepEqual(after.values,readings(t,report).map(s=>s.outputs[0]))
})

test('case replay expands the selected list and returns through the actual step circuit',()=>{
  const lesson=task('lab-total'),board=lesson.config.referenceAnswer
  const report=assessTask(board,lesson)
  const replay=caseIndex=>caseObservation({lesson,task:lesson.cases[0],caseIndex,report})
  const before=[...readings(lesson,report)[13].current]
  const {frames}=replay(13)
  assert.deepEqual(frames.map(f=>f.text),[
    '[1, 2, 3]','1 + [2, 3]','1 + 2 + [3]','1 + 2 + 3 + []',
    '1 + 2 + 3 + 0','1 + 2 + 3','1 + 5','6'
  ])
  const step=board.nodes.find(n=>n.kind==='addNat').id
  assert.deepEqual(frames.filter(f=>f.phase==='↑').map(f=>new Map(f.values).get(step)),['3','5','6'])
  assert.equal(new Map(frames.at(-1).values).get('t0'),'6')
  const empty=replay(0)
  assert.deepEqual(empty.frames.map(f=>f.text),['[]','0'])
  assert.equal(empty.current.get(step),'—')
  assert.deepEqual([...readings(lesson,report)[13].current],before)
})

test('case observations never substitute a reference result for a different or missing step',()=>{
  const lesson=task('lab-total'),board=structuredClone(lesson.config.referenceAnswer)
  const step=board.nodes.find(n=>n.kind==='addNat').id
  const replay=()=>caseObservation({lesson,task:lesson.cases[0],caseIndex:13,report:assessTask(board,lesson)})
  board.links[step+'.0']=board.links[step+'.1']
  const wrong=replay()
  assert.equal(wrong.frames.at(-1).text,'0')
  assert(!wrong.frames.some(f=>f.text.includes(' + ')))
  delete board.links[step+'.0']
  assert.equal(replay().frames.at(-1).text,'—')
})
