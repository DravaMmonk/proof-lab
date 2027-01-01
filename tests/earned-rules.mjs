import assert from 'node:assert/strict'
import test from 'node:test'
import {bank,route} from '../tools/course/route.mjs'
import {course,findEntries,inventory,playableTask,resultName} from '../dist/course/lessons.js'
import {buildLibrary,withLibrary} from '../dist/course/library.js'
import {recordTask} from '../dist/course/progress.js'
import {component} from '../dist/core/components.js'
import {ops} from '../dist/core/workshop/operators.js'
import {assessTask,validate,displayType,equivalenceArrows,choiceSource} from '../dist/core/proof.js'
import {portSymbols} from '../dist/board/port-pattern.js'
import {portDetail,socketLabels} from '../dist/board/port-display.js'
import {notation} from '../dist/board/notation.js'
import {mathText} from '../dist/board/math-text.js'
import {proofPath} from '../dist/ui/proof-summary.js'
import {catalogEntries,catalogGroups,fitsPort} from '../dist/ui/part-catalog.js'
import {boardFor} from './helpers/board.mjs'

const raw=bank(),{lessons,sources}=course(route(raw))
const level=id=>lessons.find(l=>l.id===id)
const task=(id,i=0)=>level(id).tasks[i]
const ref=t=>t.config.referenceAnswer
const empty=()=>({notebook:{},taskDone:[],done:[],taskAt:{}})
const attempt=(t,...args)=>assessTask(boardFor(t,...args),t)

test('the iff abbreviation keeps direction, scope and both obligations',()=>{
  const pair='(P → Q) ∧ (Q → P)'
  assert.equal(displayType(pair),'P ↔ Q')
  assert.equal(equivalenceArrows(pair),pair)
  assert.equal(equivalenceArrows('(P → False) ∧ (False → P)'),'(P → ⊥) ∧ (⊥ → P)')
  assert.equal(displayType('(P ∧ Q → R ∨ S) ∧ (R ∨ S → P ∧ Q)'),'(P ∧ Q) ↔ (R ∨ S)')
  assert.equal(displayType('((P → Q) → R) ∧ (R → P → Q)'),'(P → Q) ↔ R')
  assert.equal(displayType('('+pair+') → False'),'¬(P ↔ Q)')
  assert.equal(displayType('('+pair+') → R'),'(P ↔ Q) → R')
  assert.equal(displayType('((P ∧ Q) → R) ∧ (R → P ∧ Q)'),'(P ∧ Q) ↔ R')
  assert.equal(displayType('((P → False) → Q) ∧ (Q → P → False)'),'¬P ↔ Q')
  for(const text of ['(A → B) ∧ (B → C)','(A → B) ∧ (A → B)','(f x → P) ∧ (P → f y)',
    '∀ n, P n → ∃ m, m < n ∧ P m','P ↔ Q ≡ '+pair])assert.equal(displayType(text),text)
  assert(findEntries(lessons,'↔').total>0)
  const lesson=level('lab-iff-directions'),[read,make]=lesson.tasks
  assert(!lesson.optional)
  assert.equal(lesson.chapter.title,'命题逻辑 IV')
  assert.equal(lesson.config.tutorial,'等价的两个方向')
  for(const earlier of lessons.slice(0,lessons.indexOf(lesson)))for(const t of earlier.tasks){
    for(const item of [...t.config.inputs,...t.config.outputs,...Object.values(t.cases[0].laws||{})])
      assert(!displayType(item.type).includes('↔'),earlier.number)
  }
  assert(level('03-iff').ancestors.includes(lessons.indexOf(lesson)))
  assert(read.config.introPages.some(p=>p.formula.includes(pair)&&p.body.includes('¬P')))
  const c=read.cases[0],h=c.given[0]
  const tip=portDetail({term:h.term},h.type,undefined,s=>s,s=>s,displayType(h.type)).text
  assert(tip.includes('P ↔ Q ≡ '+pair))
  assert(!attempt(read,['app',['left','h'],'q']).pass)
  assert(attempt(read,['app',['right','h'],'q']).pass)
  const wrong=structuredClone(ref(make))
  delete wrong.links[wrong.links['t0.0']+'.1']
  assert(!assessTask(wrong,make).pass)
  const forward=['compose',['left','h'],['left','k']]
  const reverse=['compose',['right','k'],['right','h']]
  assert(!attempt(make,['pair',forward,forward]).pass)
  assert(!attempt(make,['pair',reverse,forward]).pass)
  assert(attempt(make,['pair',forward,reverse]).pass)
  assert(!make.tools.includes('iffChain'))
  const transfer=task('lab-bridge')
  assert(!attempt(transfer,['iffChain','h','k']).pass)
  assert.deepEqual(ref(transfer).nodes.map(n=>n.kind),['iffChain','andSwap'])
  assert.equal(assessTask(ref(transfer),transfer).ir.goals[0].statement,'(P → R) ∧ (R → P)')
})

test('a closed proposition, a proof of that proposition and a Boolean have separate ports',()=>{
  const producer=task('lab-fixed-truth',1),proof=task('lab-both',2)
  assert.deepEqual(producer.products,['pTrue'])
  assert(!producer.tools.includes('pTrue'))
  assert(!attempt(producer,['pFalse']).pass)
  assert(attempt(producer,['pIf',['pFalse'],['pFalse']]).pass)
  const withTruth=playableTask(proof,[lessons.indexOf(level(producer.id))])
  assert(!attempt(withTruth,['pair','h',['pTrue']]).pass)
  // Neither optional signal can supply the evidence for True.
  assert(!proof.tools.includes('high'))
  const withSignals=playableTask(proof,[lessons.indexOf(level('lab-watch'))])
  assert(!attempt(withSignals,['pair','h',['high']]).pass)
  assert(attempt(proof,['pair','h',['truthIntro']]).pass)
  const state=empty(),l=level(producer.id),index=lessons.indexOf(l)
  for(const t of l.tasks)recordTask(state,l,index,t,ref(t),'自己制作')
  const library=buildLibrary(lessons,state,index)
  assert(library.parts.get('pTrue').program)
  const use=task('lab-reverse-promise')
  assert(ref(use).nodes.some(n=>n.kind==='pTrue'))
  assert(assessTask(ref(use),withLibrary(use,state,library)).pass)
  state.notebook={}
  const missing=withLibrary(use,state,buildLibrary(lessons,state,index))
  assert(missing.blocked.pTrue)
  assert(!assessTask(ref(use),missing).pass)
})

test('packaged rules are preferred after construction, including earlier solutions from the bank',()=>{
  for(const [id,i,k] of [
    ['02-pass-id',0,'identity'],['02-pass-id',1,'constant'],['02-two-modes',0,'constant'],
    ['lab-callbacks',0,'compose'],['lab-negative-chain',1,'contra'],['08-refute',0,'dne'],
    ['s2-2-count',0,'iterate'],['s2-2-mul',0,'iterate'],['s2-2-power',0,'iterate'],
    ['lab-included',0,'setDiff'],['lab-fibres',1,'pIff'],['lab-fibres',0,'subsetB'],
    ['lab-order',0,'subN'],['lab-upper',0,'minN'],['lab-lists',0,'twice'],
    ['lab-left-inverse',0,'cancelFrac'],['lab-seed',0,'squareBound'],['lab-seed',0,'halfRoot']
  ]){
    const t=task(id,i)
    assert(sources.get(k).index<lessons.indexOf(level(id)),k)
    assert(ref(t).nodes.some(n=>n.kind===k),k)
    assert(t.tray.includes(k))
  }
  for(const {key,law} of Object.values(ops)){
    if(!law)continue
    const source=sources.get(key)
    assert.equal(source.level,law.level)
    assert.equal(source.task,law.task)
    assert(!level(source.level).tasks.some(t=>t.tools.includes(key)))
    assert(lessons.slice(source.index+1).some(l=>l.tasks.some(t=>ref(t).nodes.some(n=>n.kind===key))),key)
  }
})

test('numbered sockets use the same notation as the objects they will receive',()=>{
  const c=task('lab-left-inverse').cases[0],view=notation(c)
  const repr=Object.keys(c.laws).find(k=>c.laws[k].label==='分数表示')
  const pending=mathText(view.full(portSymbols(repr,c)[0]))
  assert.equal(pending,'○1 = (分子(○1) / 分母(○1))')
  assert.equal(pending.replaceAll('○1','x'),mathText(view.full('x = Q.frac (Rat.num x) (Q.den x)')))
  const generic=k=>mathText(portSymbols(k,{})[0])
  assert.equal(generic('invFormQ'),'(○1)⁻¹ = (分母(○1) / 分子(○1))')
  assert.equal(generic('predSucc'),'max(S(○1)−1,0) = ○1')
  assert.equal(generic('predSucc').replaceAll('○1','n'),mathText('Nat.pred (Nat.succ n) = n'))
  assert.equal(mathText('min (min ○1 ○2) ○3'),'min(min(○1, ○2), ○3)')
  assert.match(generic('productQ'),/^\(○1 \/ ○2\) × \(○3 \/ ○4\)/)
})

test('task switches clear old rules and provenance, even within one level',()=>{
  const state={...empty(),developer:true}
  const library=buildLibrary(lessons,state)
  for(const l of lessons)for(const t of l.tasks){
    const current={...l,...withLibrary(t,state,library)}
    assert.deepEqual(current.lawKeys,Object.keys(t.cases[0].laws||{}))
    assert.equal(current.citedBy,t.citedBy)
    assert.equal(current.creationCase,t.creationCase)
    const labels=Object.values(current.cases[0].laws||{}).map(law=>law.label)
    assert.equal(new Set(labels).size,labels.length,l.number)
  }
  const t=task('s8-1-invert')
  const entries=catalogEntries(t.lawKeys.map(kind=>({kind})),t.cases[0],library,lessons)
  const find=query=>catalogGroups(entries,{query}).flatMap(([,items])=>items)
  assert.equal(find('Λ 结合律').length,1)
  assert.equal(find('f 单位元').length,1)
  assert.equal(find('Λ ∗ δ').length,1)
})

test('scope, search and type feedback are preserved for each problem-specific theorem',()=>{
  const known=new Set(),library={parts:new Map()}
  for(const l of lessons)for(const t of l.tasks){
    const c=t.cases[0]
    assert(!c.given.some(g=>g.constant&&g.term==='True.intro'))
    for(const g of c.given)if(g.origins)assert(g.constant&&g.origins.length&&g.label)
    if(!c.laws)continue
    const entries=catalogEntries(t.lawKeys.map(kind=>({kind})),c,library,lessons)
    const report=assessTask(ref(t),t),view=notation(c,report)
    const labels=socketLabels(report,view.full,view.visible)
    const steps=proofPath(report).steps
    for(const step of steps)for(const f of step.text)if(typeof f!=='string'){
      assert.equal(typeof f.math,'string',l.id+' '+step.title)
      assert.doesNotThrow(()=>view.full(displayType(f.math)))
    }
    assert.doesNotThrow(()=>notation(report.ir))
    for(const [key,law] of Object.entries(c.laws)){
      assert(!known.has(key)&&!l.known.includes(key))
      known.add(key)
      const target=ref(t).nodes.find(n=>n.kind===key)
      if(target){
        assert(labels[target.id])
        assert(steps.some(s=>s.id===target.id&&s.title===law.label))
      }
      assert.equal(component(key,c)[3].length,law.arity)
      const ports=portSymbols(key,c)
      assert.equal(ports.length,law.arity+1)
      for(const p of ports)assert.doesNotMatch(mathText(view.full(p)),/\b[A-Z][a-zA-Z]+\.[a-zA-Z_]+\b|\$\d/,key)
      const found=catalogGroups(entries,{query:law.label,source:'local'}).flatMap(([,items])=>items)
      assert(found.some(e=>e.kind===key&&e.topic===(law.origins?'前置成果':'本题规则')),key)
    }
  }
  assert(known.size>0)
  const t=task('lab-iff-directions'),c=t.cases[0]
  const list=catalogEntries(inventory(lessons,t),c,library,lessons)
  const matching=(port,task=c)=>list.filter(item=>fitsPort(t.start,task,port,item)).map(e=>e.kind)
  assert(matching('s0').includes('right'))
  assert(!matching('s1').includes('right'))
  assert(!matching('t0.0').includes('truthIntro'))
  assert.deepEqual(matching('s0',{...c,independent:true}),[])
})

test('local theorem cards cannot bypass missing submissions or an axiom restriction',()=>{
  const state=empty(),library=buildLibrary(lessons,state)
  const dependent=task('s2-6-sqrt',2)
  const t=withLibrary(dependent,state,library)
  assert(t.lawKeys.some(k=>t.blocked[k]))
  const foreign=task('lab-reverse-promise')
  assert(!validate({...foreign.start,nodes:[{id:'p0',kind:t.lawKeys[0]}],uid:1},foreign))
  const audit=task('s9-4-audit',1),c=audit.cases[0]
  const blocked=assessTask(audit.start,audit)
  assert.equal(c.assessment,'noChoice')
  assert(!blocked.pass)
  assert(choiceSource(blocked.ir))
  assert(!choiceSource(assessTask(ref(audit),audit).ir))
})

// Re-expand the new sockets to applications, and compare each proof against
// the declaration actually selected in the independent Lean bank. Ignore node
// IDs and sharing. Bound variables are numbered by lexical depth.
function expanded(c,b){
  const nodes=new Map(b.nodes.map(n=>[n.id,n]))
  const apply=(f,x)=>['app',f,x]
  function lambda(x,body){
    const occurs=t=>t===x||Array.isArray(t)&&t.some(occurs)
    if(body?.[0]==='app'&&body[2]===x&&!occurs(body[1]))return body[1]
    return ['lambda',x,body]
  }
  function visit(id,depth,locals){
    if(!id)return null
    if(locals.has(id))return locals.get(id)
    if(id.startsWith('s')){
      const g=c.given[Number(id.slice(1))]
      return [g.term,g.type]
    }
    const {kind,positions}=nodes.get(id)
    const arg=i=>b.links[id+'.'+i],x='$'+depth
    if(kind==='bind')return lambda(x,visit(arg(0),depth+1,new Map(locals).set('l'+id.slice(1),x)))
    if(kind==='identity')return lambda(x,x)
    if(kind==='constant')return lambda(x,visit(arg(0),depth+1,locals))
    if(kind==='compose')return lambda(x,apply(visit(arg(1),depth+1,locals),apply(visit(arg(0),depth+1,locals),x)))
    const args=component(kind,c)[3].map((_,i)=>visit(arg(i),depth,locals))
    const law=c.laws?.[kind]||ops[kind]?.law
    if(law)return args.reduce(apply,[law.term,law.type])
    const literal={low:['false','Bool'],high:['true','Bool'],zero:['0','Nat'],truthIntro:['True.intro','True'],
      pTrue:['True','Prop'],pFalse:['False','Prop']}[kind]
    return literal||[kind,...args,...(positions?[positions]:[])]
  }
  // Removing an eta-expansion also removes one level of nesting.
  function normalize(t,scope=[]){
    if(!Array.isArray(t))return scope.includes(t)?scope.indexOf(t):t
    if(t[0]==='lambda')return ['lambda',normalize(t[2],[t[1],...scope])]
    return t.map(value=>normalize(value,scope))
  }
  return c.goals.map((goal,i)=>[goal,normalize(visit(b.links['t'+i+'.0'],0,new Map()))])
}

test('unpacking every bank diagram recovers its verified proof, including the selected alternate',()=>{
  const original=course(raw).lessons
  for(const l of lessons){
    if(l.config.proofWorkspace==='workshop')continue
    const archived=original.find(earlier=>earlier.id===l.id)
    for(const t of l.tasks){
      if(t.config.pair){
        const [a,b]=t.config.pair.map(p=>archived.tasks.find(a=>a.taskId===p.taskId))
        for(const [i,c] of t.cases.entries())for(const alt of [false,true]){
          if(alt&&!t.config.alternativeAnswer)continue
          const [first]=expanded(a.cases[i],alt?(t.config.bankForm?ref(a):a.config.alternativeAnswer):ref(a))
          const [second]=expanded(b.cases[i],ref(b))
          // Inline only the closed proof of the earlier theorem, never a
          // same-typed hypothesis or a free variable under a local binder.
          const name=resultName(l.id,a.taskId,i,0)
          function inline(term){
            if(!Array.isArray(term))return term
            if(term[0]===name){
              assert.equal(term[1],first[0])
              assert.equal(a.cases[i].context,'')
              return first[1]
            }
            return term.map(inline)
          }
          const board=alt?t.config.alternativeAnswer:ref(t)
          assert.deepEqual(expanded(c,board),[first,inline(second)],l.id+' joint case '+i+' alternate '+alt)
        }
        continue
      }
      const source=archived.tasks.find(a=>a.taskId===t.taskId)
      const selected=t.config.bankForm==='alternative'?source.config.alternativeAnswer:ref(source)
      for(const [i,c] of t.cases.entries()){
        const label=l.id+'@'+t.taskId+' case '+i
        assert.deepEqual(expanded(c,ref(t)),expanded(source.cases[i],selected),label)
        if(t.config.alternativeAnswer){
          const alt=t.config.bankForm?ref(source):source.config.alternativeAnswer
          assert.deepEqual(expanded(c,t.config.alternativeAnswer),expanded(source.cases[i],alt),label+' alternate')
        }
      }
    }
  }
})
