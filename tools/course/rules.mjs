// Adapt the independently checked bank to playable wiring diagrams. Only
// constants with a certified Lean term qualify. A hypothesis stays an input.
import {parse} from '../../dist/core/type-text.js'
import {ops} from '../../dist/core/workshop/operators.js'
import {citedResults} from '../../dist/course/lessons.js'
import {resultInputs} from '../../dist/course/result-inputs.js'
import {wire,A} from './author.mjs'

// The source bank keeps its fully expanded proofs. Offer an earned shortcut
// first on the playable route, keeping an expanded answer for comparison.
const promote=new Set(['02-pass-id@1','02-pass-id@2','02-pass-id@fixed','08-refute@1',
  's2-2-count@1','s2-2-mul@1','s2-2-power@1'])
const id=()=>['identity'],fixed=x=>['constant',x],compose=(f,g)=>['compose',f,g]
const answers={
  '02-nested@1':p=>fixed(p),
  '02-two-modes@1':A('k',id(),fixed('c')),
  '03-project@1':['split','h',p=>fixed(p)],
  '03-project@right':['split','h',fixed(id())],
  '03-mirror@1':['either',id(),id()],
  '08-branch@branches':A(['either',id(),q=>['absurd',A('hnn',A('hq',q))]],'casesPQ'),
  '08-dne@1':A(['either',id(),np=>['absurd',A('nn',np)]],['em']),
  '09-member@subset':x=>compose(A('st',x),A('tu',x)),
  '09-meet@distribute':x=>['either',h=>['left',h],h=>['right',h]],
  '06-inj@1':x=>y=>id(),
  '07-rec@iterate':['recur','a',fixed('f')],
  's2-1-pred@1':['recur','0',n=>fixed(n)],
  's2-1-all@1':['induction','base',n=>compose(A('first',n),A('last',n))],
  's2-6-strong@step':['strong',n=>compose(A('collect',n),A('finishStep',n))]
}
function preferParts(level,task){
  const key=level.id+'@'+task.taskId
  let answer
  if(promote.has(key))answer=task.alternativeAnswer
  else if(answers[key])answer=wire(task.inputs.map(g=>g.term),[answers[key]])
  else if(['s4-3-zero@2','s4-3-hom@exclude','s9-4-circle@1'].includes(key)){
    answer=structuredClone(task.referenceAnswer)
    for(const n of answer.nodes){
      if(n.kind!=='bind'||answer.links[n.id+'.0']!=='l'+n.id.slice(1))continue
      n.kind='identity'
      delete answer.links[n.id+'.0']
    }
  }else return
  if(!answer)throw Error('Missing packaged answer '+key)
  task.bankForm=promote.has(key)?'alternative':'expanded'
  task.alternativeAnswer=task.referenceAnswer
  task.referenceAnswer=answer
}

const exportsByTerm=new Map(Object.entries(ops).filter(([,op])=>op.law).map(([k,op])=>[op.law.term,k]))
const names={
  'Bool.noConfusion':'真假有别','Option.some_ne_none':'有值不为空',
  'Nat.add_comm (n/2) 1':'加法交换律','Nat.mul_comm d c':'乘法交换律',
  'zero_mul b':'左乘零','by decide':'三的分解','by ring':'乘零与乘一',
  'fun n => zero_mul (Q.charSeq c n)':'零乘序列项'
}
function statement(type){
  let t=parse(type)
  while(t.op==='→'||t.op==='∀')t=t.body||t.right
  // Objects, parameters, candidate witnesses and data-valued maps are
  // deliberately left on the board, even if their value is a constant.
  if(t.op==='atom'&&/^(?:A|B|F|Bool|Nat|Int|Rat|Real|Complex|Type|Prop|String)$/.test(t.text))return false
  while(t.op==='pred')t=t.left
  return !['List','Set','Fin','Finset','ZMod','Polynomial','Option'].includes(t.text)
}

// A complete proof can itself be an argument. Never fuse past a point
// where the player needs the unapplied rule or a partially applied one.
function applications(board,id,limit=4){
  if(!board||!limit)return limit
  const uses=Object.keys(board.links).filter(k=>board.links[k]===id)
  if(!uses.length&&board.nodes.some(n=>n.id===id))return 0
  return Math.min(limit,...uses.map(key=>{
    const [to,i]=key.split('.')
    return i==='0'&&board.nodes.some(n=>n.id===to&&n.kind==='app')?
      1+applications(board,to,limit-1):0
  }))
}
function sockets(type,limit){
  let t=parse(type),count=0
  // Leave higher-order quantifiers intact. In particular, specializing
  // through another binder may capture an object supplied by the player.
  while(t.op==='∀'&&count<limit&&t.dom.op==='atom'){
    count++
    t=t.body
  }
  if(count&&/[∀∃]/.test(type.replace(/^(?:∀ [^,]+, )+/u,'')))return 0
  if(t.op==='∀')return 0
  while(t.op==='→'&&count<limit){
    count++
    t=t.right
  }
  return count
}

// Turn g, app(g,a), app(app(g,a),b), ... into one card whose inputs
// are a,b,... Keep shared results, unrelated node IDs and local scopes.
function pack(board,replace,renumber){
  const {nodes,links}=board
  const byId=new Map(nodes.map(n=>[n.id,n])),inner=new Set(),changes=new Map()
  for(const n of nodes){
    if(n.kind!=='app')continue
    let id=n.id
    const chain=[]
    while(byId.get(id)?.kind==='app'&&chain.length<4){
      chain.unshift(id)
      id=links[id+'.0']
    }
    const rule=replace.get(id)
    if(!rule||rule.arity!==chain.length)continue
    changes.set(n.id,{kind:rule.kind,args:chain.map(p=>links[p+'.1'])})
    for(const p of chain.slice(0,-1))inner.add(p)
  }
  const next={nodes:[],links:{},uid:board.uid,pos:{}},fixed=new Map()
  function wire(port,src){
    if(!src)return
    const law=replace.get(src)
    if(law){
      if(law.arity)throw Error('Incomplete specialization '+law.kind+' '+port)
      if(!fixed.has(src)){
        const id='p'+next.uid++
        fixed.set(src,id)
        next.nodes.push({id,kind:law.kind})
      }
      src=fixed.get(src)
    }
    next.links[port]=renumber.get(src)??src
  }
  for(const n of nodes){
    if(inner.has(n.id))continue
    const step=changes.get(n.id)
    next.nodes.push(step?{id:n.id,kind:step.kind}:n)
    if(step)step.args.forEach((source,i)=>wire(n.id+'.'+i,source))
  }
  for(const [port,source] of Object.entries(links)){
    const [to]=port.split('.')
    if(!inner.has(to)&&!changes.has(to))wire(port,source)
  }
  for(const [mode,pos] of Object.entries(board.pos)){
    const layout=next.pos[mode]={}
    for(const [id,xy] of Object.entries(pos)){
      if(!inner.has(id)&&!replace.has(id))layout[renumber.get(id)??id]=xy
    }
  }
  return next
}

export function installRules(level){
  for(const task of level.tasks){
    preferParts(level,task)
    for(const [kind,{law}] of Object.entries(ops)){
      if(law?.level!==level.id||law.task!==task.taskId)continue
      if(law.lawNumber)(task.consequences??=[]).push(kind)
      else task.creates=kind
    }
    const proof=task.taskKind==='proof'
    if(!proof&&!task.behavior)continue
    const boards=['referenceAnswer','alternativeAnswer','initialBoard'].filter(k=>task[k])
    const replace=new Map(),renumber=new Map()
    for(const g of task.inputs){
      if(g.role!=='constant'||g.trial)continue
      const simple={True:'pTrue',False:'pFalse',true:'high',false:'low','True.intro':'truthIntro',...(!proof?{0:'zero'}:{})}[g.term]
      // A changing sample remains an input even if the displayed value happens
      // to coincide with a constant in the player's library.
      if(!proof&&(!simple||!task.components.only.includes(simple)||task.additionalCases?.some(c=>
        c.inputs.find(item=>item.id===g.id)?.term!==g.term)))continue
      if(simple){
        if(simple==='truthIntro')task.components.unlock.push(simple)
        replace.set(g.id,{kind:simple,arity:0})
        continue
      }
      // In proof irrelevance the two proofs are themselves the objects being compared.
      if(!statement(g.type)||task.outputs.some(o=>o.type.includes(g.term)))continue
      const exported=exportsByTerm.get(g.term),law=ops[exported]?.law
      const limit=Math.min(...boards.map(key=>applications(task[key],g.id)))
      if(law&&law.level!==level.id){
        if(law.type!==g.type||limit<law.arity)throw Error('Wrong law interface '+g.term)
        replace.set(g.id,{kind:exported,arity:law.arity})
        continue
      }
      const arity=sockets(g.type,limit)
      const kind='law_'+level.id.replaceAll('-','_')+'_'+task.taskId.replaceAll('-','_')+'_'+g.id
      let label=g.label||names[g.term]
      // If two instances of one theorem appear together, include the
      // displayed operand in the tray, the catalog and proof summaries.
      if(g.label&&task.inputs.some(other=>other!==g&&other.label===g.label)){
        const first=g.type.split(' ')[0]
        label=(task.presentation?.symbols?.[first]||first)+' 的'+label
      }
      if(!label)throw Error('Missing law title '+kind+' '+g.type)
      const local=task.components.laws??={}
      local[kind]={label,type:g.type,term:g.term,constant:true,arity,...(g.axioms?{axioms:g.axioms}:{})}
      replace.set(g.id,{kind,arity})
    }
    if(!replace.size)continue
    const original=task.inputs
    for(const item of [task,...(task.additionalCases||[])]){
      item.inputs=item.inputs.filter(g=>{
        if(!replace.has(g.id))return true
        const first=original.find(x=>x.id===g.id)
        if(first.term!==g.term||first.type!==g.type)throw Error('Case-specific rule '+level.id)
        return false
      }).map((g,i)=>{
        renumber.set(g.id,'s'+i)
        return {...g,id:'s'+i}
      })
    }
    for(const key of boards)task[key]=pack(task[key],replace,renumber)
    // A complete result needs no new argument. Keep its proof term and the
    // source goal on a real terminal. Append it to preserve every other pin.
    const laws=task.components.laws
    for(const [kind,law] of Object.entries(laws||{})){
      if(law.arity||citedResults(law.term).next().done)continue
      const {type,term,label,axioms}=law
      for(const item of [task,...task.additionalCases||[]]){
        item.inputs.push({id:'s'+item.inputs.length,role:'constant',type,term,label,priorRule:kind,...(axioms?{axioms}:{})})
      }
      delete laws[kind]
    }
    if(laws&&!Object.keys(laws).length)delete task.components.laws
    for(const key of boards)task[key]=resultInputs(task[key],task.inputs)
  }
}
