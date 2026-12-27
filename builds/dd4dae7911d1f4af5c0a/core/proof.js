import {ops} from './workshop/operators.js'
import {checkWorkshop} from './workshop/experiment.js'
import {compute} from './computation.js'
import {signature,instantiate} from './signatures.js'
import {lower,annotate,localId} from './proof-ir.js'
import {parse,show,equivalence} from './type-text.js'
import {preview} from './lean-preview.js'
export {localId}
import {component} from './components.js'

// Closed teaching fragment. Only the given terms and typed constructors below can produce a proof.
// Keep the checker and Lean source in canonical notation.
const logicText=(t,precedence=0)=>show(t,precedence,{left:1600,logic:true})
export function displayType(text){
  // Encyclopedia examples may use prose, untyped quantifiers, or explicitly
  // show both sides of the abbreviation. Only parse canonical type strings.
  if(text.includes('≡')||/[∀∃](?! [^\s,]+ : )/.test(text))return text
  if(!/\b(?:True|False)\b(?!\.)/.test(text)&&!(text.includes('→')&&/\)\s*∧\s*\(/.test(text)))return text
  return logicText(parse(text))
}
// Unfold only the outer negation, preserving nested negations and grouping.
export function negationArrow(text){
  if(!text?.endsWith('→ False'))return ''
  const t=parse(text)
  return t.op==='→'&&t.right.text==='False'?logicText(t.left,2)+' → ⊥':''
}
export function equivalenceArrows(text){
  if(!text?.includes('∧')||!text.includes('→')||text.includes('≡')||/[∀∃](?! [^\s,]+ : )/.test(text))return ''
  const pair=equivalence(parse(text))
  if(!pair)return ''
  const [a,b]=pair.map(side=>logicText(side,4))
  return '('+a+' → '+b+') ∧ ('+b+' → '+a+')'
}
// Metavariables belong to a single inference pass. Share each one across fan-out.
function unify(a,b,isProp){
  const changes=[]
  function contains(t,m,seen=new Set()){
    if(seen.has(t))return false
    seen.add(t)
    if(t.link)return contains(t.link,m,seen)
    if(t.text)return t===m
    return contains(t.dom||t.left,m,seen)||contains(t.body||t.right,m,seen)
  }
  function match(x,y){
    if(x===y)return true
    if(x.link)return match(x.link,y)
    if(y.link)return match(x,y.link)
    if(x.op==='meta'){
      if(y.op==='meta'&&x.prop&&!y.prop)return match(y,x)
      if((x.prop&&!isProp(y))||contains(y,x))return false
      changes.push(x)
      x.link=y
      return true
    }
    if(y.op==='meta')return match(y,x)
    if(x.op!==y.op)return false
    if(x.text)return x.text===y.text
    if(x.body){
      if(!match(x.dom,y.dom))return false
      if(x.name===y.name)return match(x.body,y.body)
      // Compare fully specified binders under the same fresh name. Do not
      // let a temporary bound variable escape into an unresolved slot.
      if(/[?…]/.test(show(x.body)+show(y.body)))return false
      let name='bound'
      while(occurs(x.body,name)||occurs(y.body,name))name+='1'
      return match(substitute(x.body,x.name,name),substitute(y.body,y.name,name))
    }
    return match(x.left,y.left)&&match(x.right,y.right)
  }
  if(match(a,b))return true
  for(const m of changes)delete m.link
  return false
}
const occurs=(t,x)=>show(t).split(/[^\p{L}\p{N}_]/u).includes(x)
function substitute(t,x,value,reserved){
  if(t.link)return substitute(t.link,x,value,reserved)
  if(t.op==='meta')return t
  if(t.text)return t.text===x?(typeof value==='string'?{op:'atom',text:value}:value):t
  if(t.body){
    const dom=substitute(t.dom,x,value,reserved)
    if(t.name===x)return {...t,dom}
    // Specializing ∀ y, ∀ x, R x y at x must leave the supplied x free.
    let {name,body}=t
    const arg=typeof value==='string'?{op:'atom',text:value}:value
    // A missing argument may later be inferred to be any in-scope name.
    // Rename before specialization, while its identity is still unknown.
    const captures=n=>occurs(arg,n)||arg.op==='meta'&&reserved?.has(n)
    if(captures(name)&&occurs(body,x)){
      let i=1
      while(occurs(body,name)||captures(name)||name===x)name=t.name+sub(++i)
      body=substitute(body,t.name,name)
    }
    return {...t,name,dom,body:substitute(body,x,value,reserved)}
  }
  const left=substitute(t.left,x,value,reserved),right=substitute(t.right,x,value,reserved)
  // Only a typed, wired predicate can introduce this temporary abstraction.
  // Reduce each use at its own argument, avoiding capture under quantifiers.
  if(t.op==='pred'&&left.op==='λ')return substitute(left.body,left.name,right,reserved)
  return {...t,left,right}
}

const join=(op,left,right)=>({op,left,right})

const application=(fn,arg)=>join('pred',fn,arg)
const dataFunctions={
  minN:'min',maxN:'max',absI:'Int.natAbs',topQ:'Rat.num',bottomQ:'Q.den',
  ratio:'Q.frac',invQ:'Rat.inv',succ:'Nat.succ',predNat:'Nat.pred',
  flip:'Bool.not',boolAnd:'Bool.and',boolOr:'Bool.or',identity:'id'
}
const operations={
  eqBit:'=',equalN:'=',lessN:'<',atMost:'≤',pAnd:'∧',pOr:'∨',pIf:'→',
  plusI:'+',timesI:'*',plusQ:'+',timesQ:'*',divQ:'/',subN:'-',addNat:'+',mulNat:'*',powNat:'^'
}
const literals={pTrue:'True',pFalse:'False',zero:'0',one:'1',oneQ:'1',low:'false',high:'true'}
function objectTerm(kind,id,args){
  const [x,y]=args
  if(literals[kind])return parse(literals[kind])
  if(operations[kind])return join(operations[kind],x,y)
  if(dataFunctions[kind])return args.reduce(application,parse(dataFunctions[kind]))
  if(kind==='pIff')return join('∧',join('→',x,y),join('→',y,x))
  if(kind==='pNot')return join('→',x,parse('False'))
  if(kind==='twice')return x.text==='1'?parse('2'):join('+',x,x)
  if(kind==='halfN')return join('/',x,parse('2'))
  if(kind==='testWire')return x
  if(kind==='app')return application(x,y)
  // Keep opaque values distinct when there is no first-order notation.
  return {op:'atom',text:'⟨'+id+'⟩'}
}

export function starter(lesson){
  return structuredClone(lesson.start)
}
export function validate(board,lesson){
  const {nodes,links,pos,uid}=board||{}
  const task=lesson.cases[0]
  if(!Array.isArray(nodes)||nodes.length>48||!Number.isSafeInteger(uid)||uid<0||uid>100000||!links||!pos||Array.isArray(pos)||Array.isArray(links))return false
  const initial=lesson.start.nodes
  if(!lesson.deletable&&initial.some(n=>!nodes.some(v=>v?.id===n.id&&v.kind===n.kind)))return false
  if(!lesson.canAdd&&nodes.some(n=>!initial.some(v=>v.id===n?.id&&v.kind===n.kind)))return false
  const outs=new Set(task.given.map((_,i)=>'s'+i)),ins=new Set(task.goals.map((_,i)=>'t'+i+'.0'))
  for(const node of nodes){
    if(!node||typeof node.id!=='string'||!lesson.tools.includes(node.kind)||!/^p(0|[1-9]\d*)$/.test(node.id)||+node.id.slice(1)>=uid||outs.has(node.id))return false
    if(node.positions!==undefined&&(node.kind!=='subst'||!Array.isArray(node.positions)||
      !node.positions.length||node.positions.length>128||new Set(node.positions).size!==node.positions.length||
      node.positions.some(i=>!Number.isInteger(i)||i<0||i>=128)))return false
    outs.add(node.id)
    if(node.kind==='bind')outs.add(localId(node.id))
    component(node.kind,task)[3].forEach((_,i)=>ins.add(node.id+'.'+i))
  }
  if(Object.entries(links).some(([k,v])=>!ins.has(k)||!outs.has(v)))return false
  if(Object.values(pos).some(layout=>!layout||Object.entries(layout).some(([id,xy])=>!outs.has(id)&&!ins.has(id+'.0')||!Array.isArray(xy)||xy.length!==2||!xy.every(n=>Number.isFinite(n)&&Math.abs(n)<=5000))))return false
  const dependencies=upstream(links)
  return nodes.every(n=>!loop(links,n.id,n.id,true,dependencies))&&!escapesScope(board,dependencies)
}
// Theorems can take more than two object parameters. Cycle and scope
// checks must follow every socket, including gaps on unfinished cards.
function upstream(links){
  const graph=new Map()
  for(const [key,source] of Object.entries(links)){
    const owner=key.slice(0,key.indexOf('.'))
    if(!graph.has(owner))graph.set(owner,[])
    graph.get(owner).push(source)
  }
  return graph
}
export function loop(links,src,to,ignoreFirst=false,graph=upstream(links)){
  const seen=new Set()
  function visit(id,check=true){
    if(check&&id===to)return true
    if(!id||seen.has(id))return false
    seen.add(id)
    return graph.get(id)?.some(other=>visit(other))??false
  }
  return visit(src,!ignoreFirst)
}
// Every wire joins a conclusion to a premise. Constraints travel both ways,
// but only a wired, checked term can discharge a premise.
const sub=n=>String(n).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])
const deref=t=>t.link?deref(t.link):t

// Compute free variables through the connected proof DAG; a binder discharges
// only its own variable. Unfinished, unattached fragments are allowed.
export function escapesScope({links,nodes},graph=upstream(links)){
  const memo=new Map(),binders=new Set(nodes.filter(n=>n.kind==='bind').map(n=>n.id))
  function free(id){
    if(!id||id[0]==='s')return []
    if(id[0]==='l')return [id]
    if(memo.has(id))return memo.get(id)
    const vars=new Set()
    memo.set(id,vars)
    for(const src of graph.get(id)||[])for(const key of free(src))vars.add(key)
    if(binders.has(id))vars.delete(localId(id))
    return vars
  }
  return Object.entries(links).some(([k,v])=>k.startsWith('t')&&[...free(v)].length)
}
export function infer(board,task){
  return checkGraph(lower(board,task))
}
// Internal graph from trusted course data and the validated workbench only.
// Exported annotations are never loaded as evidence.
export function checkGraph(task){
  return solve(task,false)
}
// Include conflicts hidden by unfinished inputs, but skip proof rendering and behavioural checks.
export function typeConflicts(board,task){
  return solve(lower(board,task),true)
}
function solve(task,conflictsOnly){
  if(task.format!=='qed.proof'||task.version!==1)throw Error('Unsupported proof format')
  const values={},ports={},locals={},counts={},defs=new Map(),errors={},pending=[]
  const goals=task.goals.map(g=>parse(g.statement))
  const fresh=(prefix,prop=false)=>({op:'meta',prop,text:'?'+prefix+sub(counts[prefix]=(counts[prefix]||0)+1)})
  const prop=()=>fresh('P',true),type=()=>fresh('A'),item=()=>fresh('x')
  const contextText=task.context||''
  const declared=new Set([...contextText.matchAll(/\(([^():]+) : Type\)/g)].flatMap(m=>m[1].split(' ')))
  for(const input of task.given)if(input.trial)declared.add(input.type)
  function isProp(t){
    t=deref(t)
    // The codomain determines whether a dependent function proves a proposition.
    if(t.op==='→'||t.op==='∀')return isProp(t.body||t.right)
    if(t.op==='pred'&&['Option','List','Set','Finset','Fin','ZMod','Polynomial'].includes(t.left.text))return false
    return t.op!=='atom'||(!declared.has(t.text)&&!['Nat','Int','Rat','Real','Complex','Bool','String','Prop','Type','Type 1','Q.Body'].includes(t.text))
  }
  const bad=(msg,id,empty=false)=>({msg,id,empty})
  function constrain(a,b,id){
    if(!unify(a,b,isProp))errors[id]??=bad('类型不匹配，需要 '+logicText(a)+'，收到 '+logicText(b)+'。',id)
  }
  function source(id,term,ty,local){
    values[id]={term,ty,scope:new Set(local?[id]:[])}
  }
  task.given.forEach((v,i)=>{
    const id='s'+i
    source(id,v.term,parse(v.type),v.local)
    if(v.blocked)Object.assign(values[id],bad(v.blocked,id))
  })
  const names=new Set(task.given.map(t=>t.term))
  for(const node of task.nodes){
    const {id,op,positions,binds}=node
    if(node.blocked)errors[id]=bad(node.blocked,id)
    const kind=binds?.startsWith('s')?'bind'+binds.slice(1):op
    const parameter=kind==='bind'?type():null
    const inputs=node.args.map((src,i)=>({src,key:id+'.'+i,ty:parameter?fresh('B'):type()}))
    const d={node,id,kind,inputs,positions,out:type()}
    defs.set(id,d)
    if(kind==='bind'){
      const key=binds
      let name='x',index=1
      while(names.has(name)||contextText.split(/\W+/).includes(name))name='x'+sub(++index)
      names.add(name)
      source(key,name,parameter,true)
      d.local=key
      locals[key]={owner:id,name}
    }else if(kind.startsWith('bind'))d.local=binds
  }
  function output(id){return values[id]?.ty||defs.get(id)?.out}
  for(const d of defs.values()){
    d.schema=signature(d.kind,task)
    if(d.schema.deferred){
      pending.push(d)
      continue
    }
    const instance=instantiate(d.schema,fresh)
    d.out=ops[d.kind]?.theorem&&!d.inputs.length?parse(ops[d.kind].out):instance.out
    // A trial is attached to this exact source. Equal types alone never
    // authorize the use of a pre-checked fact about a different instance.
    if(d.kind==='probe'&&d.inputs[0].src){
      const source=task.given.find(g=>g.id===d.inputs[0].src)
      if(source?.trial){
        d.out=parse(source.trial.type)
        d.detail=source.trial.detail
      }else errors[d.id]=bad('请直接接入标有“可检验”的项。',d.id)
    }
    d.domains=instance.domains
    d.domain=instance.domain
    instance.inputs.forEach((p,i)=>Object.assign(d.inputs[i],p))
  }
  // First-order terms can constrain their consumers even with other sockets open.
  const objects=new Map()
  function object(id){
    if(!id)return
    if(values[id]?.term)return parse(values[id].term)
    if(objects.has(id))return objects.get(id)
    objects.set(id,null)
    const {kind,inputs}=defs.get(id)
    const args=inputs.map(p=>object(p.src))
    if(!args.every(Boolean))return
    const term=objectTerm(kind,id,args)
    // Do not expand a shared output into an exponentially large predicate.
    if(show(term).includes('…')){
      errors[id]=bad('表达式太长，请减少重复嵌套。',id)
      return
    }
    objects.set(id,term)
    return term
  }
  // Let the goal and the consumer constrain both ends before checking local uses.
  const localUses=[]
  function connect(input,id){
    const src=input.src
    constrain(input.ty,output(src),id)
    const term=input.item&&object(src)
    if(term)constrain(input.item,term,id)
  }
  for(const {id,inputs} of defs.values())for(const input of inputs){
    if(!input.src)continue
    if(locals[input.src])localUses.push({input,id})
    else connect(input,id)
  }
  goals.forEach((g,i)=>{
    const src=task.goals[i].root
    if(src)constrain(g,output(src),'t'+i)
  })
  // Objects in predicates and equalities must respect the function domain even when
  // their declarations live in the implicit context rather than on the canvas.
  const env=new Map()
  for(const [,ids,ty] of contextText.matchAll(/\(([^():]+) : ([^()]+)\)/g))
    for(const id of ids.split(' '))env.set(id,parse(ty))
  for(const v of Object.values(values))env.set(v.term,v.ty)
  function termType(t){
    t=deref(t)
    if(t.op==='atom'){
      const ascription=t.text.match(/^\d+ : (Nat|Int|Rat|Real|Complex)$/)
      return ascription?parse(ascription[1]):env.get(t.text)
    }
    if(['+','-','*','/','%','^'].includes(t.op))return termType(t.left)||termType(t.right)
    if(t.op==='pred'){
      const f=termType(t.left)
      if(f&&deref(f).op==='→')return deref(f).right
    }
  }
  // Defer unknown signatures so nesting and node placement order are independent.
  function abstractionType(d){
    const local=values[d.local],body=deref(d.inputs[0].ty)
    if(dependsOn(body,local.term))return {op:'∀',name:local.term,dom:local.ty,body}
    const bindings=new Map([[d.schema.out.left,local.ty],[d.schema.inputs[0].type,body]])
    return instantiate(d.schema,fresh,bindings).out
  }
  function dependsOn(t,name,seen=new Set()){
    t=deref(t)
    if(seen.has(t))return false
    seen.add(t)
    if(t.text)return t.text===name
    if(t.body)return dependsOn(t.dom,name,seen)||t.name!==name&&dependsOn(t.body,name,seen)
    return dependsOn(t.left,name,seen)||dependsOn(t.right,name,seen)
  }
  // Read a unary family, or several families carried together. Only the
  // index at the end of a successor chain varies. In particular, a zero
  // inside a parameter of the predicate must stay fixed.
  function indexedFamily(type,from,to){
    function index(t){
      t=deref(t)
      if(t.text===from)return to
      if(t.op!=='pred'||deref(t.left).text!=='Nat.succ')return
      const inner=index(t.right)
      if(inner)return application(t.left,inner)
    }
    const body=deref(type)
    // A wired universal goal fixes *all* occurrences of its index. Inferring
    // a motive backwards from a zero case would incorrectly bind every zero.
    if(from!=='0'&&['=','→'].includes(body.op)&&dependsOn(body,from))
      return substitute(body,from,to,env)
    if(body.op==='∧'){
      const left=indexedFamily(body.left,from,to),right=indexedFamily(body.right,from,to)
      if(left&&right)return join('∧',left,right)
    }
    if(body.op!=='pred'||from!=='0'&&dependsOn(body.left,from))return
    const arg=index(body.right)
    if(arg)return application(body.left,arg)
  }
  // Infer the invariant from a step or a fully specified starting pair.
  function inductionGoal(kind,a,b){
    const step=deref(kind==='strong'?a.ty:b.ty)
    if(step.op==='∀'&&show(step.dom)==='Nat'){
      const arrow=deref(step.body)
      if(arrow.op==='→'){
        const body=deref(kind==='strong'?arrow.right:arrow.left)
        if(indexedFamily(body,step.name,parse(step.name)))return {...step,body}
      }
    }
    if(kind!=='induction')return
    let name='n',serial=1
    while(dependsOn(a.ty,name))name='n'+sub(++serial)
    const body=indexedFamily(a.ty,'0',parse(name))
    if(body)return {op:'∀',name,dom:parse('Nat'),body}
  }
  // Propagate evidence back through connected components before guessing an
  // arrow for an untyped abstraction or application.
  function inferFromInputs({id,kind,inputs,out}){
    const [a,b]=inputs
    if(kind==='unpack'){
      if(deref(a.ty).op!=='meta')return false
      const rule=deref(b.ty)
      if(rule.op!=='∀')return false
      const body=deref(rule.body)
      if(body.op!=='→'||dependsOn(body.right,rule.name))return false
      constrain(a.ty,{...rule,op:'∃',body:body.left},id)
      return deref(a.ty).op!=='meta'
    }
    if(deref(out).op!=='meta')return false
    if(kind==='induction'||kind==='strong'){
      const goal=inductionGoal(kind,a,b)
      if(!goal)return false
      constrain(out,goal,id)
    }else if(kind==='witness'){
      const proof=deref(b.ty)
      if(proof.op!=='pred'||proof.left.op!=='atom')return false
      const family=termType(proof.left)
      const dom=termType(proof.right)||(family?.op==='→'&&family.left)
      const witness=object(a.src)
      if(!dom||a.src&&(!witness||show(witness)!==show(proof.right)))return false
      const name=occurs(proof.left,'x')?'y':'x'
      constrain(out,{op:'∃',name,dom,body:join('pred',proof.left,parse(name))},id)
    }
    return deref(out).op!=='meta'
  }
  function existential(d,e,arg){
    const {out,inputs}=d.schema
    const variable=(out.op==='∃'?out:inputs[0].type).variable
    const bindings=new Map([[variable,parse(e.name)],[variable.domain,e.dom]])
    if(arg)bindings.set(inputs[0].item,arg)
    else bindings.set(out,d.out)
    return instantiate(d.schema,fresh,bindings,value=>substitute(e.body,e.name,value,env))
  }
  function resolve(d,fallback){
    const {id,kind,inputs,out}=d,[a,b]=inputs,t=deref(out)
    if(kind==='app'){
      const f=deref(a.ty)
      if(f.op==='∀'){
        constrain(f.dom,b.ty,id)
        b.item=object(b.src)||item()
        const node=defs.get(b.src)
        let value=b.item
        if(f.dom.op==='→'&&f.dom.right.text==='Prop'&&node?.kind==='bind'){
          const body=object(node.inputs[0].src)
          if(body)value={op:'λ',name:values[node.local].term,dom:f.dom.left,body}
        }
        constrain(out,substitute(f.body,f.name,value,env),id)
      }else{
        if(f.op==='meta'&&!fallback)return false
        // An unresolved proof applied to an object may be universal.
        // Its body cannot be recovered by guessing a nondependent arrow.
        const universal=['induction','strong'].includes(defs.get(a.src)?.kind)
        if(f.op==='meta'&&(universal||!isProp(b.ty)&&isProp(out)&&(f.prop||locals[a.src]&&t.op!=='meta')))
          errors[id]=bad('还需要确定全称命题。',id,true)
        else{
          const bindings=new Map([[d.schema.inputs[1].type,b.ty],[d.schema.out,out]])
          constrain(instantiate(d.schema,fresh,bindings).inputs[0].ty,f,id)
        }
      }
    }else if(kind==='unpack'){
      const e=deref(a.ty)
      if(e.op==='meta'&&!fallback)return false
      if(e.op!=='∃')errors[id]=bad('需要存在命题的证明。',id,e.op==='meta')
      else{
        constrain(out,prop(),id)
        constrain(b.ty,existential(d,e).inputs[1].ty,id)
      }
    }else if(kind==='strong'||kind==='induction'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∀'||show(t.dom)!=='Nat'||!indexedFamily(t.body,t.name,parse(t.name)))
        errors[id]=bad(kind==='strong'?'强归纳需要自然数上的全称目标。':'需要形如 ∀ n : Nat, P n 的目标。',id,t.op==='meta')
      else{
        const bindings=new Map([[d.schema.out.variable,parse(t.name)]])
        const step=instantiate(d.schema,fresh,bindings,arg=>indexedFamily(t.body,t.name,arg))
        step.inputs.forEach((p,i)=>constrain(inputs[i].ty,p.ty,id))
      }
    }else if(kind==='witness'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∃'){
        errors[id]=bad('请先为「给出见证」指定要证明的存在命题。',id,t.op==='meta')
      }else{
        a.item=object(a.src)||item()
        const proof=existential(d,t,a.item)
        proof.inputs.forEach((p,i)=>constrain(p.ty,inputs[i].ty,id))
      }
    }else{
      const local=values[d.local]
      if(t.op==='meta'){
        if(!fallback)return false
        constrain(out,abstractionType(d),id)
      }else if(t.op==='∀'||t.op==='→'){
        constrain(t.dom||t.left,local.ty,id)
        const body=t.body?substitute(t.body,t.name,local.term):t.right
        constrain(body,a.ty,id)
      }else d.rejectedType=t
    }
    return true
  }
  const substitutions=[...defs.values()].filter(d=>d.kind==='subst')
  // Follow the proposition wire only. A fork has no unique target to guide us.
  const nextSubstitution=new Map()
  for(const d of substitutions){
    const src=d.inputs[1].src
    if(src)nextSubstitution.set(src,nextSubstitution.has(src)?null:d)
  }
  function chainTarget(d){
    const seen=new Set()
    while(d&&!seen.has(d.id)&&deref(d.out).op==='meta'){
      seen.add(d.id)
      d=nextSubstitution.get(d.id)
    }
    if(d&&!/[?…]/.test(show(d.out)))return deref(d.out)
  }
  function propagateSubstitution(d){
    const [eq,proof]=d.inputs,rel=deref(eq.ty)
    const endpoints=[rel.left,rel.right],sides=[proof.ty,d.out]
    // A reflexive premise shares one item across both sides. Wiring it
    // before supplying the item must preserve the backward requirement.
    const original=deref(proof.ty),goal=deref(d.out)
    const openRefl=original.op==='='&&deref(original.left).op==='meta'&&deref(original.left)===deref(original.right)
    // An unfinished substitution can receive the same requirement as an
    // empty socket. Leave shared outputs and supplied premises to forward inference.
    const upstream=defs.get(proof.src)
    const openSubst=upstream?.kind==='subst'&&nextSubstitution.get(proof.src)===d&&upstream.inputs.some(p=>!p.src)
    const openProof=original.op==='meta'&&(!proof.src||openSubst)
    if((openRefl||openProof)&&!/[?…]/.test(show(rel)+show(goal))){
      const to=show(rel.right)
      function reverse(node){
        const t=deref(node)
        if(show(t)===to)return rel.left
        if(t.text||t.body)return t
        return {...t,left:reverse(t.left),right:reverse(t.right)}
      }
      const required=reverse(goal)
      // Reversing all occurrences is only a hint. A supplied premise may
      // already contain some of them unchanged, leaving a different choice.
      if(openSubst&&upstream.inputs[1].src){
        const premise=upstream.inputs[1].ty
        if(/[?…]/.test(show(premise))||possibleRewrites(premise,required)?.size===0)return false
      }
      return unify(proof.ty,required,isProp)
    }
    // A consumer such as transitivity can supply an equality with one or
    // both endpoints still open. Propagate changes inside that equality too.
    const before=show(goal)
    if(before.includes('?')&&!/[?…]/.test(show(rel)+show(original))){
      transport(d)
      return show(d.out)!==before
    }
    const unknown=[...endpoints,...sides].filter(t=>deref(t).op==='meta')
    if(!unknown.length)return false
    for(const i of [0,1]){
      const source=deref(sides[i])
      if(source.op!=='pred'||deref(source.left).op!=='atom'||deref(source.right).op!=='atom')continue
      const arg=deref(source.right)
      if(deref(endpoints[i]).op==='meta')constrain(endpoints[i],arg,d.id)
      if(show(endpoints[i])===show(arg)&&deref(sides[1-i]).op==='meta')
        constrain(sides[1-i],join('pred',source.left,endpoints[1-i]),d.id)
    }
    return unknown.some(t=>deref(t).op!=='meta')
  }
  while(pending.length||localUses.length||substitutions.length){
    const n=pending.length
    for(let i=pending.length-1;i>=0;i--)if(resolve(pending[i],false))pending.splice(i,1)
    if(pending.length===n){
      if(localUses.length){
        for(const {input,id} of localUses)connect(input,id)
        localUses.length=0
        continue
      }
      if(substitutions.some(propagateSubstitution))continue
      if(!pending.length)break
      // An explicit handler supplies a binder name that a witness cannot infer.
      if(pending.some(d=>d.kind==='unpack'&&inferFromInputs(d))||pending.some(inferFromInputs))continue
      // The handler's conclusion is fixed even if its witness type is still open.
      const open=pending.find(d=>d.kind==='unpack'&&!d.inputs[0].src&&d.inputs[1].src&&deref(d.inputs[1].ty).op==='meta')
      if(open){
        const rule=open.inputs[1]
        // An inferred witness cannot capture a parameter of the conclusion.
        let name='x',index=1
        while(dependsOn(open.out,name))name='x'+sub(++index)
        constrain(rule.ty,existential(open,{name,dom:type(),body:prop()}).inputs[1].ty,open.id)
        if(deref(rule.ty).op!=='meta')continue
      }
      // A completed inner body may reveal a dependency on an outer parameter.
      // Keep the outer binder open until the inner proof has a type.
      let i=pending.findIndex(d=>d.local&&!/[?…]/.test(show(d.inputs[0].ty)))
      if(i<0)i=pending.findIndex(d=>d.local&&!pending.some(e=>e.local&&e.id===d.inputs[0].src))
      if(i<0)i=pending.findIndex(d=>d.kind==='app')
      resolve(pending.splice(Math.max(0,i),1)[0],true)
    }
  }
  // Derive the mathematical reading from the settled signature, not the level.
  for(const d of defs.values()){
    // Keep the consumer's requirement separate from the function it rejected.
    // Local inputs have settled now, so the body can supply the result type.
    if(d.rejectedType){
      d.out=abstractionType(d)
      errors[d.id]=bad('类型不匹配，需要 '+logicText(d.rejectedType)+'，收到 '+logicText(d.out)+'。',d.id)
    }
    const ty=deref(d.out)
    if(d.kind==='bind'){
      const l=locals[d.local],local=values[d.local],domain=deref(local.ty)
      l.role=ty.op==='∀'?'arbitrary':ty.op==='→'&&(domain.op==='meta'?domain.prop:isProp(domain))?'assumption':'parameter'
      if(l.role==='assumption'){
        let h='h',i=1
        while(names.has(h)||contextText.split(/\W+/).includes(h))h='h'+sub(++i)
        names.add(h)
        local.term=l.name=h
      }
    }
    if(d.kind==='app'){
      const f=deref(d.inputs[0].ty)
      if(f.op==='∀')d.rule='代入特例'
      else if(f.op==='→'&&!show(f).includes('?')&&isProp(f.left)&&isProp(f.right)){
        d.rule=d.inputs[0].src&&deref(f.right).text==='False'?'导出矛盾':'应用条件'
      }
    }
  }
  // Every changed branch must admit the same directed rewrite. An unchanged
  // branch imposes no restriction, even when it contains the replaced term.
  function possibleRewrites(a,b){
    a=deref(a);b=deref(b)
    const before=show(a),after=show(b)
    if(before===after)return null
    const changes=new Set()
    if(a.op===b.op&&a.left&&b.left){
      const left=possibleRewrites(a.left,b.left),right=possibleRewrites(a.right,b.right)
      for(const pair of left??right??[])if(!right||right.has(pair))changes.add(pair)
    }
    // A compound object can itself be one endpoint of an equality.
    if(!['=','≤','<','∣','∈','⊆','≠','∧','∨','→','∀','∃'].includes(a.op))changes.add(JSON.stringify([before,after]))
    return changes
  }
  // Infer one motive for both propositions. Substitution never crosses a binder.
  function transport(d){
    const [eq,proof]=d.inputs,rel=deref(eq.ty)
    const from=show(rel.left),to=show(rel.right)
    if(from.includes('?')||to.includes('?')){
      if(!eq.src&&proof.src&&!/[?…]/.test(show(proof.ty)+show(d.out))&&possibleRewrites(proof.ty,d.out)?.size===0)
        errors[d.id]=bad('一次等量代换只能用同一个等式，沿同一方向替换。',d.id)
      return
    }
    const selected=d.positions
    let name='w'
    while(occurs(proof.ty,name)||occurs(d.out,name)||names.has(name))name+='1'
    if(!show(proof.ty).includes('?')){
      // Number matching subterms in reading order. Occurrences are structural,
      // so x never matches x₂ and replacement never crosses a binder.
      let count=0
      function rewrite(node,replacement,target){
        const t=deref(node)
        if(show(t)===from){
          if(target&&show(target)===from)return t
          const i=count++
          if(!replacement)return {op:'atom',text:'§'+i+'§'}
          return !selected||selected.includes(i)?replacement:t
        }
        if(t.text||t.body)return t
        const aligned=target&&deref(target).op===t.op?deref(target):null
        return {...t,left:rewrite(t.left,replacement,aligned?.left),right:rewrite(t.right,replacement,aligned?.right)}
      }
      const template=show(rewrite(proof.ty))
      if(count>0&&count<=128)d.sites={from,to,count,template,selected}
      if(selected?.some(i=>i>=count)){
        errors[d.id]=bad('原命题已变化，请重新选择替换位置。',d.id)
        return
      }
      // Replacing a term by itself leaves no visible difference to infer from.
      // Use the selected sites directly and keep the actual result on the output.
      if(from===to){
        if(!unify(d.out,proof.ty,isProp)){
          errors[d.id]=bad('类型不匹配，需要 '+logicText(d.out)+'，收到 '+logicText(proof.ty)+'。',d.id)
          d.actualOutput=proof.ty
          return
        }
        count=0
        d.motive={name,body:rewrite(proof.ty,parse(name))}
        return
      }
      if(d.sites&&(selected||show(d.out).includes('?'))){
        const partial=deref(d.out).op!=='meta'
        // Keep occurrences that survive unchanged in the final goal. Each
        // intermediate result still has to pass the usual motive check.
        const needsChoice=!selected&&!partial&&count>1
        const target=needsChoice?chainTarget(d):null
        // A wire to another open substitution does not select all sites.
        // Keep the proposition open until a goal or a manual choice resolves it.
        if(needsChoice&&!target){
          d.sites.pending=true
          return
        }
        count=0
        const result=rewrite(proof.ty,rel.right,target)
        if(target&&!count){
          d.sites.pending=true
          return
        }
        if(partial&&!selected&&count>1){
          // With several possible sites, only fill branches that no choice
          // of occurrences can change. Leave the rest to the consumer.
          function fixed(original,rewritten,expected){
            const a=deref(original),b=deref(rewritten),t=deref(expected)
            if(show(a)===show(b))return a
            if(show(a)===from||a.op!==t.op||!a.left)return t
            return join(a.op,fixed(a.left,b.left,t.left),fixed(a.right,b.right,t.right))
          }
          constrain(d.out,fixed(proof.ty,result,d.out),d.id)
        }else constrain(d.out,result,d.id)
      }
    }
    if([proof.ty,d.out].some(t=>show(t).includes('?')))return
    function motive(a,b){
      a=deref(a);b=deref(b)
      if(show(a)===show(b))return a
      if(show(a)===from&&show(b)===to)return parse(name)
      if(a.op!==b.op||a.body||a.text)return null
      const l=motive(a.left,b.left),r=motive(a.right,b.right)
      return l&&r?join(a.op,l,r):null
    }
    const m=motive(proof.ty,d.out)
    if(!m)errors[d.id]=bad('只有沿已知等式方向替换的部分可以改变。',d.id)
    else d.motive={name,body:m}
  }
  for(const d of defs.values()){
    for(const [term,domain] of d.domains||[]){
      const ty=termType(term)
      if(ty)constrain(domain,ty,d.id)
    }
    if(d.schema.allowed){
      const settled=deref(d.domain)
      if(settled.op!=='meta'&&!d.schema.allowed.includes(show(settled)))
        errors[d.id]=bad(d.schema.error,d.id)
    }
  }
  const active=new Set()
  function read(id){
    if(values[id])return values[id]
    if(active.has(id))return bad('线路形成了循环。',id)
    active.add(id)
    const d=defs.get(id),{kind,inputs,out}=d
    const args=inputs.map(p=>p.src?read(p.src):null)
    const scope=new Set(args.flatMap(a=>[...(a?.scope||[])]))
    const v={ty:out,scope,rule:d.rule}
    if(d.detail)v.detail=d.detail
    if(d.local)scope.delete(d.local)
    let issue=args.find(a=>a?.msg&&!a.empty)||errors[id]||args.find(a=>a?.msg)
    if(kind==='subst'&&args.includes(null)&&!issue){transport(d);issue=errors[id]}
    if(!issue&&args.includes(null))issue=bad(component(kind,task)[0]+'还有未满足的输入。',id,true)
    if(!issue){
      if(kind==='subst'){
        transport(d)
        if(!d.motive)errors[id]??=bad(d.sites?.pending?'请连接目标或选择替换位置。':'还需要确定等式两端和替换后的目标。',id,true)
      }
      // Bound expanded work independently of how a backend prints it.
      v.cost=1+args.reduce((sum,arg)=>sum+(arg.cost||1),0)
      issue=errors[id]
      if(v.cost>1600||show(out).length>750)issue=bad('表达式太长，请减少重复嵌套。',id)
    }
    if(d.actualOutput)v.ty=d.actualOutput
    if(d.rejectedType||d.actualOutput)v.outputConflict=true
    if(d.sites)v.sites=d.sites
    if(issue)Object.assign(v,bad(issue.msg,issue.id,issue.empty))
    active.delete(id)
    return values[id]=v
  }
  for(const id of defs.keys())read(id)
  const conflicts={}
  for(const [id,error] of Object.entries(errors)){
    // A downstream error inherited from a broken premise belongs upstream.
    const source=id.startsWith('t')?values[task.goals[+id.slice(1)].root]:values[id]
    if(error.empty||source?.msg&&!source.empty&&source.id!==id)continue
    conflicts[id]=values[id]?.outputConflict?'output':'input'
  }
  if(conflictsOnly)return conflicts
  for(const [id,v] of Object.entries(values)){
    v.type=show(v.ty)
    if(locals[id])locals[id].type=v.type
  }
  // A local variable can be shared inside its own body, never exported as a free term.
  function unresolved(id,seen=new Set()){
    if(seen.has(id))return false
    seen.add(id)
    return values[id].type.includes('?')||defs.get(id)?.inputs.some(p=>unresolved(p.src,seen))
  }
  const results=goals.map((g,i)=>{
    const id='t'+i,src=task.goals[i].root,a=values[src],goal=task.goals[i].statement
    if(!a)return {goal,...bad('目标 '+goal+' 还没有接线。',id,true)}
    if(a.msg)return {goal,...a}
    if(a.scope.size)return {goal,...a,...bad('局部变量 '+[...a.scope].map(k=>values[k].term).join('、')+' 超出了作用域。',id)}
    if(errors[id])return {goal,...a,...errors[id]}
    if(unresolved(src))return {goal,...a,...bad('接线中仍有无法确定的类型。',id,true)}
    const computation=task.behavior?compute(task,i):{}
    if(computation.msg)return {goal,...a,...bad(computation.msg,id)}
    return {goal,...a,...computation,pass:true}
  })
  let certificate
  if(task.workshop&&results.every(r=>r.pass)){
    certificate=checkWorkshop(task)
    if(certificate.msg)Object.assign(results[0],bad(certificate.msg,'t0'),{pass:false})
  }
  const ir=annotate(task,values,defs,goals,results)
  const {terms,code}=preview(ir)
  for(const [id,term] of Object.entries(terms))values[id].term=term
  results.forEach((result,i)=>{
    const root=ir.goals[i].root
    if(terms[root])result.term=terms[root]
  })
  let hole=0
  for(const d of defs.values()){
    for(const [i,p] of d.inputs.entries()){
      const src=p.src,v=values[src]
      const expected=show(p.ty)
      const spec=d.schema.inputs[i]
      const fn=['→','∀'].includes(deref(p.ty).op)||spec.type.op==='→'
      const prefix=fn?'f':spec.item||!isProp(p.ty)?'x':'h'
      const serial=++hole
      const name=v?.term||(p.item?show(p.item):prefix==='h'?'?h'+sub(serial):show(fresh(prefix)))
      ports[p.key]={type:expected,name,filled:!!v?.term&&!v.msg,connected:!!src}
      if(spec.item||p.item)ports[p.key].itemIndex=spec.item?.index??1
    }
  }
  // A formula can admit several motives. Preview distinct arguments on independent
  // copies so neither alternative constrains the actual proof graph.
  if(!task.independent)for(const {id,inputs:[eq,proof],out,positions} of substitutions){
    if(eq.src||positions||!ports[eq.key].type.includes('?'))continue
    const reverse=!values[id].type.includes('?')
    const source=reverse?out:proof.ty,other=reverse?proof.ty:out
    if(/[?…]/.test(show(source)))continue
    const refl=reverse&&defs.get(proof.src)?.kind==='refl'&&show(other).includes('?')
    const options=new Map()
    function tryArgument(node,rebuild){
      const t=deref(node)
      if(t.body||options.size===2)return
      if(!t.text){
        if(t.op!=='pred'||deref(t.left).op==='pred')tryArgument(t.left,x=>rebuild({...t,left:x}))
        tryArgument(t.right,x=>rebuild({...t,right:x}))
      }
      // A compound term can supply a single preview, never an extra variable.
      const ty=termType(t)
      if(!ty||['Prop','Type','Type 1'].includes(deref(ty).text))return
      const variable=t.op==='atom'&&!/^(?:true|false|\d+)$/.test(t.text)?t.text:null
      if(options.has(variable)||options.size&&(!variable||options.has(null)))return
      const [rel,target]=structuredClone([deref(eq.ty),other])
      const endpoint=reverse?rel.right:rel.left,replacement=reverse?rel.left:rel.right
      if(!unify(join('=',endpoint,target),join('=',t,rebuild(replacement)),isProp))return
      const option={eq:show(rel),target:show(target)}
      if(refl){
        const item=deref(target).left,domain=termType(item)
        option.item=show(item)+(domain?' : '+show(domain):'')
      }
      options.set(variable,option)
    }
    tryArgument(source,x=>x)
    const result=reverse?ports[proof.key]:values[id]
    for(const [port,key] of [[ports[eq.key],'eq'],[result,'target']]){
      const suggestions=Array.from(options.values(),option=>option[key])
      if(!port.filled&&suggestions.some(text=>text!==port.type))port.suggestions=suggestions
    }
    // A shared output must not inherit just one consumer's alternatives.
    if(refl&&result.suggestions&&task.nodes.filter(n=>n.args.includes(proof.src)).length===1){
      values[proof.src].suggestions=result.suggestions
      ports[proof.src+'.0'].suggestions=Array.from(options.values(),option=>option.item)
    }
  }
  return {ir,values,ports,locals,results,conflicts,code,...(certificate?{certificate}:{}),pass:results.every(r=>r.pass),first:results.find(r=>r.msg&&!r.empty)||results.find(r=>r.msg)}
}

// Axiom constraints are checked on the slice reachable from the goals.
// The offline verifier checks the declared dependencies of every candidate.
export function choiceSource(ir){
  const used=new Set(ir.used)
  return ir.given.find(g=>used.has(g.id)&&(g.classical||g.axioms?.includes('Classical.choice')))||
    ir.nodes.find(n=>used.has(n.id)&&(n.classical||ir.laws?.[n.op]?.axioms?.includes('Classical.choice')||['em','dne'].includes(n.op)))
}

// An exercise may ask for a proof state only. Keep infer().pass strict even then.
export function assess(board,task){
  const proof=infer(board,task)
  if(task.assessment==='noChoice'&&proof.pass){
    const via=choiceSource(proof.ir)
    if(via){
      const name=via.label||via.term||component(via.op,task)[0]
      const msg='类型正确，但「'+name+'」依赖选择公理。请查看依赖，换一条推导。'
      return {...proof,pass:false,first:{id:via.id,msg}}
    }
  }
  if(task.assessment!=='subgoals')return proof
  const results=proof.results.map((r,i)=>{
    const id='t'+i,src=proof.ir.goals[i].root
    const local=src&&proof.locals[localId(src)]
    const body=proof.ports[src+'.0']
    const goal=parse(r.goal)
    if(!local||local.owner!==src||!body||body.connected||!r.empty||
      local.type!==show(goal.dom)||body.type!==show(substitute(goal.body,goal.name,local.name))){
      return {goal:r.goal,id,msg:'请展开全称目标，保留待证明的函数体。'}
    }
    const judgment=local.name+' : '+local.type+' ⊢ '+body.type
    return {goal:r.goal,judgment,pass:true}
  })
  const first=results.find(r=>!r.pass)
  const judgments=results.map(r=>r.judgment).filter(Boolean)
  return {...proof,results,first,judgments,pass:!first}
}

// Keep the visible graph for rendering. Auxiliary proof fixtures never impose
// extra hypotheses on a player's proof of the displayed proposition.
export function assessTask(board,lesson,visible=lesson.cases[0]){
  const report=assess(board,visible)
  if(!report.pass||visible.workshop||lesson.taskKind==='proof')return report
  report.examples=[]
  for(const [i,c] of lesson.cases.entries()){
    const next=c===visible?report:assess(board,c)
    if(!next.pass){
      const goal=next.results.findIndex(r=>!r.pass)
      const error={...report.results[goal],pass:false,id:'t'+goal,msg:'第 '+(i+1)+' 个案例未通过。'+next.first.msg}
      report.results[goal]=error
      report.first=error
      report.pass=false
      break
    }
    report.examples.push(next.results)
  }
  return report
}
