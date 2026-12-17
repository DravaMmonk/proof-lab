import {lower,annotate,localId} from './proof-ir.js'
import {show} from './type-text.js'
import {preview} from './lean-preview.js'
export {localId}
import {component} from './components.js'

// Closed teaching fragment. Only the given terms and typed constructors below can produce a proof.
const strip=s=>{
  while(s.startsWith('(')&&s.endsWith(')')){
    let depth=0,outer=true
    for(let i=0;i<s.length-1;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth){outer=false;break}
    }
    if(!outer) break
    s=s.slice(1,-1)
  }
  return s
}
// Keep the checker and Lean source in canonical notation.
const logicText=(t,precedence=0)=>show(t,precedence,{left:1600,logic:true})
export function displayType(text){
  if(!/\b(?:True|False)\b(?!\.)/.test(text))return text
  return logicText(parse(text))
}
// Unfold only the outer negation, preserving nested negations and grouping.
export function negationArrow(text){
  if(!text?.endsWith('→ False'))return ''
  const t=parse(text)
  return t.op==='→'&&t.right.text==='False'?logicText(t.left,2)+' → ⊥':''
}
function parse(s){
  s=strip(s)
  if(/^id [a-z]\w*$/.test(s))return parse(s.slice(3))
  // Unfold the course definition after entering the enclosing binder.
  const both=s.match(/^Both (\w+) (\w+) (\w+)$/)
  if(both)return join('∧',parse(both[1]+' '+both[3]),parse(both[2]+' '+both[3]))
  if(/^[∀∃]/.test(s)){
    const [,op,name,dom,body]=s.match(/^([∀∃]) (\S+) : (.*?), (.+)$/)
    return {op,name,dom:parse(dom),body:parse(body)}
  }
  for(const op of ['→','∨','∧','=','≤','<']){
    let depth=0
    for(let i=0;i<s.length;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth&&s[i]===op)return {op,left:parse(s.slice(0,i).trim()),right:parse(s.slice(i+1).trim())}
    }
  }
  // Split sums and products at the last top-level operator (left associative).
  // Only spaced binary notation is used by the course. A leading minus is unary.
  for(const ops of ['+-','*/%','^']){
    let depth=0,cut=-1
    for(let i=0;i<s.length;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth&&ops.includes(s[i])&&s[i-1]===' '&&s[i+1]===' '){
        cut=i
        if(ops==='^')break
      }
    }
    if(cut>=0)return join(s[cut],parse(s.slice(0,cut).trim()),parse(s.slice(cut+1).trim()))
  }
  // The course also uses unary predicates P x. Keep the argument structural
  // so a known P n can constrain the missing argument of a universal proof.
  const binary=s.match(/^([A-Za-z]\w*) ([a-z]\w*) ([a-z]\w*)$/)
  if(binary)return {op:'pred',left:parse(binary[1]+' '+binary[2]),right:parse(binary[3])}
  const nested=s.match(/^([A-Za-z][.\w]*) (\(.+\))$/)
  if(nested)return {op:'pred',name:nested[1],left:parse(nested[1]),right:parse(nested[2])}
  const pred=s.match(/^([A-Za-z][.\w]*) ([a-z][.\w]*[₀-₉]*|0)$/)
  if(pred)return {op:'pred',name:pred[1],left:parse(pred[1]),right:parse(pred[2])}
  return {op:'atom',text:s}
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
function substitute(t,x,value){
  if(t.link)return substitute(t.link,x,value)
  if(t.op==='meta')return t
  if(t.text)return t.text===x?(typeof value==='string'?{op:'atom',text:value}:value):t
  if(t.body)return {...t,dom:substitute(t.dom,x,value),body:t.name===x?t.body:substitute(t.body,x,value)}
  return {...t,left:substitute(t.left,x,value),right:substitute(t.right,x,value)}
}

const join=(op,left,right)=>({op,left,right})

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
  return nodes.every(n=>!loop(links,n.id,n.id,true))&&!escapesScope(board)
}
export function loop(links,src,to,ignoreFirst=false,seen=new Set()){
  if(!ignoreFirst&&src===to)return true
  if(!src||seen.has(src))return false
  seen.add(src)
  return [0,1].some(i=>loop(links,links[src+'.'+i],to,false,seen))
}
// Every wire joins a conclusion to a premise. Constraints travel both ways,
// but only a wired, checked term can discharge a premise.
const sub=n=>String(n).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])
const deref=t=>t.link?deref(t.link):t

// Compute free variables through the connected proof DAG; a binder discharges
// only its own variable. Unfinished, unattached fragments are allowed.
export function escapesScope({links,nodes}){
  const memo=new Map(),binders=new Set(nodes.filter(n=>n.kind==='bind').map(n=>n.id))
  function free(id){
    if(!id||id[0]==='s')return []
    if(id[0]==='l')return [id]
    if(memo.has(id))return memo.get(id)
    const vars=new Set()
    memo.set(id,vars)
    for(const i of [0,1])for(const key of free(links[id+'.'+i]))vars.add(key)
    if(binders.has(id))vars.delete(localId(id))
    return vars
  }
  return Object.entries(links).some(([k,v])=>k.startsWith('t')&&[...free(v)].length)
}
// Compare definitions by normalization on fresh symbolic inputs. For Nat.rec,
// check both constructor equations with an arbitrary previous result.
function satisfies(task,root){
  const byId=new Map(task.nodes.map(n=>[n.id,n]))
  let fuel=4096
  const symbol=(f,x)=>[f,x]
  function run(id,env){
    if(--fuel<0)throw Error()
    if(id.startsWith('l'))return env[id]
    if(id.startsWith('s')){
      const v=task.given[+id.slice(1)]
      if(task.behavior==='bits'){
        if(v.term==='Q.run')return body=>n=>body(n)
        if(v.term==='Q.bitsBody')return d=>n=>d==='decreases'?(n===0?0:['succ','halfResult']):null
        if(v.type==='Q.Shrinks')return 'decreases'
        throw Error()
      }
      if(v.term==='And')return p=>q=>['and',p,q]
      if(v.type.endsWith(' → Prop'))return x=>symbol(id,x)
      if(v.type==='Prop'||task.behavior==='predicateAt'||task.behavior==='bothAt')return id
      if(task.behavior==='branches')return id
      if(v.type==='Bool')return v.term==='true'
      if(v.type.startsWith('Nat →'))return n=>x=>['step',n,x]
      return v.type.includes('→')?x=>symbol('f',x):'base'
    }
    const node=byId.get(id),input=i=>run(node.args[i],env)
    switch(node.op){
      case 'bind':return x=>run(node.args[0],{...env,[node.binds]:x})
      case 'app':return input(0)(input(1))
      case 'succ':return ['succ',input(0)]
      case 'twice':return x=>input(0)(input(0)(x))
      case 'choose':return x=>input(x?1:0)
      case 'recur':return n=>n===0?input(0):input(1)('k')('previous')
      default:throw Error()
    }
  }
  try{
    const f=run(root,{})
    const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
    if(task.behavior==='predicateAt')return same(f,['s0','s1'])
    if(task.behavior==='conjunction')return same(f,['and','s0','s1'])
    if(task.behavior==='bothAt')return same(f,['and',['s0','s2'],['s1','s2']])
    if(task.behavior==='both'){
      const result=f('x')
      return same(result,['and',['s0','x'],['s1','x']])||same(result,['and',['s1','x'],['s0','x']])
    }
    if(task.behavior==='bits')return f(0)===0&&same(f('positive'),['succ','halfResult'])
    if(task.behavior==='addNat')return f(0)==='base'&&same(f('successor'),['succ','previous'])
    if(task.behavior==='branches')return f(false)==='s0'&&f(true)==='s1'
    if(task.behavior==='flip')return f(false)===true&&f(true)===false
    if(['rec','iterate'].includes(task.behavior))
      return f(0)==='base'&&same(f('successor'),task.behavior==='rec'?['step','k','previous']:['f','previous'])
    let expected='x'
    for(let i=0;i<(task.behavior==='twice'?2:4);i++)expected=symbol('f',expected)
    return same(f('x'),expected)
  }catch{return false}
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
  function isProp(t){
    t=deref(t)
    if(t.op==='→')return isProp(t.left)&&isProp(t.right)
    return t.op!=='atom'||(!declared.has(t.text)&&!['Nat','Bool','String','Prop','Type','Type 1'].includes(t.text))
  }
  const bad=(msg,id,empty=false)=>({msg,id,empty})
  function constrain(a,b,id){
    if(!unify(a,b,isProp))errors[id]??=bad('类型不匹配，需要 '+logicText(a)+'，收到 '+logicText(b)+'。',id)
  }
  function source(id,term,ty,local){
    values[id]={term,ty,scope:new Set(local?[id]:[])}
  }
  task.given.forEach((v,i)=>source('s'+i,v.term,parse(v.type),v.local))
  const names=new Set(task.given.map(t=>t.term))
  for(const node of task.nodes){
    const {id,op,positions,binds}=node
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
  // Assign one signature per component, sharing the same variables across ports.
  for(const d of defs.values()){
    const {id,kind,inputs}=d
    const set=(out,...args)=>{d.out=out;args.forEach((ty,i)=>inputs[i].ty=ty)}
    const [p,q]=['pair','left','right','inl','inr'].includes(kind)?[prop(),prop()]:[]
    switch(kind){
      case 'succ':case 'predNat':set(parse('Nat'),parse('Nat'));break
      case 'addEq':case 'mulEq':{
        const op=kind==='addEq'?'+':'*',x=item(),y=item(),u=item(),v=item()
        set(join('=',join(op,x,u),join(op,y,v)),join('=',x,y),join('=',u,v))
        break
      }
      case 'leChain':case 'leAnti':{
        const x=item(),y=item(),z=item()
        if(kind==='leChain')set(join('≤',x,z),join('≤',x,y),join('≤',y,z))
        else set(join('=',x,y),join('≤',x,y),join('≤',y,x))
        break
      }
      case 'either':{
        const a=prop(),b=prop(),r=prop()
        set(join('→',join('∨',a,b),r),join('→',a,r),join('→',b,r));break
      }
      case 'absurd':set(prop(),parse('False'));break
      case 'contra':{
        const a=prop(),b=prop(),no=x=>join('→',x,parse('False'))
        set(no(a),join('→',a,b),no(b));break
      }
      case 'em':case 'dne':{
        const a=prop(),no=x=>join('→',x,parse('False'))
        if(kind==='em')set(join('∨',a,no(a)))
        else set(a,no(no(a)))
        break
      }
      case 'twice':{
        const a=type(),f=join('→',a,a)
        set(f,f);break
      }
      case 'choose':{
        const a=type()
        set(join('→',parse('Bool'),a),a,a);break
      }
      case 'recur':{
        const a=type(),n=parse('Nat')
        set(join('→',n,a),a,join('→',n,join('→',a,a)));break
      }
      case 'split':{
        const a=prop(),b=prop(),r=prop()
        set(r,join('∧',a,b),join('→',a,join('→',b,r)));break
      }
      case 'andSwap':{
        const a=prop(),b=prop()
        set(join('∧',b,a),join('∧',a,b));break
      }
      case 'subst':{
        set(prop(),join('=',item(),item()),prop())
        break
      }
      case 'congr':{
        const x=item(),y=item(),f=inputs[0].item=fresh('f')
        const apply=v=>join('pred',f,v)
        set(join('=',apply(x),apply(y)),join('→',type(),type()),join('=',x,y))
        break
      }
      case 'pair':set(join('∧',p,q),p,q);break
      case 'left':case 'right':set(kind==='left'?p:q,join('∧',p,q));break
      case 'inl':case 'inr':set(join('∨',p,q),kind==='inl'?p:q);break
      case 'refl':{
        const x=inputs[0].item=item()
        set(join('=',x,x),type());break
      }
      case 'symm':case 'trans':{
        const x=item(),y=item(),z=kind==='trans'?item():null
        if(kind==='symm')set(join('=',y,x),join('=',x,y))
        else set(join('=',x,z),join('=',x,y),join('=',y,z))
        break
      }
      default:pending.push(d)
    }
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
    const [x,y]=args
    const term=kind==='succ'||kind==='predNat'?join('pred',parse(kind==='succ'?'Nat.succ':'Nat.pred'),x):
      kind==='app'?join('pred',x,y):{op:'atom',text:'⟨'+id+'⟩'}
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
    if(t.op==='atom')return env.get(t.text)
    if(['+','-','*','/','%','^'].includes(t.op))return termType(t.left)||termType(t.right)
    if(t.op==='pred'){
      const f=termType(t.left)
      if(f&&deref(f).op==='→')return deref(f).right
    }
  }
  // Defer unknown signatures so nesting and node placement order are independent.
  function abstractionType(d){
    const local=values[d.local],body=deref(d.inputs[0].ty)
    return occurs(body,local.term)?{op:'∀',name:local.term,dom:local.ty,body}:join('→',local.ty,body)
  }
  function dependsOn(t,name,seen=new Set()){
    t=deref(t)
    if(seen.has(t))return false
    seen.add(t)
    if(t.text)return t.text===name
    if(t.body)return dependsOn(t.dom,name,seen)||t.name!==name&&dependsOn(t.body,name,seen)
    return dependsOn(t.left,name,seen)||dependsOn(t.right,name,seen)
  }
  // A step or base case can determine the family before the goal is wired.
  function inductionGoal(kind,a,b){
    const step=deref(kind==='strong'?a.ty:b.ty)
    if(step.op==='∀'&&show(step.dom)==='Nat'){
      const body=deref(step.body)
      if(body.op==='→')return {...step,body:deref(kind==='strong'?body.right:body.left)}
    }
    const base=deref(a.ty)
    if(kind==='induction'&&base.op==='pred'&&show(base.right)==='0'){
      const name=occurs(base.left,'n')?'m':'n'
      return {op:'∀',name,dom:parse('Nat'),body:join('pred',base.left,parse(name))}
    }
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
      if(goal?.body.op!=='pred'||show(goal.body.right)!==goal.name)return false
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
  function resolve(d,fallback){
    const {id,kind,inputs,out}=d,[a,b]=inputs,t=deref(out)
    if(kind==='app'){
      const f=deref(a.ty)
      if(f.op==='∀'){
        constrain(f.dom,b.ty,id)
        b.item=object(b.src)||item()
        constrain(out,substitute(f.body,f.name,b.item),id)
      }else{
        if(f.op==='meta'&&!fallback)return false
        // An unresolved proof applied to an object may be universal.
        // Its body cannot be recovered by guessing a nondependent arrow.
        if(f.op==='meta'&&!isProp(b.ty)&&isProp(out)&&(f.prop||locals[a.src]&&t.op!=='meta'))
          errors[id]=bad('还需要确定全称命题。',id,true)
        else constrain(join('→',b.ty,out),f,id)
      }
    }else if(kind==='unpack'){
      const e=deref(a.ty)
      if(e.op==='meta'&&!fallback)return false
      if(e.op!=='∃')errors[id]=bad('需要存在命题的证明。',id,e.op==='meta')
      else{
        constrain(out,prop(),id)
        constrain(b.ty,{...e,op:'∀',body:join('→',e.body,out)},id)
      }
    }else if(kind==='strong'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∀'||show(t.dom)!=='Nat'||t.body.op!=='pred'||show(t.body.right)!==t.name)
        errors[id]=bad('强归纳需要自然数上的全称目标。',id,t.op==='meta')
      else{
        const f=show(t.body.left),n=t.name,m=n==='m'?'j':'m'
        constrain(a.ty,parse('∀ '+n+' : Nat, (∀ '+m+' : Nat, '+m+' < '+n+' → '+f+' '+m+') → '+f+' '+n),id)
      }
    }else if(kind==='induction'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∀'||show(t.dom)!=='Nat'||t.body.op!=='pred'||show(t.body.right)!==t.name)
        errors[id]=bad('需要形如 ∀ n : Nat, P n 的目标。',id,t.op==='meta')
      else{
        const f=show(t.body.left)
        constrain(a.ty,parse(f+' 0'),id)
        constrain(b.ty,parse('∀ '+t.name+' : Nat, '+f+' '+t.name+' → '+f+' (Nat.succ '+t.name+')'),id)
      }
    }else if(kind==='witness'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∃'){
        errors[id]=bad('请先为「给出见证」指定要证明的存在命题。',id,t.op==='meta')
      }else{
        constrain(t.dom,a.ty,id)
        a.item=object(a.src)||item()
        constrain(substitute(t.body,t.name,a.item),b.ty,id)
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
  // For a unary predicate on a single variable the argument identifies
  // the equality endpoint. Complex motives still use structural replacement.
  const substitutions=[...defs.values()].filter(d=>d.kind==='subst')
  function propagateSubstitution(d){
    const [eq,proof]=d.inputs,rel=deref(eq.ty)
    const endpoints=[rel.left,rel.right],sides=[proof.ty,d.out]
    // A reflexive premise shares one item across both sides. Wiring it
    // before supplying the item must preserve the backward requirement.
    const original=deref(proof.ty),goal=deref(d.out)
    const openRefl=original.op==='='&&deref(original.left).op==='meta'&&deref(original.left)===deref(original.right)
    if((openRefl||!proof.src&&original.op==='meta')&&!/[?…]/.test(show(rel)+show(goal))){
      const to=show(rel.right)
      function reverse(node){
        const t=deref(node)
        if(show(t)===to)return rel.left
        if(t.text||t.body)return t
        return {...t,left:reverse(t.left),right:reverse(t.right)}
      }
      return unify(proof.ty,reverse(goal),isProp)
    }
    const unknown=[...endpoints,...sides].filter(t=>deref(t).op==='meta')
    if(!unknown.length)return false
    if(!show(rel).includes('?')&&deref(d.out).op==='meta'&&!show(proof.ty).includes('?')){
      transport(d)
      return deref(d.out).op!=='meta'
    }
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
        constrain(rule.ty,{op:'∀',name:'x',dom:type(),body:join('→',prop(),open.out)},open.id)
        if(deref(rule.ty).op!=='meta')continue
      }
      let i=pending.findIndex(d=>d.local)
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
      l.role=ty.op==='∀'?'arbitrary':ty.op==='→'&&domain.op!=='meta'&&isProp(domain)?'assumption':'parameter'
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
      else if(f.op==='→'&&!show(f).includes('?')&&isProp(f)){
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
    if(!['=','≤','<','∧','∨','→','∀','∃'].includes(a.op))changes.add(JSON.stringify([before,after]))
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
      function rewrite(node,replacement){
        const t=deref(node)
        if(show(t)===from){
          const i=count++
          if(!replacement)return {op:'atom',text:'§'+i+'§'}
          return !selected||selected.includes(i)?replacement:t
        }
        if(t.text||t.body)return t
        return {...t,left:rewrite(t.left,replacement),right:rewrite(t.right,replacement)}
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
      if(d.sites&&(selected||deref(d.out).op==='meta')){
        count=0
        constrain(d.out,rewrite(proof.ty,rel.right),d.id)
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
  for(const d of defs.values())if(['addEq','mulEq'].includes(d.kind)){
    const domain=type()
    for(const input of d.inputs)for(const side of [input.ty.left,input.ty.right]){
      const ty=termType(side)
      if(ty)constrain(domain,ty,d.id)
    }
    const settled=deref(domain)
    if(settled.op!=='meta'&&!['Nat','Int','Rat'].includes(show(settled)))
      errors[d.id]=bad('需要同一数系中的两条等式。',d.id)
  }
  for(const d of defs.values())if(['leChain','leAnti'].includes(d.kind)){
    for(const p of d.inputs)for(const side of [p.ty.left,p.ty.right]){
      const ty=termType(side)
      if(ty)constrain(parse('Nat'),ty,d.id)
    }
  }
  for(const d of defs.values())if(d.kind==='congr'){
    const [f,h]=d.inputs
    for(const side of [h.ty.left,h.ty.right]){
      const ty=termType(side)
      if(ty)constrain(f.ty.left,ty,d.id)
    }
    const inferred=termType(f.item)
    if(inferred)constrain(f.ty,inferred,d.id)
  }
  // When equality fixes the object, its declaration fixes the input type too.
  for(const d of defs.values())if(d.kind==='refl'){
    const input=d.inputs[0],expected=deref(input.item)
    const ty=termType(expected)
    if(ty)constrain(input.ty,ty,d.id)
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
    if(d.local)scope.delete(d.local)
    let issue=args.find(a=>a?.msg&&!a.empty)||errors[id]||args.find(a=>a?.msg)
    if(kind==='subst'&&args.includes(null)&&!issue){transport(d);issue=errors[id]}
    if(!issue&&args.includes(null))issue=bad(component(kind,task)[0]+'还有未满足的输入。',id,true)
    if(!issue){
      if(kind==='subst'){
        transport(d)
        if(!d.motive)errors[id]??=bad('还需要确定等式两端和替换后的目标。',id,true)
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
    if(unresolved(src))return {goal,...a,...bad('证明中仍有无法确定的类型。',id,true)}
    if(task.behavior&&!satisfies(task,src))return {goal,...a,...bad(goal==='Prop'?'类型正确，但构造的命题与目标不同。':'类型正确，但函数的计算结果不符合任务要求。',id)}
    return {goal,...a,pass:true}
  })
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
      const fn=['→','∀'].includes(deref(p.ty).op)||d.kind==='app'&&!i
      const prefix=fn?'f':d.kind==='witness'&&!i||!isProp(p.ty)?'x':'h'
      const serial=++hole
      const name=v?.term||(p.item?show(p.item):prefix==='h'?'?h'+sub(serial):show(fresh(prefix)))
      ports[p.key]={type:expected,name,filled:!!v?.term&&!v.msg,connected:!!src}
    }
  }
  // A formula can admit several motives. Preview distinct arguments on independent
  // copies so neither alternative constrains the actual proof graph.
  for(const {id,inputs:[eq,proof],out,positions} of substitutions){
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
  return {ir,values,ports,locals,results,conflicts,code,pass:results.every(r=>r.pass),first:results.find(r=>r.msg&&!r.empty)||results.find(r=>r.msg)}
}

// An exercise may ask for a proof state only. Keep infer().pass strict even then.
export function assess(board,task){
  const proof=infer(board,task)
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
