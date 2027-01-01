import {parse} from './type-text.js'
import {ops} from './workshop/operators.js'
// Slots are scoped to one instance. Reusing a slot across ports shares its constraint.
const slot=(sort,index,domain)=>({op:'slot',sort,index,domain})
const A=slot('type',1),B=slot('type',2)
const P=slot('prop',1),Q=slot('prop',2),R=slot('prop',3),S=slot('prop',4)
const term=(index,domain=A)=>slot('term',index,domain)
const atom=text=>({op:'atom',text})
const binary=op=>(left,right)=>({op,left,right})
const arrow=binary('→'),and=binary('∧'),or=binary('∨'),eq=binary('='),le=binary('≤'),apply=binary('pred')
const iff=(p,q)=>and(arrow(p,q),arrow(q,p))
const not=p=>arrow(p,atom('False')),nat=atom('Nat')
const fn=arrow(A,B),f=term(3,fn),x=term(1),y=term(2),z=term(3),w=term(4)
const n=term(1,nat),m=term(2,nat)
const predicate=slot('predicate',3)
const family=right=>({op:'family',left:predicate,right})
const all=(variable,body,implicit=false)=>({op:'∀',variable,body,implicit})
const exists=variable=>({op:'∃',variable,body:family(variable)})
const allNat=all(n,family(n))
const input=(label,value,tag)=>value.sort==='term'
  ?{label,type:value.domain,item:value}:{label,type:value,tag}
// Allocate free slots in index order, independent of which port mentions them first.
function rule(out,...inputs){
  const slots=new Set()
  function visit(t){
    if(t.op==='slot')slots.add(t)
    else if(t.op==='family')visit(t.right)
    else if(t.left){visit(t.left);visit(t.right)}
  }
  visit(out)
  inputs.forEach(p=>visit(p.item||p.type))
  return {out,inputs,slots:[...slots].sort((a,b)=>a.index-b.index)}
}
const deferred=(...args)=>({...rule(...args),deferred:true})
const orderedNumbers=['Nat','Int','Rat','Real']
const ordered=schema=>({...schema,domain:A,allowed:orderedNumbers,error:'不等式需要同一有序数系中的项。'})
function arithmetic(op){
  const combine=binary(op)
  return {...rule(eq(combine(x,z),combine(y,w)),input('左等式',eq(x,y)),input('右等式',eq(z,w))),
    domain:A,allowed:[...orderedNumbers,'Complex'],error:'需要同一数系中的两条等式。'}
}
const bool=atom('Bool'),negate=value=>apply(atom('Bool.not'),value),bit=term(1,bool)
const sum=binary('+'),C=slot('type',3)
const twoNumbers=(a,b)=>[input(a,nat),input(b,nat)]
const rules={
  identity:rule(arrow(A,A)),
  constant:rule(arrow(A,B),input('返回值',B)),
  compose:rule(arrow(A,C),input('先执行',fn),input('后执行',arrow(B,C))),
  flip:rule(bool,input('开关',bool)),
  boolAnd:rule(bool,input('左值',bool),input('右值',bool)),
  boolOr:rule(bool,input('左值',bool),input('右值',bool)),
  flipTwice:rule(eq(negate(negate(bit)),bit),input('开关',bit)),
  iterate:rule(arrow(nat,A),input('初值',A),input('每一步',arrow(A,A))),
  one:rule(nat),
  addNat:rule(nat,...twoNumbers('起点','步数')),
  mulNat:rule(nat,...twoNumbers('每份','份数')),
  powNat:rule(nat,...twoNumbers('底数','指数')),
  addComm:rule(eq(sum(n,m),sum(m,n)),input('左加数',n),input('右加数',m)),
  probe:rule(P,input('实例',A)),
  app:deferred(B,input('函数',fn),input('参数',A)),
  bind:deferred(fn,input('函数体',B)),
  pair:rule(and(P,Q),input('左证据',P),input('右证据',Q)),
  left:rule(P,input('合取',and(P,Q))),
  right:rule(Q,input('合取',and(P,Q))),
  andSwap:rule(and(Q,P),input('合取',and(P,Q))),
  split:rule(R,input('合取',and(P,Q)),input('处理规则',arrow(P,arrow(Q,R)))),
  inl:rule(or(P,Q),input('左证据',P)),
  inr:rule(or(P,Q),input('右证据',Q)),
  either:rule(arrow(or(P,Q),R),input('左分支',arrow(P,R)),input('右分支',arrow(Q,R))),
  absurd:rule(P,input('矛盾',atom('False'))),
  em:rule(or(P,not(P))),
  contra:rule(not(P),input('条件句',arrow(P,Q)),input('否定结论',not(Q))),
  dne:rule(P,input('双重否定',not(not(P)))),
  witness:deferred(exists(y),input('见证',x),input('证据',family(x))),
  unpack:deferred(Q,input('存在证明',exists(x)),input('处理规则',all(x,arrow(family(x),Q)))),
  refl:rule(eq(x,x),input('项',x)),
  symm:rule(eq(y,x),input('等式',eq(x,y))),
  trans:rule(eq(x,z),input('第一式',eq(x,y)),input('第二式',eq(y,z))),
  congr:rule(eq(apply(f,x),apply(f,y)),input('函数',f),input('等式',eq(x,y))),
  subst:rule(family(y),input('等式',eq(x,y)),input('原证明',family(x))),
  addEq:arithmetic('+'),mulEq:arithmetic('*'),
  succ:rule(nat,input('自然数',nat)),predNat:rule(nat,input('自然数',nat)),
  leChain:ordered(rule(le(x,z),input('前段',le(x,y)),input('后段',le(y,z)))),
  leAnti:ordered(rule(eq(x,y),input('正向',le(x,y)),input('反向',le(y,x)))),
  choose:rule(arrow(atom('Bool'),A),input('假值分支',A,'⊥'),input('真值分支',A,'⊤')),
  recur:rule(arrow(nat,A),input('初值',A),input('递推规则',arrow(nat,arrow(A,A)))),
  induction:deferred(allNat,input('基础情形',family(atom('0'))),
    input('归纳步骤',all(n,arrow(family(n),family(apply(atom('Nat.succ'),n))),true))),
  strong:deferred(allNat,input('递降步骤',all(n,arrow(all(m,arrow(binary('<')(m,n),family(m))),family(n)))))
}
const concrete=name=>name==='A'?A:parse(name)
// Derive the socket schema from the certified universal statement. Every
// occurrence of one parameter shares the same object, including in nested terms.
function specialize(statement,inputs){
  const params=new Map(),sockets=[]
  let tree=parse(statement)
  inputs.forEach((name,i)=>{
    if(tree.op!=='∀'||tree.dom.text!==name)throw Error('定理参数不匹配 '+statement)
    const arg=term(i+1,concrete(name))
    params.set(tree.name,arg)
    sockets.push(input('代入 '+tree.name,arg))
    tree=tree.body
  })
  function replace(t){
    if(t.body)throw Error('内层量词应保留在完整定理里。')
    if(t.text)return params.get(t.text)??t
    return binary(t.op)(replace(t.left),replace(t.right))
  }
  return rule(replace(tree),...sockets)
}
for(const {key,out,inputs,theorem} of Object.values(ops)){
  if(ops[key].law)rules[key]=lawSignature(ops[key].law)
  else if(key==='iffChain')rules[key]=rule(iff(P,R),input('前段等价',iff(P,Q)),input('后段等价',iff(Q,R)))
  else if(key==='forkImp')rules[key]=rule(arrow(P,and(Q,R)),input('第一条规则',arrow(P,Q)),input('第二条规则',arrow(P,R)))
  else if(key==='mapAnd')rules[key]=rule(arrow(and(P,Q),and(R,S)),input('左侧规则',arrow(P,R)),input('右侧规则',arrow(Q,S)))
  else if(theorem&&inputs.length)rules[key]=specialize(out,inputs)
  else rules[key]=rule(theorem?atom(out):concrete(out),...inputs.map((s,i)=>input(inputs.length===1?'输入':i?'右项':'左项',concrete(s))))
}
// A packaged rule is a prefix of ordinary applications of a checked constant.
// Never consume only part of a dependent telescope. In that case retain the
// universal statement so ordinary function application can still specialize it.
function lawSignature({type,arity}){
  const params=new Map(),inputs=[]
  let t=parse(type)
  function replace(node){
    if(!params.size)return node
    if(node.body)throw Error('不能捕获量词中的局部对象 '+type)
    if(node.text)return params.get(node.text)??node
    return binary(node.op)(replace(node.left),replace(node.right))
  }
  for(let i=0;i<arity;i++){
    if(t.op==='∀'){
      const arg=term(i+1,t.dom)
      params.set(t.name,arg)
      inputs.push(input('代入 '+t.name,arg))
      t=t.body
    }else if(t.op==='→'){
      inputs.push(input('条件 '+(i+1),replace(t.left)))
      t=t.right
    }else throw Error('规则端口超过声明 '+type)
  }
  return rule(replace(t),...inputs)
}
const localSchemas=new WeakMap()
export function signature(kind,task){
  const law=task?.laws?.[kind]
  if(!law)return rules[kind.startsWith('bind')?'bind':kind]
  if(!localSchemas.has(law))localSchemas.set(law,lawSignature(law))
  return localSchemas.get(law)
}

// Materialize the same trees used by the socket renderer. Bound variables and
// predicate families can be supplied by a goal once its quantifier is known.
export function instantiate(schema,fresh,bindings=new Map(),specialize){
  const domains=[]
  function build(t){
    if(bindings.has(t))return bindings.get(t)
    if(t.op==='slot'){
      const prefix=t.sort==='prop'?'P':t.sort==='type'?'A':t.domain.op==='→'?'f':'x'
      const value=fresh(prefix,t.sort==='prop')
      bindings.set(t,value)
      if(t.domain)domains.push([value,build(t.domain)])
      return value
    }
    if(t.op==='atom'||t.dom)return t
    if(t.op==='family')return specialize?specialize(build(t.right)):fresh('P',true)
    if(t.body){
      if(!bindings.has(t.variable)){
        const used=new Set([...bindings.values()].map(t=>t.text))
        let text='m'
        while(used.has(text))text+='1'
        bindings.set(t.variable,atom(text))
      }
      const name=build(t.variable).text
      return {op:t.op,name,dom:build(t.variable.domain),body:build(t.body)}
    }
    return {op:t.op,left:build(t.left),right:build(t.right)}
  }
  if(!schema.deferred)schema.slots.forEach(build)
  const inputs=schema.inputs.map(p=>({ty:build(p.type),item:p.item&&build(p.item)}))
  return {inputs,out:build(schema.out),domains,domain:schema.domain&&build(schema.domain)}
}
