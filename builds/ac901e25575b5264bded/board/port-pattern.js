import {available,identifier} from './course-symbols.js'
import {ops} from '../core/workshop/operators.js'
import {signature} from '../core/signatures.js'
import {show} from '../core/type-text.js'

const glyphs={type:'□',prop:'◇',term:'○',predicate:'◎'}
const termGlyph=type=>type?.op==='→'?'◎':'○'
export function portGlyph({facts,types,goals},id,index){
  if(id.startsWith('t'))return termGlyph(types[goals[+id.slice(1)].type])
  const fact=facts[id]
  return termGlyph(types[index==null?fact.type:fact.inputs[index]])
}
export const slotSymbol=t=>(t.sort==='term'?termGlyph(t.domain):glyphs[t.sort])+t.index
function pattern(t,bindings){
  if(bindings?.has(t))return {op:'atom',text:bindings.get(t)}
  if(t.dom)return t
  if(t.op==='slot')return {op:'atom',text:slotSymbol(t)}
  if(t.op==='atom')return t.text==='Nat'?{op:'atom',text:'ℕ'}:t
  if(t.implicit)return pattern(t.body,bindings)
  if(t.body)return {op:t.op,text:t.op+slotSymbol(t.variable)+' → '+formula(t.body,bindings)}
  if(t.op==='pred'&&t.left.text==='Bool.not')return {op:'atom',text:'!('+formula(t.right,bindings)+')'}
  if(t.op==='pred'&&t.left.text==='Nat.succ')return {op:'atom',text:'S('+formula(t.right,bindings)+')'}
  if(t.op==='pred'&&t.left.text==='Nat.pred')return {op:'atom',text:'pred('+formula(t.right,bindings)+')'}
  return {op:t.op==='family'?'pred':t.op,left:pattern(t.left,bindings),right:pattern(t.right,bindings)}
}
export const formula=(t,bindings)=>show(pattern(t,bindings),0,{left:1600,logic:true}).replaceAll(' * ',' × ')
function inputPattern({type,item,tag}){
  if(item)return slotSymbol(item)+(type.sort==='type'?'':' : '+formula(type))
  return (tag?tag+':':'')+formula(type)
}
export function portTypes(kind,task){
  const {out,inputs}=signature(kind,task)
  return [formula(out),...inputs.map(inputPattern)]
}

// A data operation's result type alone cannot say how it uses its arguments.
// Share this display notation between the catalog and unfinished circuits.
export const operand=text=>text.includes(' ')?'('+text+')':text
const infix=op=>(a,b)=>operand(a)+' '+op+' '+operand(b)
export const calculations={
  one:()=>'1',
  succ:a=>'S('+a+')',predNat:a=>'max('+operand(a)+'−1,0)',
  addNat:infix('+'),mulNat:infix('×'),powNat:infix('^'),
  flip:a=>'!('+a+')',boolAnd:infix('&&'),boolOr:infix('||'),
  choose:(a,b)=>'false ↦ '+a+', true ↦ '+b,
  iterate:(a,f)=>'迭代('+a+', '+f+')',
  recur:(a,f)=>'递归('+a+', '+f+')'
}
for(const s of Object.values(ops))if(!s.theorem)calculations[s.key]=(...xs)=>s.inputs.length===2?
  infix(s.mark)(...xs):
  xs.length?s.mark+'('+xs[0]+')':s.mark
Object.assign(calculations,{
  emptyL:()=>'[]',pushL:infix('∷'),listRec:(a,b)=>'(u([]) = '+a+', u(x∷s) = '+operand(b)+'(x,s,u(s)))',
  foldL:(a,b)=>'(u([]) = '+a+', u(x∷s) = '+operand(b)+'(x,u(s)))',
  earlier:(a,b)=>'(u₀ = '+a+', uₙ₊₁ = '+operand(b)+'(n+1,k ↦ uₖ))',
  lengthL:x=>'|'+x+'|',sumL:x=>'∑('+x+')',
  pTrue:()=>'⊤',pFalse:()=>'⊥',zero:()=>'0',oneQ:()=>'1',
  ofNatI:x=>'↑'+operand(x),negSuccI:x=>'−('+x+'+1)',intCases:(a,b)=>'(f(↑n) = '+operand(a)+'(n), f(−(n+1)) = '+operand(b)+'(n))',
  isZeroB:x=>operand(x)+' = 0',sameB:infix('='),denQ:x=>'分母('+x+')',
  historyN:(a,b)=>'(T₀(0) = '+a+', Tₙ₊₁(n+1) = '+operand(b)+'(n+1,Tₙ))',
  pIf:infix('⇒'),eqBit:infix('='),equalN:infix('='),subN:(a,b)=>'max('+operand(a)+'−'+operand(b)+',0)',
  setDiff:infix('∖'),subsetB:infix('⊆'),balance:infix('−'),ratio:infix('/'),
  distI:(a,b)=>'|'+operand(a)+'−'+operand(b)+'|',minN:(a,b)=>'min('+a+','+b+')',
  maxN:(a,b)=>'max('+a+','+b+')',betweenQ:(a,b)=>'ξ('+a+','+b+')',
  plusI:infix('+'),plusQ:infix('+'),timesI:infix('×'),timesQ:infix('×'),divQ:infix('÷'),
  negI:x=>'−'+operand(x),negQ:x=>'−'+operand(x),absI:x=>'|'+x+'|',
  invQ:x=>operand(x)+'⁻¹',credit:x=>operand(x)+'⁺',debt:x=>operand(x)+'⁻',
  topQ:x=>'分子('+x+')',bottomQ:x=>'分母('+x+')',halfN:x=>'⌊'+x+'/2⌋',
  eachBit:x=>'∀('+x+')',someBit:x=>'∃('+x+')',evenB:x=>'2 ∣ '+operand(x)
})

// Every displayed expression follows the player's wires. A compact expression
// can name an upstream card instead of copying the same subgraph many times.
export function wireTerms(ir,limit=120,sources={},labels){
  const nodes=new Map(ir.nodes.map(node=>[node.id,node]))
  const names=new Map(),chains=new Map()
  const source=id=>sources[id]??ir.facts[id].name
  const symbol=id=>nodes.has(id)&&labels?.has(id)?'「'+labels.get(id)+'」':source(id)
  const call=(fn,x)=>operand(fn)+'('+x+')'
  const run=(fns,x)=>fns.reduce((value,fn)=>call(fn,value),x)
  // Only apply actual abstractions. Bind by socket ID in a separate cache,
  // so the step card and any other consumers keep their original parameters.
  function apply(id,fn,inputs){
    if(chains.has(id)&&inputs.length===1)return run(chains.get(id),inputs[0])
    const local=new Map()
    for(const [i,input] of inputs.entries()){
      const node=nodes.get(id)
      if(node?.binds)local.set(node.binds,input)
      else if(node?.op==='identity')return inputs.slice(i+1).reduce(call,input)
      else if(node?.op!=='constant')return call(i?term(id,local):fn,inputs.slice(i).join(','))
      id=node.args[0]
    }
    return term(id,local)
  }
  function write(n,args,expand){
    const [a,b]=args
    if(n.binds){
      const body=nodes.get(n.args[0])
      return source(n.binds)+' ↦ '+(body?.binds||body?.op==='choose'||body?.op==='constant'?operand(a):a)
    }
    switch(n.op){
      case 'identity':return 'x ↦ x'
      case 'constant':return '_ ↦ '+a
      case 'app':return expand&&chains.has(n.args[0])?run(chains.get(n.args[0]),b):call(a,b)
      case 'compose':{
        if(!expand)return operand(b)+' ∘ '+operand(a)
        const chain=n.args.flatMap((id,i)=>chains.get(id)??[args[i]])
        const x=available('xyz',new Set(chain.join(' ').match(identifier)))
        const value=x+' ↦ '+run(chain,x)
        if(value.length<=limit)chains.set(n.id,chain)
        return value
      }
      case 'recur':case 'iterate':case 'listRec':case 'foldL':case 'earlier':{
        // A nested recursion must not acquire the outer step's index.
        const step=(...xs)=>expand&&!/uₙ|u\(|…|「/.test(b)?apply(n.args[1],b,xs):call(b,xs.join(','))
        if(n.op==='listRec')return '(u([]) = '+a+', u(x∷s) = '+step('x','s','u(s)')+')'
        if(n.op==='foldL')return '(u([]) = '+a+', u(x∷s) = '+step('x','u(s)')+')'
        if(n.op==='earlier')return '(u(0) = '+a+', u(n) = '+step('n','u')+' (n > 0))'
        const next=n.op==='iterate'?step('uₙ'):step('n','uₙ')
        return '(u₀ = '+a+', uₙ₊₁ = '+next+')'
      }
      default:return calculations[n.op]?.(...args)
    }
  }
  function term(id,cache=names){
    if(!id||!ir.facts[id]?.valid)return '…'
    if(cache.has(id))return cache.get(id)
    const n=nodes.get(id)
    if(!n)return source(id)
    const args=n.args.map(src=>term(src,cache))
    let value=write(n,args,cache===names)
    // A name inside a substituted body could hide a dependence on n or
    // the previous result. Fall back to calling the entire step by name.
    if(cache!==names&&(!value||value.length>limit))value='…'
    if(labels&&cache===names&&(!value||value.length>limit||value.includes('…'))){
      const inputs=n.args.map(symbol)
      value=write(n,inputs,false)??symbol(id)
    }
    if(!value||value.length>limit)value=labels?symbol(id):'〔'+(ops[n.op]?.title||n.op)+'…〕'
    cache.set(id,value)
    return value
  }
  return id=>term(id)
}
export function portSymbols(kind,task){
  const types=portTypes(kind,task),compute=calculations[kind]
  if(!compute)return types
  const {inputs}=signature(kind,task)
  const args=inputs.map(({type},i)=>termGlyph(type)+(i+1))
  return [compute(...args)+' : '+types[0],...args.map((arg,i)=>arg+' : '+formula(inputs[i].type))]
}
