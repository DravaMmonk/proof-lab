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
  emptyL:()=>'[]',pushL:infix('∷'),foldL:(a,b)=>'(u([]) = '+a+', u(x∷s) = '+operand(b)+'(x,u(s)))',
  earlier:(a,b)=>'(u₀ = '+a+', uₙ₊₁ = '+operand(b)+'(n+1,k ↦ uₖ))',
  lengthL:x=>'|'+x+'|',sumL:x=>'∑('+x+')',
  testWire:x=>x,pTrue:()=>'⊤',pFalse:()=>'⊥',zero:()=>'0',oneQ:()=>'1',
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

// Keep the diagram and the observation table in the same mathematical notation.
// A display abbreviation has no effect on the circuit being checked.
export function wireTerms(ir,limit=120){
  const nodes=new Map(ir.nodes.map(node=>[node.id,node]))
  const names=new Map()
  function term(id){
    if(!id||!ir.facts[id]?.valid)return '…'
    if(names.has(id))return names.get(id)
    const n=nodes.get(id)
    if(!n)return ir.facts[id].name
    const args=n.args.map(term),[a,b]=args
    let value=calculations[n.op]?.(...args)
    if(n.binds)value=ir.facts[n.binds].name+' ↦ '+a
    if(n.op==='app')value=operand(a)+'('+b+')'
    if(n.op==='iterate')value='(n ↦ '+operand(b)+'^{∘n}('+a+'))'
    if(n.op==='recur')value='(u₀ = '+a+', uₙ₊₁ = '+operand(b)+'(n,uₙ))'
    if(n.op==='identity')value='(x ↦ x)'
    if(n.op==='constant')value='(_ ↦ '+a+')'
    if(n.op==='compose')value=operand(b)+' ∘ '+operand(a)
    if(!value||value.length>limit)value='〔'+(ops[n.op]?.title||n.op)+'…〕'
    names.set(id,value)
    return value
  }
  return term
}
export function portSymbols(kind,task){
  const types=portTypes(kind,task),compute=calculations[kind]
  if(!compute)return types
  const {inputs}=signature(kind,task)
  const args=inputs.map(({type},i)=>termGlyph(type)+(i+1))
  return [compute(...args)+' : '+types[0],...args.map((arg,i)=>arg+' : '+formula(inputs[i].type))]
}
