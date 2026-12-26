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
  if(t.op==='slot')return {op:'atom',text:slotSymbol(t)}
  if(t.op==='atom')return t.text==='Nat'?{op:'atom',text:'ℕ'}:t
  if(t.implicit)return pattern(t.body,bindings)
  if(t.body)return {op:t.op,text:t.op+slotSymbol(t.variable)+' → '+formula(t.body,bindings)}
  if(t.op==='pred'&&t.left.text==='Bool.not')return {op:'atom',text:'!('+formula(t.right,bindings)+')'}
  if(t.op==='pred'&&t.left.text==='Nat.succ')return {op:'atom',text:'S('+formula(t.right,bindings)+')'}
  return {op:t.op==='family'?'pred':t.op,left:pattern(t.left,bindings),right:pattern(t.right,bindings)}
}
export const formula=(t,bindings)=>show(pattern(t,bindings),0,{left:1600,logic:true}).replaceAll(' * ',' × ')
function inputPattern({type,item,tag}){
  if(item)return slotSymbol(item)+(type.sort==='type'?'':' : '+formula(type))
  return (tag?tag+':':'')+formula(type)
}
export function portTypes(kind){
  const {out,inputs}=signature(kind)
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
export function portSymbols(kind){
  const types=portTypes(kind),compute=calculations[kind]
  if(!compute)return types
  const {inputs}=signature(kind)
  const args=inputs.map(({type},i)=>termGlyph(type)+(i+1))
  return [compute(...args)+' : '+types[0],...args.map((arg,i)=>arg+' : '+formula(inputs[i].type))]
}
