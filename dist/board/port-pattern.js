import {signature} from '../core/signatures.js'
import {show} from '../core/type-text.js'

const glyphs={type:'□',prop:'◇',term:'○',predicate:'□'}
export const slotSymbol=t=>glyphs[t.sort]+t.index
function pattern(t,bindings){
  if(bindings?.has(t))return {op:'atom',text:bindings.get(t)}
  if(t.op==='slot')return {op:'atom',text:slotSymbol(t)}
  if(t.op==='atom')return t.text==='Nat'?{op:'atom',text:'ℕ'}:t
  if(t.op==='family')return {op:'atom',text:'['+slotSymbol(t.left)+' '+formula(t.right,bindings)+']'}
  if(t.implicit)return pattern(t.body,bindings)
  if(t.body)return {op:t.op,text:t.op+slotSymbol(t.variable)+' → '+formula(t.body,bindings)}
  if(t.op==='pred'&&t.left.text==='Nat.succ')return {op:'atom',text:formula(t.right,bindings)+'+1'}
  return {op:t.op,left:pattern(t.left,bindings),right:pattern(t.right,bindings)}
}
export const formula=(t,bindings)=>show(pattern(t,bindings),0,{left:1600,logic:true}).replaceAll(' * ',' × ')
function inputPattern({type,item,tag}){
  if(item)return slotSymbol(item)+(type.sort==='type'?'':' : '+formula(type))
  return (tag?tag+':':'')+formula(type)
}
export function portSymbols(kind){
  const {out,inputs}=signature(kind)
  return [formula(out),...inputs.map(inputPattern)]
}
