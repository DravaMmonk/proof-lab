import {displayType,negationArrow,equivalenceArrows} from '../core/proof.js'
import {slotIndex} from './term-index.js'
import {typeReader} from '../core/proof-ir.js'
import {show} from '../core/type-text.js'
import {wireTerms} from './port-pattern.js'
import {signature} from '../core/signatures.js'
import {calculations,formula,operand,portTypes,slotSymbol,portGlyph} from './port-pattern.js'
export {portSymbols} from './port-pattern.js'

// Match tree positions directly, independent of spacing and notation.
function componentSlots({facts,types},id,schema){
  const ids=new Map(),terms=new Map()
  function bind(template,index){
    const t=types[index]
    if(template.op==='slot'){
      if(template.sort==='term')terms.set(template,index)
      if(t.op==='meta'&&!ids.has(t.text))ids.set(t.text,slotSymbol(template))
      return
    }
    if(template.op!==t.op)return
    if(t.body!=null)bind(template.body,t.body)
    if(t.left!=null){
      bind(template.left,t.left)
      bind(template.right,t.right)
    }
  }
  const fact=facts[id]
  bind(schema.out,fact.type)
  fact.inputs.forEach((type,i)=>bind(schema.inputs[i].type,type))
  return {slots:slotIndex(ids),terms}
}
function requirement(text,symbol,slots){
  if(!text.includes('?'))return text
  if(/^\?\w[₀-₉]+$/u.test(text))return symbol
  if(/^[○◎]\d+$/.test(symbol)&&/^\?\w[₀-₉]+ → \?\w[₀-₉]+$/u.test(text))return symbol
  return slots(text)
}
// A proof of P b can constrain the witness before the object is wired.
export function inputLabel(report,key,text,rename=name=>name){
  const [id,index]=key.split('.')
  const port=report.ports[key]
  const node=report.ir.nodes.find(n=>n.id===id)
  if(!node||port.suggestions)return text
  const spec=signature(node.op,report.ir).inputs[index]
  if(text.endsWith(' : '+rename(displayType(port.type))))return text
  // An arbitrary object can be wired before its consumer is specialized.
  const local=report.locals[node.args[index]]
  if(local?.role==='arbitrary'&&port.filled&&rename(displayType(local.type))===text)
    return rename(local.name)+' : '+text
  if(!port.itemIndex)return text
  const symbol=portGlyph(report.ir,id,index)+port.itemIndex
  if(text===symbol||text.startsWith(symbol+' : '))return text
  const resolved=port.filled||spec.item&&!port.name.startsWith('?')
  const term=resolved&&rename(displayType(port.type))===text?rename(port.name):symbol
  return term+' : '+text
}
// A pending calculation may also have a type slot, e.g. Bool → □1.
export function pendingTerm(face,type){
  const split=face?.lastIndexOf(' : ')??-1
  if(split<0||!/[○◎]/u.test(face.slice(0,split)))return
  const suffix=face.slice(split+3)
  if(suffix===type||type.includes('?')&&suffix.includes('□'))return face.slice(0,split)
}
export function portDetail(value,type,port,rename,slots,face,hole='○'){
  if((port??value)?.suggestions||/^[○◎]\d+ : /u.test(face)||pendingTerm(face,rename(displayType(type))))return {text:face,negation:false}
  const inferred=port&&!port.connected&&!port.name.startsWith('?')&&port.name
  const item=face?.match(/^([○◎]\d+)(?: : |$)/u)?.[1]
  const term=value&&!value.msg&&value.term||inferred||item||hole+(port?.itemIndex??'')
  const arrow=negationArrow(type)||equivalenceArrows(type)
  const fullType=type.includes('?')&&!item&&/[□◇○◎]/.test(face)?face:rename(displayType(type))
  const text=rename(term)+' : '+fullType+(arrow?' ≡ '+rename(arrow):'')
  return {text:slots(text),negation:!!arrow}
}

// Keep punctuation with its formula when wrapping. Division belongs to the
// formula itself, so the renderer must never recover choices by splitting text.
export function joinChoices(items,wrap=text=>text,separator=' /'){
  return items.map((item,i)=>wrap(i+1<items.length?item+separator:item)).join(' ')
}
export function faceType(value,format=text=>text,choices,key){
  if(!value.suggestions)return format(value.type)
  const items=value.suggestions.map(format)
  if(choices&&items.length>1)choices[key]=items
  return joinChoices(items)
}

export function socketLabels(report,rename=text=>text,visible=new Set(),names={},choices){
  const expected=report.ports,read=typeReader(report.ir.types)
  const labels={}
  report.ir.given.forEach((_,i)=>labels['s'+i]=rename(displayType(report.values['s'+i].type)))
  for(const [id,v] of Object.entries(report.locals))labels[id]=slotIndex()(rename(displayType(v.type)))
  // Keep the catalog pattern until a wire constrains the component.
  const {nodes,goals}=report.ir
  const expressions=new Map()
  const readTerm=report.ir.workshop&&wireTerms(report.ir)
  for(const id of visible){
    const v=report.values[id]
    if(!v?.term||v.msg)continue
    expressions.set(id,rename(names[id]??(readTerm?readTerm(id):v.term)))
  }
  for(const [id,local] of Object.entries(report.locals))
    if(local.role==='parameter'&&expressions.has(id))labels[id]=expressions.get(id)+' : '+labels[id]
  const sources=new Set([...goals.map(g=>g.root),...nodes.flatMap(n=>n.args)])
  for(const {id,op,args} of nodes){
    const schema=signature(op,report.ir),[output,...inputs]=portTypes(op,report.ir)
    const {slots,terms}=componentSlots(report.ir,id,schema)
    const unresolvedItem=op==='refl'&&!report.values[id].suggestions&&expected[id+'.0'].name.startsWith('?')
    const fresh=unresolvedItem||(!sources.has(id)&&!args.some(Boolean))
    function face(key,value,symbol){
      if(fresh)return report.ir.laws?.[op]?rename(symbol,key):symbol
      return faceType(value,text=>requirement(rename(displayType(text),key),symbol,slots),choices,key)
    }
    labels[id]=face(id,report.values[id],output)
    args.forEach((_,i)=>{
      const key=id+'.'+i
      let symbol=inputs[i]
      if(schema.inputs[i].type.op==='∀'&&schema.out.sort==='prop'){
        // The conclusion is shared even before the existential premise is known.
        const result=labels[id]
        symbol=symbol.replace(output,/^[∀∃]/.test(result)?'('+result+')':result)
      }
      labels[key]=face(key,expected[key],symbol)
    })
    // A known argument can specialize a family before its predicate is known.
    function specialize(t,key){
      if(t.op!=='family'||labels[key]!==formula(t))return
      const index=terms.get(t.right)
      const i=schema.inputs.findIndex(p=>p.item===t.right)
      const port=expected[id+'.'+i]
      const arg=index!=null?slots(rename(displayType(show(read(index))))):port?.filled&&rename(port.name)
      if(arg)labels[key]=formula(t,new Map([[t.right,arg]]))
    }
    specialize(schema.out,id)
    schema.inputs.forEach((p,i)=>specialize(p.type,id+'.'+i))
  }
  // Build unfinished applications from the same holes as their inputs.
  // These expressions belong to the display only, never to the proof.
  const byId=new Map(nodes.map(n=>[n.id,n]))
  // Different open arguments can appear together in a downstream expression.
  let next=0
  // Reserve both positions even when the left operand is already wired.
  // Number by card ID so traversal order cannot renumber nested expressions.
  for(const {id,op,args} of [...nodes].sort((a,b)=>Number(a.id.slice(1))-Number(b.id.slice(1)))){
    if(!calculations[op]||!visible.has(id)||!report.values[id].empty)continue
    args.forEach((src,i)=>{
      if(!src)expressions.set(id+'.'+i,portGlyph(report.ir,id,i)+(next+i+1))
    })
    next+=args.length
  }
  function expression(id){
    if(expressions.has(id))return expressions.get(id)
    const node=byId.get(id)
    if(!node||!visible.has(id)||!report.values[id].empty)return
    const {op,args}=node
    const inputs=args.map((src,i)=>{
      const key=id+'.'+i
      if(!visible.has(key))return
      if(src)return expression(src)
      if(expressions.has(key))return expressions.get(key)
      const hole=portGlyph(report.ir,id,i)+(++next)
      expressions.set(key,hole)
      return hole
    })
    const [fn,arg]=inputs
    let term
    if(calculations[op]&&inputs.every(Boolean))term=calculations[op](...inputs)
    else if(op==='app'&&fn&&arg)term=(fn.includes('↦')?'('+fn+')':fn)+' '+operand(arg)
    else if(node.binds&&fn)term=rename(report.ir.facts[node.binds].name)+' ↦ '+(fn.includes('↦')?operand(fn):fn)
    else if(op==='constant'&&fn)term='_ ↦ '+fn
    else if(op==='compose'&&fn&&arg)term=operand(arg)+' ∘ '+operand(fn)
    // Shared subgraphs can otherwise double the preview at every step.
    if(!term||term.length>160)term=portGlyph(report.ir,id)+(++next)
    expressions.set(id,term)
    return term
  }
  for(const {id,op,args} of nodes){
    const term=expression(id)
    if(term){
      const type=report.values[id].type
      if(calculations[op]&&!type.includes('?'))labels[id]=rename(displayType(type))
      labels[id]=term+' : '+labels[id]
    }
    args.forEach((src,i)=>{
      const key=id+'.'+i,port=expected[key]
      if(port.suggestions||!visible.has(key))return
      const value=src?expression(src):expressions.get(key)
      if(!value)return
      if(!port.filled&&!port.name.startsWith('?'))return
      const type=port.type.includes('?')?labels[key].replace(/^[⊥⊤]:/,''):rename(displayType(port.type))
      labels[key]=value+' : '+type
      if(op==='refl'&&!port.filled)labels[id]=value+' = '+value
    })
    // A law applied to an unfinished calculation uses that expression in
    // every occurrence. Its other argument needs a distinct slot.
    if(op!=='addComm'&&op!=='flipTwice')continue
    if(!args.some(src=>report.values[src]?.empty))continue
    if(!args.every((src,i)=>{
      const port=expected[id+'.'+i]
      return (!src||expressions.has(src))&&(port.filled||port.name.startsWith('?'))
    }))continue
    const schema=signature(op,report.ir),bindings=new Map()
    args.forEach((src,i)=>{
      const key=id+'.'+i,value=src?expressions.get(src):'○'+(++next)
      bindings.set(schema.inputs[i].item,op==='addComm'?operand(value):value)
      labels[key]=value+' : '+rename(displayType(expected[key].type))
    })
    labels[id]=formula(schema.out,bindings)
  }
  return labels
}
