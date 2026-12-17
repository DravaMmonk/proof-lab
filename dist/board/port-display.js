import {displayType,negationArrow} from '../core/proof.js'
import {slotIndex} from './term-index.js'

// Output first, then inputs in socket order. IDs are local to a component.
// Repeated IDs of the same shape share a constraint, not necessarily a wire.
const fn='□1 → □2',rule='◇1 → ◇2',both='◇1 ∧ ◇2',either='◇1 ∨ ◇2'
const eq='○1 = ○2',le='○1 ≤ ○2',allNat='∀○1 → [□1 ○1]'
const signatures={
  app:['□2',fn,'□1'],bind:[fn,'□2'],
  pair:[both,'◇1','◇2'],left:['◇1',both],right:['◇2',both],andSwap:['◇2 ∧ ◇1',both],
  split:['◇3',both,'◇1 → ◇2 → ◇3'],inl:[either,'◇1'],inr:[either,'◇2'],
  either:['◇1 ∨ ◇2 → ◇3','◇1 → ◇3','◇2 → ◇3'],absurd:['◇1','⊥'],em:['◇1 ∨ ¬◇1'],
  contra:['¬◇1',rule,'¬◇2'],dne:['◇1','¬¬◇1'],
  witness:['∃○2 → [□1 ○2]','○1','[□1 ○1]'],unpack:['◇2','∃○1 → [□1 ○1]','∀○1 → [□1 ○1] → ◇2'],
  refl:['○1 = ○1','○1'],symm:['○2 = ○1',eq],trans:['○1 = ○3',eq,'○2 = ○3'],
  congr:['○3 ○1 = ○3 ○2','○3 : '+fn,eq],subst:['[□1 ○2]',eq,'[□1 ○1]'],
  addEq:['○1 + ○3 = ○2 + ○4',eq,'○3 = ○4'],mulEq:['○1 × ○3 = ○2 × ○4',eq,'○3 = ○4'],
  succ:['ℕ','ℕ'],predNat:['ℕ','ℕ'],leChain:['○1 ≤ ○3',le,'○2 ≤ ○3'],leAnti:[eq,le,'○2 ≤ ○1'],
  choose:['Bool → □1','⊥:□1','⊤:□1'],recur:['ℕ → □1','□1','ℕ → □1 → □1'],
  induction:[allNat,'[□1 0]','[□1 ○1] → [□1 ○1+1]'],strong:[allNat,'∀○1 → (∀○2 → ○2 < ○1 → [□1 ○2]) → [□1 ○1]']
}
export const portSymbols=kind=>signatures[kind.startsWith('bind')?'bind':kind]

// Match template positions against the type tree once per component. A
// compound substitution occupies one slot, regardless of its printed length.
function componentSlots({facts,types},id,symbols){
  const ids=new Map()
  function bind(pattern,index){
    const t=types[index]
    if(t.op==='meta'){
      if(/^[□◇○]\d+$/.test(pattern)&&!ids.has(t.text))ids.set(t.text,pattern)
      return
    }
    if(t.op==='→'&&pattern.startsWith('¬'))return bind(pattern.slice(1),t.left)
    const separator=t.op==='pred'?' ':' '+(t.op==='*'?'×':t.op)+' '
    const cut=pattern.indexOf(separator)
    if(cut<0||t.left==null)return
    bind(pattern.slice(0,cut),t.left)
    bind(pattern.slice(cut+separator.length),t.right)
  }
  const fact=facts[id]
  bind(symbols[0],fact.type)
  // A named input describes the type after the colon.
  fact.inputs.forEach((type,i)=>bind(symbols[i+1].replace(/^○\d+ : /u,''),type))
  return slotIndex(ids)
}
function requirement(text,symbol,slots){
  text=displayType(text)
  if(!text.includes('?'))return text
  if(/^\?\w[₀-₉]+$/u.test(text))return symbol
  if(/^○\d+$/.test(symbol)&&/^\?\w[₀-₉]+ → \?\w[₀-₉]+$/u.test(text))return symbol
  return slots(text)
}
// A proof of P b can constrain the witness before the object is wired.
export function inputLabel(report,key,text,rename=name=>name){
  const [id,index]=key.split('.')
  const port=report.ports[key]
  const node=report.ir.nodes.find(n=>n.id===id)
  const op=node?.op
  if(op==='refl'&&port.suggestions)return text
  if(port&&text.endsWith(' : '+rename(displayType(port.type))))return text
  // An arbitrary object can be wired before its consumer is specialized.
  const local=report.locals[node?.args[index]]
  if(local?.role==='arbitrary'&&port.filled&&rename(displayType(local.type))===text)
    return rename(local.name)+' : '+text
  if(op==='witness'&&index==='1'){
    if(port.type.includes('?x'))return rename(displayType(port.type)).replace(/\?x[₀-₉]+/gu,'○1')
    return text
  }
  const instantiate=index==='1'&&report.values[id]?.rule==='代入特例'
  const item=['witness','refl','congr'].includes(op)&&index==='0'
  const symbol=op==='congr'?'○3':'○1'
  if(!instantiate&&(!item||text===symbol||text.startsWith(symbol+' : ')))return text
  const resolved=port.filled||item&&!port.name.startsWith('?')
  const term=resolved&&rename(displayType(port.type))===text?rename(port.name):symbol
  return term+' : '+text
}
export function portDetail(value,type,port,rename,slots,face){
  if(port?.suggestions||/^○\d+ : /u.test(face)||face?.includes('○')&&face.endsWith(' : '+rename(displayType(type))))return {text:face,negation:false}
  const inferred=port&&!port.connected&&!port.name.startsWith('?')&&port.name
  const item=face?.match(/^(○\d+)(?: : |$)/u)?.[1]
  const term=value&&!value.msg&&value.term||inferred||item||'?'
  const arrow=negationArrow(type)
  const fullType=type.includes('?')&&!item&&/[□◇○]/.test(face)?face:rename(displayType(type))
  const text=rename(term)+' : '+fullType+(arrow?' ≡ '+rename(arrow):'')
  return {text:slots(text),negation:!!arrow}
}

export const faceType=(value,format=text=>text)=>(value.suggestions??[value.type]).map(format).join(' / ')

export function socketLabels(report,rename=text=>text,visible=new Set(),names={}){
  const expected=report.ports
  const labels={}
  report.ir.given.forEach((_,i)=>labels['s'+i]=rename(displayType(report.values['s'+i].type)))
  for(const [id,v] of Object.entries(report.locals))labels[id]=slotIndex()(displayType(rename(v.type)))
  // Keep the catalog pattern until a wire constrains the component.
  const {nodes,goals}=report.ir
  const expressions=new Map()
  for(const id of visible){
    const v=report.values[id]
    if(!v?.term||v.msg)continue
    const compact=id.startsWith('s')||v.term.length>24||/^\(?fun /.test(v.term)
    expressions.set(id,rename(compact&&names[id]?names[id]:v.term))
  }
  for(const [id,local] of Object.entries(report.locals))
    if(local.role==='parameter'&&expressions.has(id))labels[id]=expressions.get(id)+' : '+labels[id]
  const sources=new Set([...goals.map(g=>g.root),...nodes.flatMap(n=>n.args)])
  for(const {id,op,args} of nodes){
    const symbols=portSymbols(op),[output,...inputs]=symbols
    const slots=componentSlots(report.ir,id,symbols)
    const unresolvedItem=op==='refl'&&!report.values[id].suggestions&&expected[id+'.0'].name.startsWith('?')
    const fresh=unresolvedItem||(!sources.has(id)&&!args.some(Boolean))
    labels[id]=fresh?output:faceType(report.values[id],text=>requirement(rename(text,id),output,slots))
    args.forEach((_,i)=>{
      const key=id+'.'+i
      let symbol=inputs[i]
      if(op==='unpack'&&i===1){
        // The conclusion is shared even before the existential premise is known.
        const result=labels[id]
        symbol=symbol.replace(output,/^[∀∃]/.test(result)?'('+result+')':result)
      }
      labels[key]=fresh?symbol:faceType(expected[key],text=>requirement(rename(text,key),symbol,slots))
    })
    if(op==='subst'){
      const [from,to]=labels[id+'.0'].split(' = ')
      if(labels[id]===output)labels[id]='[□1 '+to+']'
      if(labels[id+'.1']===inputs[1])labels[id+'.1']='[□1 '+from+']'
    }
    if(op==='witness'){
      const item=expected[id+'.0']
      if(item.filled&&labels[id+'.1']===inputs[1])labels[id+'.1']='[□1 '+rename(item.name)+']'
    }
  }
  // Build unfinished applications from the same holes as their inputs.
  // These expressions belong to the display only, never to the proof.
  const byId=new Map(nodes.map(n=>[n.id,n]))
  // Different open arguments can appear together in a downstream expression.
  let next=0
  function expression(id){
    if(expressions.has(id))return expressions.get(id)
    const node=byId.get(id)
    if(!node||!visible.has(id)||!report.values[id].empty)return
    const {op,args}=node
    const inputs=args.map((src,i)=>{
      const key=id+'.'+i
      if(!visible.has(key))return
      if(src)return expression(src)
      const hole='○'+(++next)
      expressions.set(key,hole)
      return hole
    })
    const fn=op==='app'?inputs[0]:op==='succ'?'Nat.succ':op==='predNat'?'Nat.pred':null
    const arg=inputs.at(-1)
    const term=fn&&arg?fn+' '+(arg.includes(' ')?'('+arg+')':arg):'○'+(++next)
    expressions.set(id,term)
    return term
  }
  for(const {id,op,args} of nodes){
    const term=expression(id)
    if(term)labels[id]=term+' : '+labels[id]
    args.forEach((src,i)=>{
      const key=id+'.'+i,port=expected[key]
      if(port.suggestions||!visible.has(key))return
      const value=src?expression(src):expressions.get(key)
      if(!value)return
      if(!port.filled&&!port.name.startsWith('?'))return
      labels[key]=value+' : '+rename(displayType(port.type))
      if(op==='refl'&&!port.filled)labels[id]=value+' = '+value
    })
  }
  return labels
}
