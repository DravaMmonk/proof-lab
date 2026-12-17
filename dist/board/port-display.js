import {slotIndex} from './term-index.js'
import {displayType,negationArrow,escapesScope,loop,typeConflicts} from '../core/proof.js'

export function matchingPorts(board,task,selected,candidates){
  const fromInput=selected.includes('.')
  const existing=new Set(typeConflicts(board,task))
  return candidates.filter(key=>{
    if(key.includes('.')===fromInput)return false
    const [input,src]=fromInput?[selected,key]:[key,selected]
    const owner=input.split('.')[0]
    if(board.links[input]===src||loop(board.links,src,owner))return false
    const next={...board,links:{...board.links,[input]:src}}
    if(escapesScope(next))return false
    return typeConflicts(next,task).every(id=>id!==owner&&id!==src&&existing.has(id))
  })
}

// Output first, then inputs in socket order. IDs are local to a component.
// Repeated IDs of the same shape share a constraint, not necessarily a wire.
const fn='□1 → □2',rule='◇1 → ◇2',both='◇1 ∧ ◇2',either='◇1 ∨ ◇2'
const eq='○1 = ○2',le='○1 ≤ ○2',allNat='∀○1 → [□1 ○1]'
const signatures={
  app:['□2',fn,'□1'],bind:[fn,'□2'],twice:['□1 → □1','□1 → □1'],
  pair:[both,'◇1','◇2'],left:['◇1',both],right:['◇2',both],andSwap:['◇2 ∧ ◇1',both],
  split:['◇3',both,'◇1 → ◇2 → ◇3'],inl:[either,'◇1'],inr:[either,'◇2'],
  either:['◇1 ∨ ◇2 → ◇3','◇1 → ◇3','◇2 → ◇3'],absurd:['◇1','⊥'],em:['◇1 ∨ ¬◇1'],
  contra:['¬◇1',rule,'¬◇2'],dne:['◇1','¬¬◇1'],
  witness:['∃○2 → [□1 ○2]','○1','[□1 ○1]'],unpack:['◇2','∃○1 → [□1 ○1]','∀○1 → [□1 ○1] → ◇2'],
  refl:['○1 = ○1','○1'],symm:['○2 = ○1',eq],trans:['○1 = ○3',eq,'○2 = ○3'],
  congr:['○3 ○1 = ○3 ○2','○3',eq],subst:['[□1 ○2]',eq,'[□1 ○1]'],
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
  fact.inputs.forEach((type,i)=>bind(symbols[i+1],type))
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
  // Keep named objects and assumptions visible at matching inputs.
  const local=report.locals[node?.args[index]]
  if(local&&local.role!=='parameter'&&port.filled&&rename(displayType(local.type))===text)
    return rename(local.name)+' : '+text
  if(op==='witness'&&index==='1'){
    if(port.type.includes('?x'))return rename(displayType(port.type)).replace(/\?x[₀-₉]+/gu,'○1')
    return text
  }
  const instantiate=index==='1'&&report.values[id]?.rule==='代入特例'
  const item=['witness','refl','congr'].includes(op)&&index==='0'
  const symbol=op==='congr'?'○3':'○1'
  if(!instantiate&&(!item||text===symbol))return text
  const resolved=port.filled||item&&!port.name.startsWith('?')
  const term=resolved&&rename(displayType(port.type))===text?rename(port.name):symbol
  return term+' : '+text
}
export function portDetail(value,type,port,rename,slots,face){
  const inferred=port&&!port.connected&&!port.name.startsWith('?')&&port.name
  const item=port&&face?.match(/^(○\d+)(?: : |$)/u)?.[1]
  const term=value&&!value.msg&&value.term||inferred||item||'?'
  const arrow=negationArrow(type)
  const fullType=type.includes('?')&&!item&&/[□◇○]/.test(face)?face:rename(displayType(type))
  const text=rename(term)+' : '+fullType+(arrow?' ≡ '+rename(arrow):'')
  return {text:slots(text),negation:!!arrow}
}

export const faceType=(value,format=text=>text)=>(value.suggestions??[value.type]).map(format).join(' / ')

export function socketLabels(report,expected=report.ports,rename=text=>text){
  const labels={}
  report.ir.given.forEach((_,i)=>labels['s'+i]=rename(displayType(report.values['s'+i].type)))
  for(const [id,v] of Object.entries(report.locals))labels[id]=slotIndex()(displayType(rename(v.type)))
  // Keep the catalog pattern until a wire constrains the component.
  const {nodes,goals}=report.ir
  const sources=new Set([...goals.map(g=>g.root),...nodes.flatMap(n=>n.args)])
  for(const {id,op,args} of nodes){
    const symbols=portSymbols(op),[output,...inputs]=symbols
    const slots=componentSlots(report.ir,id,symbols)
    const unresolvedItem=op==='refl'&&expected[id+'.0'].name.startsWith('?')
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
  return labels
}

// Diagnose only the component that introduced a conflict. An incomplete
// proof or a failing behavioural example is not a malformed input.
export function invalidInputs(board,report,probe){
  const invalid=new Set()
  const failed=(v,id)=>v?.id===id&&v.msg&&!v.empty
  report.results.forEach((r,i)=>{
    if(r.pass)return
    const key='t'+i+'.0',root=board.links[key]
    if(!root)return
    if(failed(r,'t'+i)&&r.msg.startsWith('类型不匹配'))invalid.add(key)
    // A goal can constrain a partially filled constructor. Infer its input
    // types without the supplied values to catch reversed premises early.
    if(!invalid.has(key)&&!r.empty)return
    const inputs=Object.keys(board.links).filter(k=>k.startsWith(root+'.'))
    if(!inputs.length)return
    const links={...board.links}
    for(const k of inputs)delete links[k]
    const expected=probe(links).ports
    for(const k of inputs){
      const src=report.values[board.links[k]],type=expected[k]?.type
      if(type&&src?.type&&!src.msg&&!/[?…]/.test(type+src.type)&&type!==src.type)invalid.add(k)
    }
  })
  for(const {id} of board.nodes){
    if(!failed(report.values[id],id))continue
    if(report.values[id].outputConflict){
      // Check each consumer independently when the same function fans out.
      const outputs=Object.keys(board.links).filter(k=>board.links[k]===id)
      const links={...board.links}
      for(const k of outputs)delete links[k]
      for(const k of outputs){
        if(outputs.length===1||probe({...links,[k]:id}).values[id].outputConflict)invalid.add(k)
      }
      continue
    }
    const keys=Object.keys(board.links).filter(k=>k.startsWith(id+'.')).sort()
    if(!keys.length)continue
    // Isolate each input using the same type checker as the live board.
    const links={...board.links}
    for(const k of keys)delete links[k]
    if(failed(probe(links).values[id],id))continue
    if(keys.length===1){invalid.add(keys[0]);continue}
    const wrong=keys.filter(k=>failed(probe({...links,[k]:board.links[k]}).values[id],id))
    if(wrong.length)wrong.forEach(k=>invalid.add(k))
    else if(keys.length>1){
      // When two valid inputs disagree, the first determines the second.
      invalid.add(keys[1])
    }
  }
  return invalid
}
