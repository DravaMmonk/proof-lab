// Proposition-valued declarations from the course prelude, indexed by arity.
// In particular Q.Body is data, even though Q.Shrinks is a proposition.
const prelude=new Map([
  ...'True False Q.AddLaws Q.MulLaws Q.Distrib Q.RingLaws Q.Inverses Q.FieldLaws Q.EvenRule Q.Shrinks'.split(' ').map(n=>[n,0]),
  ...'Q.Step Q.Least Q.Falls Q.Root Q.Smaller Q.ConsStep Q.BitSpec'.split(' ').map(n=>[n,1])
])
export function portDisplay(report,names){
  const {context,types,facts,given}=report.ir
  const predicates=new Map(prelude)
  function declare(vars,type){
    if(!/(^|→\s*)Prop$/.test(type))return
    const arity=type.split('→').length-1
    for(const v of vars.split(/\s+/))predicates.set(v,arity)
  }
  for(const [,vars,type] of context.matchAll(/\(([^():]+) : ([^()]+)\)/g))declare(vars,type)
  for(const g of given)declare(g.term,g.type)
  const memo=new Map()
  function proposition(index){
    if(memo.has(index))return memo.get(index)
    let t=types[index],answer=false
    // A dependent function into a proposition is itself a proof type.
    if(t.op==='∀'||t.op==='→')answer=proposition(t.body??t.right)
    else if(t.op==='meta')answer=t.prop
    else if(['∧','∨','∃','=','≤','<'].includes(t.op))answer=true
    else{
      let args=0
      while(t.op==='pred'){args++;t=types[t.left]}
      if(t.op==='atom'){
        // The course parser keeps e.g. P 0 and P [] as atoms.
        const [head,...tail]=t.text.split(/\s+/)
        answer=t.text.includes(' ≠ ')||predicates.get(head)===args+tail.length
      }
    }
    memo.set(index,answer)
    return answer
  }
  const display={...names}
  for(const [id,f] of Object.entries(facts)){
    if(proposition(f.type))display[id]=report.values[id].type
    f.inputs?.forEach((type,i)=>{
      const key=id+'.'+i
      if(proposition(type))display[key]=report.ports[key].type
    })
  }
  return display
}

// Output first, then inputs in socket order. IDs are local to a component.
// Repeated IDs of the same shape share a constraint, not necessarily a wire.
const fn='□1 → □2',rule='◇1 → ◇2',both='◇1 ∧ ◇2',either='◇1 ∨ ◇2'
const eq='○1 = ○2',le='○1 ≤ ○2',allNat='∀ ○1, ◇1'
const signatures={
  app:['□2',fn,'□1'],bind:[fn,'□2'],twice:['□1 → □1','□1 → □1'],
  pair:[both,'◇1','◇2'],left:['◇1',both],right:['◇2',both],andSwap:['◇2 ∧ ◇1',both],
  split:['◇3',both,'◇1 → ◇2 → ◇3'],inl:[either,'◇1'],inr:[either,'◇2'],
  either:['◇1 ∨ ◇2 → ◇3','◇1 → ◇3','◇2 → ◇3'],absurd:['◇1','⊥'],em:['◇1 ∨ ¬◇1'],
  contra:['¬◇1',rule,'¬◇2'],dne:['◇1','¬¬◇1'],
  witness:['∃ ○1, ◇1','○1','◇1'],unpack:['◇2','∃ ○1, ◇1','∀ ○1, ◇1 → ◇2'],
  refl:['○1 = ○1','○1'],symm:['○2 = ○1',eq],trans:['○1 = ○3',eq,'○2 = ○3'],
  congr:['○3 ○1 = ○3 ○2','○3',eq],subst:['◇2',eq,'◇1'],
  addEq:['○1 + ○3 = ○2 + ○4',eq,'○3 = ○4'],mulEq:['○1 × ○3 = ○2 × ○4',eq,'○3 = ○4'],
  succ:['ℕ','ℕ'],predNat:['ℕ','ℕ'],leChain:['○1 ≤ ○3',le,'○2 ≤ ○3'],leAnti:[eq,le,'○2 ≤ ○1'],
  choose:['Bool → □1','⊥:□1','⊤:□1'],recur:['ℕ → □1','□1','ℕ → □1 → □1'],
  induction:[allNat,'◇1(0)','◇1(○1) → ◇1(○1+1)'],strong:[allNat,'∀ ○1, ◇1']
}
export const portSymbols=kind=>signatures[kind.startsWith('bind')?'bind':kind]

// Preserve the index of a remaining hole when a neighbouring slot resolves.
// For example, substituting A in □1 → □2 must leave A → □2.
function requirement(text,symbol){
  if(!text.includes('?'))return text
  const slots=symbol?.match(/[□◇○]\d+/gu)??[]
  const atom=/\?[APBxfh][₀-₉]+|[\p{L}\p{N}_.]+/gu
  const tokens=text.match(atom)??[]
  const ids=new Map()
  let index=0
  const shape=text.replace(atom,token=>{
    const slot=slots[index++]
    if(!token.startsWith('?'))return token
    const kind=token[1]==='P'?'◇':'xf'.includes(token[1])?'○':'□'
    if(!ids.has(token))ids.set(token,tokens.length===slots.length?slot:kind+(ids.size+1))
    return ids.get(token)
  })
  if(symbol&&(shape.length>24||tokens.every(t=>t.startsWith('?'))))return symbol
  return shape
}
export function socketLabels(report,names){
  const {nodes,goals}=report.ir
  if(!names)return Object.fromEntries(nodes.map(({id,op})=>{
    const value=report.values[id]
    return [id,value.empty?portSymbols(op)[0]:value.type]
  }))
  const labels=portDisplay(report,names)
  for(const id of Object.keys(report.locals))labels[id]=requirement(labels[id])
  // Untouched components use exactly the same symbols as the catalog.
  const sources=new Set([...goals.map(g=>g.root),...nodes.flatMap(n=>n.args)])
  for(const {id,op,args} of nodes){
    const [output,...inputs]=portSymbols(op),v=report.values[id]
    const fresh=!sources.has(id)&&!args.some(Boolean)
    labels[id]=fresh?output:requirement(v.term?labels[id]:v.type,output)
    args.forEach((src,i)=>{
      if(src)return
      const key=id+'.'+i
      const face=labels[key].includes('?')?report.ports[key].type:labels[key]
      labels[key]=fresh||face.length>12||op==='choose'?inputs[i]:requirement(face,inputs[i])
    })
  }
  // Only concrete case names travel over a wire. Unresolved numbers belong
  // to the receiving component, even if the source was placed later.
  for(const {id,op,args} of nodes)args.forEach((src,i)=>{
    if(!src)return
    const key=id+'.'+i
    labels[key]=/[□◇○]/u.test(labels[src])
      ?requirement(report.ports[key].type,portSymbols(op)[i+1]):labels[src]
  })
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
