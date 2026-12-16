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

// Keep connected faces identical to their source. For an empty socket prefer
// a concrete requirement, then a short role with the inferred type.
export function inputLabel(role,port,face){
  if(port.connected)return face
  if(!face.includes('?'))return face.length<=12?face:role
  const type=port.type
  if(type.includes('?')||role.length>=4||role==='自然数')return role
  if(type.length<=3)return role+' '+type
  return type.length<=9?type:role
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
