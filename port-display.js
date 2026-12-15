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
