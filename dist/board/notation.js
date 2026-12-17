// Aliases belong to the display only. Proof terms and Lean keep their original names.
const builtinTypes=['Nat','Bool','Int','Rat','String','Prop','Type','Type 1']
const variable=/^[a-z][₀-₉]*$/u
const identifier=/[?a-zA-Z0-9₀-₉_'.]+/gu
const binder=/([∀∃]) (\S+) : ([^,]+),/gu
const alphabet='xyz'
const tokenPattern=new RegExp(binder.source+'|[()]|'+identifier.source,'gu')
function available(letters,used){
  for(let i=0;;i++){
    const name=letters[i%letters.length]+(i<letters.length?'':String(Math.floor(i/letters.length)+1).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d]))
    if(!used.has(name))return name
  }
}

export function referencedFunction(given,formulas){
  return given.type.includes('→')&&formulas.some(text=>text.match(identifier)?.includes(given.term))
}

export function notation(task,report){
  const known=new Set(),aliases=new Map(),types=new Set(builtinTypes)
  const declarations=[...task.context.matchAll(/\(([^():]+) : ([^()]+)\)/g)]
  for(const [,names,type] of declarations)
    if(type==='Type')for(const name of names.split(' '))types.add(name)
  const objectType=type=>types.has(type)||/^(Option|List) \w+$/.test(type)
  for(const [,names,type] of declarations)
    if(objectType(type)&&type!=='Prop'&&type!=='Type')
      for(const name of names.split(' '))if(variable.test(name))known.add(name)
  for(const g of task.given)
    if(!g.local&&!g.constant&&objectType(g.type)&&variable.test(g.term))known.add(g.term)
  const used=new Set(task.given.filter(g=>!known.has(g.term)).map(g=>g.term))
  for(const name of [...known].sort()){
    const alias=/^[abcd]$/.test(name)?name:available('abcdef',used)
    aliases.set(name,alias)
    used.add(alias)
  }
  const binders=new Map(),nodes=report?.ir.nodes||[]
  const problem=new Set(used)
  const goals=report?report.ir.goals.map(g=>g.statement):task.goals
  for(const text of [task.context,...task.given.flatMap(g=>[g.label||g.term,g.type]),...goals]){
    for(const name of (text+' '+full(text)).match(identifier)||[])problem.add(name)
  }
  // A quantified goal supplies its own parameter. Invented names must be fresh.
  const handlers=new Set(nodes.flatMap(({op,args})=>
    op==='unpack'||op==='induction'?[args[1]]:op==='strong'?[args[0]]:[]))
  const taken=new Set(problem)
  for(const local of Object.values(report?.locals||{})){
    if(local.role==='assumption')continue
    const preferred=!handlers.has(local.owner)&&report.values[local.owner].type.match(/^∀ ([xyz]) :/)?.[1]
    const letters=local.role==='parameter'&&/→|^∀/.test(local.type)?'fg':alphabet
    const alias=preferred&&!used.has(preferred)?preferred:available(letters,taken)
    aliases.set(local.name,alias)
    used.add(alias)
    taken.add(alias)
  }
  // Rename only binders introduced by the rule, leaving its conclusion intact.
  const consumers=new Set([...(report?.ir.goals||[]).map(g=>g.root),...nodes.flatMap(n=>n.args)])
  for(const {id,op,args} of nodes){
    // Evidence fixes the predicate and witness, not the goal's binder name.
    if(op==='witness'&&!consumers.has(id))binders.set(id,['○2'])
    if(!['unpack','induction','strong'].includes(op))continue
    const index=op==='strong'?0:1
    const handler=args[index]
    const local=report.locals[nodes.find(n=>n.id===handler)?.binds]
    const reserved=new Set(problem)
    for(const name of full(report.values[id].type).match(identifier)||[])reserved.add(name)
    const first=local?.role==='arbitrary'?aliases.get(local.name):available(alphabet,reserved)
    const names=[first]
    reserved.add(first)
    if(op==='strong')names.push(available(alphabet,reserved))
    if(op==='unpack'){
      binders.set(id+'.0',names)
      // An open handler shares the existential premise's predicate application.
      const {types,facts}=report.ir
      const premise=types[facts[id].inputs[0]]
      const body=types[premise.body]
      if(premise.op==='∃'&&body.op==='meta')aliases.set(body.text,'[□1 '+first+']')
      if(nodes.some(n=>n.id===args[0]&&n.op==='witness')&&!report.ir.goals.some(g=>g.root===args[0]))
        binders.set(args[0],names)
    }
    binders.set(id+'.'+index,names)
    if(local?.role==='arbitrary')binders.set(handler,names)
  }
  function full(text,key){
    const introduced=binders.get(key)
    let index=0
    if(!/[∀∃]/.test(text))return text.replace(identifier,n=>aliases.get(n)??n)
    // A binder shadows aliases only to the end of its parenthesized expression.
    const reserved=new Set()
    const declared=new Set([...text.matchAll(binder)].map(m=>m[2]))
    for(const token of text.match(identifier)||[])
      if(!declared.has(token)&&aliases.has(token))reserved.add(aliases.get(token))
    const scopes=[{names:new Map(aliases),used:reserved}]
    return text.replace(tokenPattern,(token,op,name,domain)=>{
      const {names,used}=scopes.at(-1)
      if(op){
        const preferred=introduced?.[index++]??(/^[xyz]$/.test(name)?name:null)
        const alias=preferred&&!used.has(preferred)?preferred:available(alphabet,used)
        used.add(alias)
        names.set(name,alias)
        return op+' '+alias+' : '+domain+','
      }
      if(token==='(')scopes.push({names:new Map(names),used:new Set(used)})
      if(token===')'&&scopes.length>1)scopes.pop()
      return names.get(token)??token
    })
  }
  // Keep simple type matching uncluttered. A term matters when another
  // object has the same type or a formula refers to the object itself.
  function givenLabel(index,type){
    const given=task.given[index]
    const other=task.given.filter((_,i)=>i!==index)
    const formulas=[...task.goals,...other.map(g=>g.type)]
    // Use the exact function symbol players see in the formula.
    if(!objectType(given.type)){
      return referencedFunction(given,formulas)?full(given.term)+' : '+type:type
    }
    const named=other.some(g=>g.type===given.type)||formulas.some(text=>
      text.match(identifier)?.includes(given.term)||[...text.matchAll(binder)].some(m=>m[3]===given.type))
    return named?full(given.label||given.term)+' : '+type:type
  }
  return {full,givenLabel}
}
export const compact=text=>text.replace(binder,'$1$2 →')
