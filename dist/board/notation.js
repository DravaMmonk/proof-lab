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

function objectTypes(declarations){
  const types=new Set(builtinTypes)
  for(const [,names,type] of declarations)
    if(type==='Type')for(const name of names.split(' '))types.add(name)
  return type=>types.has(type)||/^(Option|List) \w+$/.test(type)
}
const declarationsOf=context=>[...context.matchAll(/\(([^():]+) : ([^()]+)\)/g)]

// Names matter in formulas, computations checked by value, and inputs
// that consume a particular term. Proofs of a proposition stay anonymous.
export function visibleTerms(task,report){
  const object=objectTypes(declarationsOf(task.context))
  const data=type=>!/[∀∃]/.test(type)&&object(type.split(' → ').at(-1))
  const formulas=[...task.goals,...task.given.map(g=>g.type)]
  const mentions=new Set(formulas.flatMap(text=>text.match(identifier)||[]))
  const domains=new Set(formulas.flatMap(text=>[...text.matchAll(binder)].map(m=>m[3])))
  const named=new Set()
  task.given.forEach(({term,type},i)=>{
    if(data(type)&&(task.behavior||mentions.has(term)||domains.has(type)))named.add('s'+i)
  })
  if(!report)return named
  const {nodes}=report.ir
  const calculations=[]
  for(const {id,op,args,binds} of nodes){
    const value=report.values[id]
    if(['refl','witness','congr'].includes(op)&&args[0])named.add(args[0])
    if(value.rule==='代入特例'&&args[1])named.add(args[1])
    if(!data(value.type))continue
    if(task.behavior||op==='succ'&&mentions.has('Nat.succ')||op==='predNat'&&mentions.has('Nat.pred'))named.add(id)
    calculations.push([id,...args,binds].filter(key=>key&&data(report.values[key].type)))
  }
  // Propagate in both directions, independent of placement order.
  let size
  do{
    size=named.size
    for(const group of calculations)if(group.some(id=>named.has(id)))for(const id of group)named.add(id)
  }while(size!==named.size)
  return named
}

// Keep the expression shown in a formula, but never expose generated theorem IDs.
export function givenName(given,behavior){
  if(given.type.includes('→')&&!behavior&&!given.term.startsWith('q_'))return given.term
  return given.label||given.term
}

export function notation(task,report){
  const known=new Set(),aliases=new Map()
  const declarations=declarationsOf(task.context),objectType=objectTypes(declarations)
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
  const visible=visibleTerms(task,report)
  function givenLabel(index,type){
    const given=task.given[index]
    if(!visible.has('s'+index))return type
    return full(givenName(given,task.behavior))+' : '+type
  }
  return {full,givenLabel,visible}
}
export const compact=text=>text.replace(binder,'$1$2 →')
