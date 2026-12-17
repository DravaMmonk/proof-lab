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
  for(const local of Object.values(report?.locals||{})){
    if(local.role==='assumption')continue
    const preferred=report.values[local.owner].type.match(/^∀ ([xyz]) :/)?.[1]
    const letters=local.role==='parameter'&&/→|^∀/.test(local.type)?'fg':alphabet
    const alias=preferred&&!used.has(preferred)?preferred:available(letters,used)
    aliases.set(local.name,alias)
    used.add(alias)
  }
  // Both premises open the same witness. Keep the conclusion's names
  // available inside the handler even before the output is connected.
  const witnesses=new Map()
  for(const {id,op} of report?.ir.nodes||[]){
    if(op!=='unpack')continue
    const formulas=report.ir.goals.map(g=>full(g.statement))
    formulas.push(full(report.values[id].type))
    const witness=available(alphabet,new Set(formulas.join(' ').match(identifier)))
    witnesses.set(id+'.0',witness)
    witnesses.set(id+'.1',witness)
  }
  function full(text,key){
    let witness=witnesses.get(key)
    if(witness&&/^[∀∃]x →/.test(text))return text.replace(/\bx\b/g,witness)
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
        const preferred=witness??(/^[xyz]$/.test(name)?name:null)
        witness=null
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
    if(!objectType(given.type))return type
    const other=task.given.filter((_,i)=>i!==index)
    const formulas=[...task.goals,...other.map(g=>g.type)]
    const named=other.some(g=>g.type===given.type)||formulas.some(text=>
      text.match(identifier)?.includes(given.term)||[...text.matchAll(binder)].some(m=>m[3]===given.type))
    return named?full(given.label||given.term)+' : '+type:type
  }
  return {full,givenLabel}
}
export const compact=text=>text.replace(binder,'$1$2 →')
