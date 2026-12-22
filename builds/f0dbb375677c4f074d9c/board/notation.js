import {signature} from '../core/signatures.js'
import {formula,slotSymbol} from './port-pattern.js'
import {displayType} from '../core/proof.js'
// Aliases belong to the display only. Proof terms and Lean keep their original names.
const builtinTypes=['Nat','Bool','Int','Rat','Real','Complex','String','Prop','Type','Type 1','Q.Body']
const variable=/^[a-z][₀-₉]*$/u
const identifier=/[?a-zA-Z0-9₀-₉_'.]+/gu
const binder=/([∀∃]) (\S+) : ([^,]+),/gu
const alphabet='xyz'
// Match arguments only in the course's prefix notation. This affects the
// rendered formula, never substitution, grading or the exported statement.
function notationRules(symbols,aliases){
  const rules=new Map()
  for(const [name,value] of Object.entries(symbols||{})){
    const arity=Math.max(0,...Array.from(value.matchAll(/\$([1-9])/g),m=>+m[1]))
    if(!arity&&variable.test(name))aliases.set(name,value)
    else rules.set(name,{arity,value})
  }
  if(!rules.size)return text=>text
  // Read parenthesized arguments before rendering aliases such as ½ or (1,0).
  // A nested application can be displayed without a second pair of brackets.
  const atom=/[?\p{L}\p{N}_.']+|§\d+§/uy
  return function render(text,group=false){
    let result='',start=0,single=false
    for(const token of text.matchAll(identifier)){
      const rule=rules.get(token[0])
      if(!rule||token.index<start)continue
      let end=token.index+token[0].length
      const args=[]
      while(args.length<rule.arity&&text[end]===' '){
        const pos=end+1
        if(text[pos]==='('){
          let depth=1
          end=pos+1
          while(depth&&end<text.length){
            depth+=+(text[end]==='(')-+(text[end]===')')
            end++
          }
          if(depth)break
          args.push(render(text.slice(pos+1,end-1),true))
        }else{
          atom.lastIndex=pos
          const [arg]=atom.exec(text)||[]
          if(!arg)break
          const sub=rules.get(arg)
          args.push(sub?.arity===0?sub.value:arg)
          end=atom.lastIndex
        }
      }
      if(args.length!==rule.arity)continue
      single=token.index===0&&end===text.length
      const value=rule.value.replace(/\$([1-9])/g,(_,n)=>args[n-1])
      const negated=text[token.index-1]==='¬'&&/[=<>≤≥∈∼]/.test(value)
      result+=text.slice(start,token.index)+(negated?'('+value+')':value)
      start=end
    }
    result+=text.slice(start)
    return group&&!single?'('+result+')':result
  }
}
const tokenPattern=new RegExp(binder.source+'|[()]|'+identifier.source,'gu')
function available(letters,used){
  for(let i=0;;i++){
    const name=letters[i%letters.length]+(i<letters.length?'':String(Math.floor(i/letters.length)+1).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d]))
    if(!used.has(name))return name
  }
}

function objectTypes(declarations,given){
  const types=new Set(builtinTypes)
  for(const input of given)if(input.trial)types.add(input.type)
  for(const [,names,type] of declarations)
    if(type==='Type')for(const name of names.split(' '))types.add(name)
  return type=>types.has(type)||/^(Option|List|Set|Finset|Fin|ZMod|Polynomial) \w+$/.test(type)
}
const declarationsOf=context=>[...context.matchAll(/\(([^():]+) : ([^()]+)\)/g)]

// Keep the expression shown in a formula, but never expose generated theorem IDs.
export function givenName(given,named){
  if(named&&!given.term.startsWith('q_'))return given.term
  return given.label||given.term
}

export function notation(task,report){
  const known=new Set(),aliases=new Map()
  const declarations=declarationsOf(task.context),objectType=objectTypes(declarations,task.given)
  for(const [,names,type] of declarations)
    if(objectType(type)&&type!=='Prop'&&type!=='Type')
      for(const name of names.split(' '))if(variable.test(name))known.add(name)
  for(const g of task.given)
    if(!g.local&&!g.constant&&objectType(g.type)&&variable.test(g.term))known.add(g.term)
  const used=new Set(task.given.filter(g=>!known.has(g.term)).map(g=>g.term))
  for(const name of [...known].sort()){
    const alias=task.symbols||/^[abcd]$/.test(name)?name:available('abcdef',used)
    aliases.set(name,alias)
    used.add(alias)
  }
  for(const {term,label} of task.given)
    if(label&&/^q_\w+$/.test(term))aliases.set(term,label)
  const format=notationRules(task.symbols,aliases)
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
    const preferred=!handlers.has(local.owner)&&report.values[local.owner].type.match(/^∀ ([xyz])[₀-₉]* :/)?.[1]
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
    const schema=signature(op)
    if(schema.out.op==='∃'&&!consumers.has(id))binders.set(id,[slotSymbol(schema.out.variable)])
    const index=schema.inputs.findIndex(p=>p.type.op==='∀')
    if(index<0)continue
    const handler=args[index]
    const local=report.locals[nodes.find(n=>n.id===handler)?.binds]
    const reserved=new Set(problem)
    for(const name of full(report.values[id].type).match(identifier)||[])reserved.add(name)
    const first=local?.role==='arbitrary'?aliases.get(local.name):available(alphabet,reserved)
    const names=[first]
    reserved.add(first)
    if(schema.inputs[index].type.body.left?.op==='∀')names.push(available(alphabet,reserved))
    if(schema.inputs[0].type.op==='∃'){
      binders.set(id+'.0',names)
      // An open handler shares the existential premise's predicate application.
      const {types,facts}=report.ir
      const premise=types[facts[id].inputs[0]]
      const body=types[premise.body]
      if(premise.op==='∃'&&body.op==='meta'){
        const {variable,body:family}=schema.inputs[0].type
        aliases.set(body.text,formula(family,new Map([[variable,first]])))
      }
      if(nodes.some(n=>n.id===args[0]&&n.op==='witness')&&!report.ir.goals.some(g=>g.root===args[0]))
        binders.set(args[0],names)
    }
    binders.set(id+'.'+index,names)
    if(local?.role==='arbitrary')binders.set(handler,names)
  }
  function full(text,key){
    return format(rename(text,key))
  }
  function rename(text,key){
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
        const preferred=introduced?.[index++]??(task.symbols||/^[xyz]$/.test(name)?name:null)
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
  // The author selects one policy for the entire task. Proof terms
  // remain hidden even when data and functions are named.
  const visible=new Set()
  if(task.showTerms){
    const data=type=>!/^[∀∃]/.test(type)&&objectType(type.split(' → ').at(-1))
    task.given.forEach(({type},i)=>{if(data(type))visible.add('s'+i)})
    if(report)for(const [key,v] of Object.entries({...report.values,...report.ports})){
      if(!/[?…]/.test(v.type)&&data(v.type))visible.add(key)
    }
  }
  function goalLabel(index){
    const type=full(displayType(task.goals[index]))
    const term=task.showTerms&&task.goalTerms?.[index]
    return term?full(term)+' : '+type:type
  }
  function givenLabel(index,type){
    const given=task.given[index]
    if(!visible.has('s'+index))return type
    return full(givenName(given,true))+' : '+type
  }
  return {full,givenLabel,goalLabel,visible}
}
export const compact=text=>text.replace(binder,'$1$2 →')
