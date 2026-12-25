import {signature} from '../core/signatures.js'
import {calculations,formula,slotSymbol} from './port-pattern.js'
import {displayType} from '../core/proof.js'
// Aliases belong to the display only. Proof terms and Lean keep their original names.
const builtinTypes=['Nat','Bool','Int','Rat','Real','Complex','String','Prop','Type','Type 1','Q.Body']
const variable=/^[a-z][₀-₉]*$/u
const identifier=/[?a-zA-Z0-9₀-₉_'.]+/gu
const binder=/([∀∃]) (\S+) : ([^,]+),/gu
const alphabet='xyz',objects='abcdef'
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
    const alias=task.symbols||/^[abcd]$/.test(name)?name:available(objects,used)
    aliases.set(name,alias)
    used.add(alias)
  }
  for(const {term,label} of task.given)
    if(label&&/^q_\w+$/.test(term))aliases.set(term,label)
  const format=notationRules(task.symbols,aliases)
  const holes=new Map(),predicates=new Map(),nodes=report?.ir.nodes||[]
  const goals=report?report.ir.goals.map(g=>g.statement):task.goals
  for(const text of [task.context,...task.given.flatMap(g=>[g.label||g.term,g.type]),...goals]){
    for(const name of full(text).match(identifier)||[])used.add(name)
  }
  // Arbitrary objects share the given objects' alphabet, independently of quantifiers.
  for(const local of Object.values(report?.locals||{})){
    if(local.role==='assumption')continue
    const letters=local.role==='arbitrary'?objects:/→|^∀/.test(local.type)?'fg':alphabet
    const alias=available(letters,used)
    aliases.set(local.name,alias)
    used.add(alias)
  }
  const consumers=new Set([...(report?.ir.goals||[]).map(g=>g.root),...nodes.flatMap(n=>n.args)])
  for(const {id,op,args} of nodes){
    // Keep the slot on a witness whose output has no consumer yet.
    const schema=signature(op)
    if(schema.out.op==='∃'&&!consumers.has(id))holes.set(id,slotSymbol(schema.out.variable))
    if(op!=='unpack')continue
    const {types,facts}=report.ir
    const premise=types[facts[id].inputs[0]]
    const body=types[premise.body]
    if(premise.op!=='∃'||body.op!=='meta')continue
    // An open predicate applies to the bound variable in the rule, and to
    // the arbitrary object inside the proof of the rule.
    const {variable,body:family}=schema.inputs[0].type
    const apply=name=>formula(family,new Map([[variable,name]]))
    predicates.set(body.text,apply)
    const local=report.locals[nodes.find(n=>n.id===args[1])?.binds]
    if(local?.role==='arbitrary')aliases.set(body.text,apply(aliases.get(local.name)))
  }
  function full(text,key){
    return format(rename(text,key))
  }
  function rename(text,key){
    let hole=holes.get(key)
    if(!/[∀∃]/.test(text))return text.replace(identifier,n=>aliases.get(n)??n)
    // A binder shadows aliases only to the end of its parenthesized expression.
    const reserved=new Set()
    const declared=new Set([...text.matchAll(binder)].map(m=>m[2]))
    for(const token of text.match(identifier)||[])
      if(!declared.has(token))reserved.add(aliases.get(token)??token)
    const scopes=[{names:new Map(aliases),used:reserved}]
    let argument
    return text.replace(tokenPattern,(token,op,name,domain)=>{
      const {names,used}=scopes.at(-1)
      if(op){
        const alias=hole??available(alphabet,used)
        hole=null
        used.add(alias)
        names.set(name,alias)
        argument=alias
        return op+' '+alias+' : '+domain+','
      }
      // The first identifier can be a pending predicate, even after ¬.
      if(argument&&predicates.has(token))names.set(token,predicates.get(token)(argument))
      argument=null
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
    // A branch or recursion can still have an unknown result type.
    for(const {id,op,args} of nodes)if(calculations[op]){
      if(report.values[id].type.includes('?'))visible.add(id)
      args.forEach((_,i)=>{
        const key=id+'.'+i
        if(report.ports[key].type.includes('?'))visible.add(key)
      })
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
