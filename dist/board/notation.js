import {courseTemplate,variable,identifier,notationRules,available} from './course-symbols.js'
import {signature} from '../core/signatures.js'
import {calculations,formula,slotSymbol} from './port-pattern.js'
import {displayType} from '../core/proof.js'
// Aliases belong to the display only. Proof terms and Lean keep their original names.
const builtinTypes=['Nat','Bool','Int','Rat','Real','Complex','String','Prop','Type','Type 1','Q.Body']
const binder=/([∀∃]) (\S+) : ([^,]+),/gu
const alphabet='xyz',objects='abcdef'
const tokenPattern=new RegExp(binder.source+'|[()]|'+identifier.source,'gu')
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

// The goal card shows the map. Its case row shows the value at the chosen argument.
const expressions={
  截断减法:'max(a−n,0)',折半:'⌊n/2⌋',计数器:'2 ∣ n',二进制位数:'ℓ₂(n)',
  判零:'n = 0',编号相等:'a = b',自然数小于:'a < b',次序:'a ≤ b',
  整数差:'a−b',整数分母:'↑分母(a)',
  列表长度:'|xs|',列表总和:'∑(xs)',集合差:'a ∖ b',包含:'a ⊆ b',
  绝对值:'|a|',相反数:'−a',整数距离:'|a−b|',两倍:'2a',异或:'a ⊕ b',
  自然数不超过:'a ≤ b',较小值:'min(a,b)',较大值:'max(a,b)',
  整数加法:'a+b',整数乘法:'a×b',有理数加法:'a+b',有理数乘法:'a×b',有理数除法:'a/b',
  有理数取反:'−a',倒数:'a⁻¹',有理数一:'1',否定:'¬a',等价:'a ⇔ b'
}
function goalExpression(task,i){
  const term=task.goalTerms[i]
  // The same name may also be a free choice coupled to a different
  // output (e.g. a scale and its reciprocal), with no given a at all.
  if(task.goals.length===1)return expressions[term]
  if(term==='退进')return 'S(pred(n))'
  if(term==='进退')return 'pred(S(n))'
}
export function caseExpression(task,i){
  const term=task.goalTerms[i]
  if(term==='集合差')return '(a ∖ b)(x)'
  return goalExpression(task,i)??term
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
  const cards=[...task.given,...Object.values(task.laws||{})]
  for(const {term,label} of cards)
    if(label&&/^q_\w+$/.test(term))aliases.set(term,label)
  // Number proofs by their source, not by the spelling of their Lean terms.
  // Data, holes and unconnected ports keep their own notation.
  const proofs=new Map()
  const dataType=type=>objectType(type.split(' → ').at(-1))||
    /^(?:Q\.(?:Vec|Sample|Wave|Expansion)|Nat\.Primes|Approx)$/.test(type)
  for(const [key,symbol] of Object.entries(task.symbols||{}))
    for(const h of courseTemplate(key,symbol).match(/h[₀-₉]+/gu)||[])used.add(h)
  let number=0
  function proofName(id,type){
    if(dataType(type)||/[?…]/.test(type))return
    let name
    do name='h'+String(++number).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])
    while(used.has(name))
    proofs.set(id,name)
    used.add(name)
    return name
  }
  task.given.forEach(({term,type},i)=>{
    const name=proofName('s'+i,type)
    if(name&&/^[a-z]\w*$/.test(term))aliases.set(term,name)
  })
  for(const [id,local] of Object.entries(report?.locals||{})){
    if(local.role!=='assumption')continue
    const name=proofName(id,local.type)
    if(name)aliases.set(local.name,name)
  }
  for(const {id} of report?.ir.nodes||[]){
    const value=report.values[id]
    if(value.term&&!value.msg&&!value.empty)proofName(id,value.type)
  }
  const format=notationRules(task.symbols,aliases,declarations)
  const goals=(report?.ir||task).goals.map(g=>g.statement||g)
  const vocabulary=[task.context,...cards.map(g=>g.type),...goals].join(' ')
  const hasOrder=/Q\.(Falls|Least) P/.test(vocabulary)
  const hasRoot=vocabulary.includes('Q.Root')
  // Quotients inherit the carrier of the relation in this example.
  const relations=new Map(),propositions=new Set()
  for(const [,names,type] of declarations){
    if(type==='Prop')for(const n of names.split(' '))propositions.add(n)
    const pair=type.match(/^(\w+) → \1 → Prop$/)
    if(pair)for(const n of names.split(' '))relations.set(n,pair[1])
  }
  const rational=vocabulary.includes('q.den')
  if(rational)aliases.set('q','q')
  const params=new Map()
  if(task.sample)for(const g of task.given){
    const key=g.label?.match(/ ([a-z])$/)?.[1]
    if(key)params.set(key,g.term)
  }
  const holes=new Map(),predicates=new Map(),nodes=report?.ir.nodes||[]
  for(const text of [task.context,...cards.flatMap(g=>[g.label||g.term,g.type]),...goals]){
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
    const schema=signature(op,report.ir)
    if(schema.out.op==='∃'&&schema.out.variable&&!consumers.has(id))holes.set(id,slotSymbol(schema.out.variable))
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
  function prose(text){
    if(text.includes('Injective f')){
      const map=declarations.find(([,name,type])=>(name==='f'||name==='fn')&&/^\w+ → \w+$/.test(type))
      if(map)text=text.replace(/(?<![.\w])Injective f\b/g,'(f : '+map[2].replace('→','↪')+')')
    }
    if(task.symbols?.['Q.lifted'])text=text.replace(/\bL\(s\)/g,'L(s,χ₀)')
    if(task.symbols?.['Q.divisorOne'])text=text.replace(/(Λ|log|u) [*×] (?=[uμδ])/g,'$1 ∗ ')
    return text
  }
  function full(text,key){
    let t=rename(prose(text),key)
    // Keep the existential, its negation and the descent lemma in the
    // same vocabulary, even on a partly connected circuit.
    if(hasOrder||hasRoot){
      const set=hasRoot?'D':'A'
      t=t.replace(/¬\(∃ (\w+) : Nat, (?:P|Q\.Root) \1\)/g,set+' = ∅')
        .replace(/∃ (\w+) : Nat, (?:P|Q\.Root) \1(?=$|\))/gu,set+' ≠ ∅')
    }
    if(task.symbols?.['Q.divisorOne'])t=t.replaceAll(' * ',' ∗ ')
    t=t.replace(/\bQuot (\w+)/g,(all,r)=>relations.has(r)?relations.get(r)+'/∼_{'+r+'}':all)
    if(propositions.size)t=t.replace(/\b([A-Z]) → /g,(all,n)=>propositions.has(n)?n+' ⇒ ':all)
    return format(t)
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
        // Reserve x for the asymptotic variable inside ψ(x), O(…), R(d,x).
        const roles=task.symbols&&(
          domain.includes('→')?(vocabulary.includes('Q.Majorant')?'u':'fgh'):
          domain.startsWith('Q.Draft')?'h':
          domain==='Nat.Primes'?'dp':
          domain==='Prop'?'PQR':
          domain==='Real'&&name==='e'?'ε':
          domain==='Real'&&/^(a|c)$/.test(name)&&/Q\.(bound|psiUpper)/.test(text)?'C':
          domain==='Real'&&new RegExp('Q\\.(?:goodHeight|large|countZeta) '+name+'\\b').test(text)?'t':
          domain==='Real'&&name==='t'?'t':
          domain==='Nat'&&/^[kn]$/.test(name)?name:
          domain==='Complex'&&name==='s'?'s':null)
        const alias=hole??available(roles||(domain.includes('→')?'fgh':alphabet),used)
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
  // Once names are introduced, executable exercises can show the live
  // computation even when their goal only prescribes a type.
  const visible=new Set()
  if(task.showTerms||task.features?.named&&task.behavior){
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
    const type=full(displayType(goals[index]))
    let term=task.showTerms&&task.goalTerms?.[index]
    if(term&&task.workshop){
      const expr=goalExpression(task,index)
      if(task.workshop.recurrence&&expr){
        const arg=task.workshop.recurrence.shape==='list'?'xs':'n'
        return '('+arg+' ↦ '+expr+') : '+type
      }
      if(expr)return expr+' : '+type
    }
    return term?full(term.replace(identifier,n=>params.get(n)??n))+' : '+type:type
  }
  function givenLabel(index,type){
    const given=task.given[index]
    if(!visible.has('s'+index))return type
    return full(givenName(given,true))+' : '+type
  }
  return {full,prose,givenLabel,goalLabel,visible,proofs}
}
// Only compact simple homogeneous binders. In particular, never split
// a domain at a comma inside D(P,R) or hide the type of a function.
export const compact=text=>text.replace(/([∀∃]) (\S+) : (?:A|Nat|□\d+|\?[A-Za-z]*[₀-₉]+), /gu,'$1$2 → ').replace(/([∀∃]) (\S+) : /gu,'$1$2 : ')
