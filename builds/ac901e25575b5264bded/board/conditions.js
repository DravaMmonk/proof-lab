// Display only the public contract. A valid personal board can compute
// completely different values from a sample and still satisfy every row.
const signs={same:'=',beq:'=',and:'∧',or:'∨',imp:'⇒',iff:'⇔','-':'−','*':'×'}
const precedence={iff:1,imp:2,or:3,and:4,same:5,beq:5,'=':5,'≠':5,'<':5,'≤':5,'+':6,'-':6,'*':7,'/':7,'^':8}
const sub=n=>String(n).replace(/[0-9]/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])

// A direct equation fixes every requested output. In the other cases
// present the reference values as one example, never as a test of equality.
export function exampleOutput(task){
  const rules=task.workshop?.rules
  return !!rules&&task.goals.some((_,i)=>!rules.some(({test:[op,left]})=>{
    const target=Array.isArray(left)&&left[0]==='apply'?left[1]:left
    return (op==='same'||op==='iff')&&target==='$'+i
  }))
}

export function conditions(task){
  if(!task.workshop)return []
  const {rules,recurrence:r}=task.workshop
  const names=new Map(task.goals.map((_,i)=>['$'+i,task.goalTerms[i]||'y'+sub(i+1)]))
  function write(expr,outer=0){
    if(typeof expr==='boolean')return expr?'真':'假'
    if(!Array.isArray(expr))return names.get(expr)??String(expr).replace(/^-/,'−')
    const [op,x,y,z]=expr
    const p=precedence[op]
    if(p){
      const a=write(x,p+1),b=write(y,p+1)
      const text=a+' '+(signs[op]??op)+' '+b
      return p<outer?'('+text+')':text
    }
    const a=write(x),b=y===undefined?'':write(y)
    switch(op){
      case 'apply':return a+'('+expr.slice(2).map(v=>write(v)).join(', ')+')'
      case 'if':return '('+a+' 时取 '+b+'，否则取 '+write(z)+')'
      case 'min':case 'max':return op+'('+a+', '+b+')'
      case 'cut':return 'max('+write(x,7)+' − '+write(y,7)+', 0)'
      case 'abs':case 'length':return '|'+a+'|'
      case 'sumList':return '∑('+a+')'
      case 'bits':return 'ℓ₂('+a+')'
      case 'den':return '分母('+a+')'
      case 'even':return '2 ∣ '+write(x,9)
      case 'half':return '⌊'+write(x,8)+'/2⌋'
      case 'not':return '¬'+write(x,9)
      case 'neg':return '−'+write(x,9)
      case 'succ':return 'S('+a+')'
      case 'nat':return Array.isArray(x)&&x[0]==='abs'?a:'max('+a+', 0)'
      case 'int':case 'rat':return write(x,outer)
      case 'cell':return 'T('+a+', '+b+', '+write(z)+', '+write(expr[4])+')'
      default:throw Error('Unknown workshop expression '+op)
    }
  }
  if(r){
    if(r.shape==='history')return ['T₀(0) = a，其他格为 0','Tₙ₊₁(n + 1) = b(n + 1, Tₙ)，其他格保持原值']
    const base=write(r.base)
    if(r.shape==='list'){
      names.set('n','x').set('r','u(s)')
      return ['u([]) = '+base,'u(x∷s) = '+write(r.step)]
    }
    if(r.shape==='decrease'){
      names.set('h','u')
      return ['u(0) = '+base,'n > 0 时，u(n) = '+write(r.step),'查询 u(k) 时须有 k < n']
    }
    names.set('r','uₙ')
    return ['u₀ = '+base,'uₙ₊₁ = '+write(r.step)]
  }
  const rows=[]
  for(let i=0;i<rules.length;i++){
    const {test}=rules[i],next=rules[i+1]?.test
    // Keep intervals together, in the same order as the target cards.
    if(test[0]==='same'&&test[2]?.[0]==='imp'&&typeof test[2][1]==='string'&&test[2][1]===test[2][2]){
      // State the required truth value without giving away a construction.
      rows.push(write(test[1])+' ⇔ 真')
    }else if(['<','≤'].includes(test[0])&&typeof test[2]==='string'&&
        next?.[0]===test[0]&&next[1]===test[2]){
      rows.push(write(test)+' '+test[0]+' '+write(next[2],6))
      i++
    }else rows.push(write(test))
  }
  return rows
}
