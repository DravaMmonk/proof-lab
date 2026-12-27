const arithmetic={'+':5,'-':5,'*':6,'/':6,'%':6,'^':7}
const prec={'λ':0,pred:8,meta:9,'→':1,'∨':2,'∧':3,'=':4,'≤':4,'<':4,'∣':4,'∈':4,'⊆':4,'≠':4,atom:9,'∀':0,'∃':0}
// Only contract a genuine converse pair. This is a display convention:
// the solver and Lean still see two proofs in a conjunction, in this order.
export function equivalence(t){
  if(t.op!=='∧'||t.left.op!=='→'||t.right.op!=='→')return
  const {left:a,right:b}=t.left
  let budget=1600
  function same(x,y){
    if(x===y)return true
    if(--budget<0||x.op!==y.op)return false
    if(x.text!=null)return x.text===y.text
    if(x.body)return x.name===y.name&&same(x.dom,y.dom)&&same(x.body,y.body)
    return same(x.left,y.left)&&same(x.right,y.right)
  }
  if(same(a,t.right.right)&&same(b,t.right.left))return [a,b]
}
export function show(t,p=0,limit={left:1600}){
  if(--limit.left<0)return '…'
  if(t.link)return show(t.link,p,limit)
  if(limit.logic){
    if(t.text==='True')return '⊤'
    if(t.text==='False')return '⊥'
    const pair=equivalence(t)
    if(pair){
      const text=pair.map(side=>show(side,4,limit)).join(' ↔ ')
      return p>0?'('+text+')':text
    }
    let target=t.right
    while(target?.link)target=target.link
    if(t.op==='→'&&target.text==='False'){
      const negation='¬'+show(t.left,8,limit)
      return p>8?'('+negation+')':negation
    }
  }
  if(Object.hasOwn(arithmetic,t.op)){
    const n=arithmetic[t.op],right=t.op==='^'
    const text=show(t.left,n+Number(right),limit)+' '+t.op+' '+show(t.right,n+Number(!right),limit)
    return p>n?'('+text+')':text
  }
  if(t.op==='pred'){const text=show(t.left,8,limit)+' '+show(t.right,9,limit);return p>8?'('+text+')':text}
  if(p>0&&t.op==='atom'&&t.text.includes(' : '))return '('+t.text+')'
  if(p===9&&t.op==='atom'&&/[ +*/%^-]/.test(t.text))return '('+t.text+')'
  const n=prec[t.op]
  const s=t.text??(t.body?t.op+' '+t.name+' : '+show(t.dom,0,limit)+', '+show(t.body,0,limit):show(t.left,n+1,limit)+' '+t.op+' '+show(t.right,n,limit))
  return n<p?'('+s+')':s
}

const join=(op,left,right)=>({op,left,right})
const strip=s=>{
  while(s.startsWith('(')&&s.endsWith(')')){
    let depth=0,outer=true
    for(let i=0;i<s.length-1;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth){outer=false;break}
    }
    if(!outer) break
    s=s.slice(1,-1)
  }
  return s
}
export function parse(s){
  s=strip(s)
  if(/^id [a-z]\w*$/.test(s))return parse(s.slice(3))
  if(/^[∀∃]/.test(s)){
    const [,op,name,dom,body]=s.match(/^([∀∃]) (\S+) : (.*?), (.+)$/)
    return {op,name,dom:parse(dom),body:parse(body)}
  }
  for(const op of ['→','∨','∧','=','≤','<','∣','∈','⊆','≠']){
    let depth=0
    for(let i=0;i<s.length;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth&&s[i]===op)return {op,left:parse(s.slice(0,i).trim()),right:parse(s.slice(i+1).trim())}
    }
  }
  // Split sums and products at the last top-level operator (left associative).
  // Only spaced binary notation is used by the course. A leading minus is unary.
  for(const ops of ['+-','*/%','^']){
    let depth=0,cut=-1
    for(let i=0;i<s.length;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth&&ops.includes(s[i])&&s[i-1]===' '&&s[i+1]===' '){
        cut=i
        if(ops==='^')break
      }
    }
    if(cut>=0)return join(s[cut],parse(s.slice(0,cut).trim()),parse(s.slice(cut+1).trim()))
  }
  // The course also uses unary predicates P x. Keep the argument structural
  // so a known P n can constrain the missing argument of a universal proof.
  if(/^[A-Za-z][.\w']* /.test(s)&&!/^\w+ : /.test(s)){
    let depth=0
    for(let i=s.length-1;i>0;i--){
      depth+=+(s[i]===')')-+(s[i]==='(')
      if(!depth&&s[i]===' ')return join('pred',parse(s.slice(0,i)),parse(s.slice(i+1)))
    }
  }
  return {op:'atom',text:s}
}
