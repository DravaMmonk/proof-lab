// Rational functions over sparse multivariate polynomials. The only order
// information we use is the sign of a monomial on its declared domain.
// Unknown comparisons are *not* false. In particular their negations cannot
// pass a test. Concrete values always reduce by the Euclidean algorithm.
const limit=()=>{throw Error('展开量过大，请减少嵌套或拆开计算。')}
const indeterminate=()=>{throw Error('还不能对全部输入判断这个比较。试试展开差值，或换用已知符号的量。')}
const unit=n=>new Map(n?[['',n]]:[])
const one=unit(1n)
function put(p,k,n){
  if(!n){p.delete(k);return}
  if(p.size>192||k.length>384||n.toString(2).length>2048)limit()
  p.set(k,n)
}
function sum(x,y){
  const p=new Map(x)
  for(const [k,n] of y)put(p,k,(p.get(k)||0n)+n)
  return p
}
function product(x,y){
  if(x.size*y.size>4096)limit()
  const p=new Map()
  for(const [a,n] of x)for(const [b,m] of y){
    const k=!a?b:!b?a:(a+','+b).split(',').sort().join(',')
    put(p,k,(p.get(k)||0n)+n*m)
  }
  return p
}
const scale=(x,n)=>product(x,unit(n))
const scalar=p=>p.size===0?0n:p.size===1?p.get(''):undefined
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function fraction(p,q=one){
  if(!q.size)throw Error('未定义的分母')
  if(!p.size)return {p,q:one}
  const a=scalar(p),b=scalar(q)
  if(a!==undefined&&b!==undefined){
    const g=gcd(a,b)*(b<0n?-1n:1n)
    return {p:unit(a/g),q:unit(b/g)}
  }
  // Divide out constant content only. Cancelling a variable factor would
  // silently assume it is nonzero at every point of the domain.
  if(b!==undefined&&b!==1n){
    let g=b<0n?-b:b
    for(const n of p.values()){
      if(g===1n)break
      g=gcd(n,g)
    }
    if(b<0n)g=-g
    if(g!==1n)return {p:new Map([...p].map(([k,n])=>[k,n/g])),q:unit(b/g)}
  }
  return {p,q}
}
export const num=n=>fraction(unit(BigInt(n)))
// + strictly positive, ~ nonnegative, ! nonzero, ? arbitrary.
export const variable=(s,domain='?')=>fraction(new Map([[domain+s,1n]]))
export const add=(a,b)=>fraction(sum(product(a.p,b.q),product(b.p,a.q)),product(a.q,b.q))
export const mul=(a,b)=>fraction(product(a.p,b.p),product(a.q,b.q))
export const neg=a=>fraction(scale(a.p,-1n),a.q)
export const sub=(a,b)=>add(a,neg(b))
export const identical=(a,b)=>!sub(a,b).p.size
export const literal=a=>scalar(a.p)!==undefined&&scalar(a.q)===1n?scalar(a.p):undefined

function monomial(k){
  const m=new Map()
  if(k)for(const v of k.split(','))m.set(v,(m.get(v)||0)+1)
  let signed=true,strict=true
  for(const [key,n] of m){
    if('?!'.includes(key[0])&&n%2)signed=false
    if('~?'.includes(key[0]))strict=false
  }
  return {signed,strict}
}
// 0 = zero, ±1 = weak sign, ±2 = strict sign, null = undetermined
function sign(p){
  let s=0,strict=false
  for(const [k,v] of p){
    const m=monomial(k),dir=v<0n?-1:1
    if(!m.signed||s&&s!==dir)return null
    s=dir
    strict||=m.strict
  }
  return strict?s*2:s
}
function nonzero(p){
  return Math.abs(sign(p))===2||p.size===1&&monomial(p.keys().next().value).strict
}
function direction(a){
  const s=sign(product(a.p,a.q))
  if(s===null)indeterminate()
  return s
}
export function equal(a,b){
  if(typeof a==='boolean'&&typeof b==='boolean')return a===b
  const p=sub(a,b).p
  if(!p.size)return true
  if(nonzero(p))return false
  indeterminate()
}
export function lt(a,b){
  const s=direction(sub(b,a))
  if(s===1)indeterminate()
  return s===2
}
export const le=(a,b)=>!lt(b,a)
export const min=(a,b)=>direction(sub(a,b))<=0?a:b
export const max=(a,b)=>direction(sub(a,b))>=0?a:b
export const abs=a=>direction(a)<0?neg(a):a
export function div(a,b){
  // Lean's totalized division. Do not cancel a possibly zero quantity.
  if(!b.p.size||!a.p.size)return num(0)
  if(!nonzero(b.p))throw Error('分母可能为零，不能直接约分。需要覆盖零的情形。')
  return fraction(product(a.p,b.q),product(a.q,b.p))
}
export function power(a,b){
  const n=literal(b)
  if(n===undefined||n<0n||n>64n)throw Error('这里需要一个能展开的自然数指数（0 到 64）。')
  let r=num(1)
  for(let i=0n;i<n;i++)r=mul(r,a)
  return r
}
export function even(a){
  if(scalar(a.q)!==1n)indeterminate()
  for(const [k,n] of a.p)if(k&&n%2n)indeterminate()
  return !((a.p.get('')||0n)%2n)
}
export function quotientParts(a){
  if(a.pieces)return a.pieces
  if(scalar(a.p)===undefined||scalar(a.q)===undefined)
    throw Error('这个表达式的最简分母随输入改变。试试在原始分数上取分子、分母。')
  return [num(scalar(a.p)),num(scalar(a.q))]
}
function factor(k){
  const counts=new Map()
  for(const v of k.split(','))counts.set(v,(counts.get(v)||0)+1)
  return [...counts].map(([s,n])=>s.slice(1)+(n===1?'':n===2?'²':n===3?'³':'^'+n)).join('·')
}
function polynomial(p){
  if(!p.size)return '0'
  return [...p].sort(([a],[b])=>b.length-a.length).map(([k,v],i)=>{
    const n=v<0n?-v:v
    return (v<0n?(i?' − ':'−'):(i?' + ':''))+(k&&n===1n?'':String(n))+(k?factor(k):'')
  }).join('')
}
export function print(v){
  if(Array.isArray(v))return '['+v.map(print).join(', ')+']'
  if(v?.list)return v.list
  if(typeof v==='function')return v.label||'函数'
  if(typeof v==='boolean')return v?'真':'假'
  const p=polynomial(v.p),q=polynomial(v.q)
  if(q==='1')return p
  return (v.p.size>1?'('+p+')':p)+'/'+(v.q.size>1||/[·−]|^\d+\D/.test(q)?'('+q+')':q)
}
