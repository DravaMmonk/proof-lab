import {arithmeticNotation} from './course-symbols.js'
// Last, context-independent pass. Only presentation strings go through here.
const symbols={
  'Nat.succ':'S','Nat.pred':'pred',Nat:'ℕ',Int:'ℤ',Rat:'ℚ',Bool:'𝔹',Real:'ℝ',Complex:'ℂ',
  'Nat.Prime':'Prime','Nat.Coprime':'Coprime','Nat.gcd':'gcd','Nat.lcm':'lcm',
  'Nat.totient':'φ','Nat.factorial':'fact','Nat.primeCounting':'π','Nat.sub':'sub','Nat.sqrt':'isqrt',
  'Real.sqrt':'√','Real.exp':'exp','Real.log':'log','Real.pi':'π',
  'Complex.I':'i','Complex.exp':'exp','Complex.log':'Log','Complex.conj':'κ','Q.conjugate':'κ',
  riemannZeta:'ζ',Prop:'Ω',Type:'𝒰₀','Type 1':'𝒰₁',String:'Σ*',
  True:'⊤',False:'⊥',true:'𝟙',false:'𝟘','Bool.not':'¬','Bool.or':'∨','Bool.and':'∧',
  'Option.some':'ι','Option.none':'∗',some:'ι',none:'∗',
  'Int.neg':'−','Int.negSucc':'−S','Int.ofNat':'ι',
  'q.den':'r','q.num':'p','q.num.natAbs':'|p|',
  'Q.RingLaws':'R','Q.FieldLaws':'F','Q.AddLaws':'A₊','Q.MulLaws':'Aₓ',
  AddLaws:'A₊',MulLaws:'Aₓ',RingLaws:'R',FieldLaws:'F',Distrib:'D',Inverses:'I',
  'Q.Distrib':'D','Q.Inverses':'I','Q.EvenRule':'E','Q.Shrinks':'H','Q.Body':'B',
  'Q.bitsBody':'B₂','Q.run':'Φ',bits:'b',bitsBody:'B₂',run:'Φ',
  fn:'f',setup:'F',printJob:'J',step:'F',head:'a',tail:'s',fare:'p',position:'x',previous:'y','Q.more':'(x ↦ x+1)',
  not:'¬',and:'∧',or:'∨',
  'Q.atSeven':'F','Q.sumAt':'T',atSeven:'F',sumAt:'T',price:'p',
  'f.ker':'ker(f)','f.range':'im(f)',Approx:'𝒞(ℚ)',psiError:'ψ(x)−x',
  'And.intro':'∧I','And.left':'∧E₁','And.right':'∧E₂','And.rec':'∧E',
  'Or.inl':'∨I₁','Or.inr':'∨I₂','Exists.intro':'∃I','True.intro':'⊤I','False.elim':'⊥E',
  'Eq.refl':'refl','Eq.symm':'sym','Eq.trans':'trans',rfl:'refl',congrArg:'cong',le_trans:'trans≤',
  'Classical.choice':'AC','Bool.rec':'B','Bool.noConfusion':'𝟘 ≠ 𝟙','Option.some_ne_none':'ι(a) ≠ ∗',
  'List.cons':'cons','Q.Before':'H','Q.mod2':'mod2',
  'Quot.lift':'lift','Quot.mk':'class','Nat.Primes':'ℙ'
}
const atom=String.raw`(?:𝟘|𝟙|[a-zA-Z0-9_][\w₀-₉']*|\?\w*[₀-₉]+|[○◎]\d+|§\d+§|\[\])`
const application=new RegExp(String.raw`(?<![\w.])([A-Zfgkh][₀-₉]*|fn|ι|id|mid|Root|Smaller|Least|Falls|Step|ConsStep|BitSpec|step|mod2|List|Option|Quot|Prime|Coprime|gcd|lcm|fact|φ|π|ζ|exp|log|Log|κ|χ|λ|pred|isqrt|sub|Irreducible|Φ) (\(|${atom})(?: (${atom}))?`,'gu')
const indices='₀₁₂₃₄₅₆₇₈₉',powers='⁰¹²³⁴⁵⁶⁷⁸⁹'
const superMap={n:'ⁿ',i:'ⁱ',k:'ᵏ',x:'ˣ',a:'ᵃ',b:'ᵇ',s:'ˢ','+':'⁺','-':'⁻','−':'⁻'}
export function script(text,upper){
  const digits=upper?powers:indices
  const map=upper?superMap:{n:'ₙ',k:'ₖ',i:'ᵢ',j:'ⱼ',p:'ₚ',r:'ᵣ',a:'ₐ',t:'ₜ',x:'ₓ'}
  const converted=[...text].map(c=>/\d/.test(c)?digits[c]:map[c])
  return converted.length&&converted.every(Boolean)?converted.join(''):null
}
function binders(text){
  // A comma in a tuple or type argument is not a binder boundary.
  return text.replace(/([∀∃])\s*([^\s,]+) : ((?:[^(),]|\([^()]*\))+), /gu,(_,q,x,d)=>{
    const typed=d.includes('→')||d==='Ω'||d.startsWith('D(')
    return q+x+(typed?' : ':' ∈ ')+d+', '
  }).replace(/([∀∃])([○◎]?\w+[₀-₉]*) → /gu,'$1$2. ')
}
function elementary(text){
  return text
    .replace(/\b(?:List\.)?cons head tail/g,'(a) ⧺ s')
    .replace(/\bchoose (\w+) (\w+)/g,'(𝟘 ↦ $1, 𝟙 ↦ $2)')
    .replaceAll('∷','::')
    // A named goal like 向前递归(n) is already an expression. Never
    // take the comma from a different application on the same line.
    .replace(/(?<!\p{Script=Han})(?:递归|迭代)\(([^(),]+), ([^()]+)\)/gu,(m,a,f)=>m.startsWith('迭代')?'(n ↦ '+f+'^{∘n}('+a+'))':'(u₀ = '+a+', uₙ₊₁ = '+f+'(n,uₙ))')
    .replace(/\b(?:Function\.)?Injective (\w+)\b/g,'($1 : A ↪ B)')
    .replace(/(?:共轭|\bconj)\((\w+)\)/g,'κ($1)')
    .replaceAll('其中 / 表示整除','其中分数取整数商')
    .replace(/这里的 [*×] 表示 Dirichlet 卷积/g,'这里的 ∗ 表示 Dirichlet 卷积')
    .replace(/(?:Q\.)?(Falls|Least)(?:\((P|Root)\)| (P|(?:Q\.)?Root)\b)/g,(all,name,a,b,pos,s)=>{
      const set=(a||b)==='P'?'A':'D'
      const t=name==='Falls'?'∀x ∈ '+set+', ∃y ∈ '+set+', y < x':'∃x ∈ '+set+', ∀y ∈ '+set+', x ≤ y'
      return s[pos-1]==='¬'||/^ [→∧∨]/.test(s.slice(pos+all.length))?'('+t+')':t
    })
    .replace(/\b(?:Q\.)?Step(?:\((\w+)\)| (\w+))/g,(_,a,b)=>'(∀n ∈ ℕ, P_{'+(a||b)+'}(n) ⇒ P_{'+(a||b)+'}(n+1))')
    .replace(/\b(?:Q\.)?ConsStep(?:\(P\)| P)/g,'(∀a ∈ A, ∀s ∈ A*, P(s) ⇒ P((a) ⧺ s))')
    // These propositions lose their role once reduced to single letters.
    .replace(/\bQ\.(?:Shrinks|Inverses|AddLaws|MulLaws|Distrib|RingLaws|FieldLaws) → (?!Q\.Body\b)/g,m=>m.replace('→','⇒'))
    .replace(/\b(?:Q\.)?BitSpec(?:\((\w+)\)| (\w+))?/g,(_,a,b)=>{
      const f=(a||b||'f').replace(/^bits$/,'b')
      return f+'(0) = 0 ∧ (∀n ≥ 1, '+f+'(n) = 1 + '+f+'(⌊n/2⌋))'
    })
    .replace(/\bbits (\w+|\()/g,(_,arg)=>arg==='('?'b(':'b('+arg+')')
    .replace(/\b(?:Q\.)?Root(?:\((\w+)\)| (\w+(?:\.den)?))/g,(_,a,b)=>(a||b)+' ∈ D')
    .replace(/\b(?:Q\.)?Smaller(?:\((\w+)\)| (\w+))/g,(_,a,b)=>'∃m ∈ D, m < '+(a||b))
    .replace(/\b(?:Q\.)?mod2 (\w+)/g,'$1 mod 2')
    .replace(/\b(?:Q\.)?mid (\w+) (\w+)/g,'($1+$2)/2')
    .replace(/\bNat\.sub (\w+) (\w+)/g,'max($1−$2,0)')
    .replace(/\bNat\.sub (\w+)/g,'(n ↦ max($1−n,0))')
    .replace(/\bNat\.sub\b/g,'(a,b) ↦ max(a−b,0)')
    .replace(/\bNat\.sqrt (\w+)/g,'⌊√$1⌋')
    .replace(/\bNat\.Coprime (\w+) (\w+)/g,'gcd($1,$2) = 1')
    .replace(/\bNat\.Prime (\w+)/g,'$1 ∈ ℙ')
    .replace(/\bNat\.factorial (\w+)/g,'$1!')
    .replace(/\bInt\.natAbs (?:\(([^()]*)\)|(\w+))/g,'|$1$2|')
    .replace(/\bInt\.natAbs\b/g,'|·|')
    .replace(/\bRat\.divInt (\w+) (\w+)/g,'$1/$2')
    .replace(/\b(?:Q\.)?(pow|add|mul) a\b/g,(_,op)=>'(n ↦ '+({pow:'aⁿ',add:'a+n',mul:'an'})[op]+')')
}
function types(text){
  return text
    .replace(/\bPolynomial ([A-Za-zℚℂℝℤ]+)/gu,'$1[X]')
    .replace(/\bSet ([A-Za-zℚℂℝℤ]+)/gu,'𝒫($1)')
    .replace(/\bZMod (\w+)/g,'ℤ/$1ℤ')
    .replace(/\bMatrix (\w+) \1 (\w+)/g,'M_{$1}($2)')
    .replace(/\bModule\.End ℂ (\w+)/g,'End_ℂ($1)')
    .replace(/\bIntermediateField (\w+) (\w+)/g,'Int($2/$1)')
    .replace(/\bDirichletCharacter ℂ (\w+)/g,'X_{$1}')
    .replace(/\bSubgroup (\w+)/g,'Sub($1)').replace(/\bIdeal (\w+)/g,'Id($1)')
    .replace(/\bOption Σ\*/gu,'(Σ* ⊔ {∗})')
    .replace(/\bList ([A-Za-zℕℤℚℝℂ𝔹]+)/gu,'$1*').replace(/\bOption ([A-Za-zℕℤℚℝℂ𝔹]+)/gu,'($1 ⊔ {∗})')
    .replace(/\bQuot\.mk \w+ (\w+)/g,'[$1]').replace(/\b(?:Quot\.)?lift (\w+)/g,'$1̄')
    .replace(/\bQuot (\w+)/g,'A/∼_{$1}')
}
// An implication has a proposition on the left. Preserve arrows in
// function domains, maps, sequence limits and unknown type slots.
function arrow(op,at,text){
  const left=text.slice(0,at).split(/ [→⇒或] |[，。;]/u).at(-1)
  if(/\/∼_/.test(left))return op
  if(/^(?:[+−]?∞|0)(?=[ )，。;]|$)(?! [=≠≤≥<>∣∤∈∉])/.test(text.slice(at+3)))return op
  if(/[↪↠]/.test(left))return ' ⇒ '
  // Equalities in a recurrence precede the colon, outside its function type.
  if(/ : [^,()]*$/.test(left))return op
  return /(?:^|[ (,.])(?:[PQR]|RH|(?:Sol|[A-Z])\([^)]*\)|◇\d+)\)*$|[∧∨⊥⊤¬=≠≤≥<>∣∤∈∉⊆≡≢∼≅≈↗↘]/u.test(left)?' ⇒ ':op
}
export function mathText(value){
  const text=elementary(arithmeticNotation(String(value)))
    .replace(/\bq_07_rec_iterate_0_0 _ /g,'iterate ')
    .replace(/\bFunction\.comp ([\w.]+) ([\w.]+)/g,'$1 ∘ $2')
    .replace(/fun \((\w+) : [^()]*\) => /g,'$1 ↦ ')
    .replace(/fun (\w+|_) => /g,'$1 ↦ ')
    .replace(/Type 1|[A-Za-z][\w']*(?:\.[A-Za-z][\w']*)*/g,name=>Object.hasOwn(symbols,name)?symbols[name]:name.replace(/^Q\./,''))
    .replace(/ι (𝟘|𝟙|"[^"]*")/gu,'ι($1)')
    .replace(/\bexp (2πi|−πi|−i|−1|π|i)\b/gu,'exp($1)')
    .replace(/\bexp π/gu,'exp(π)')
    .replace(/\b(?:iterate|rec) (\w+) (\w+)(?: (\w+))?/g,(all,a,b,n)=>all.startsWith('iterate')?(n?a+'^{∘'+n+'}('+b+')':'(n ↦ '+a+'^{∘n}('+b+'))'):'(u₀ = '+a+', uₙ₊₁ = '+b+'(n,uₙ))')
  return binders(types(text))
    .replace(/(?<![\w)])!(?=[(\w○])/g,'¬').replaceAll('&&','∧').replaceAll('||','∨')
    .replace(application,(_,fn,x,y)=>fn+(x==='('?'(':'('+x+(y?', '+y:'')+')'))
    .replace(/\(\(∑ (\w+)\) (\w+)\)/g,'∑ₙ $1ₙ($2)')
    .replace(/\(∑ (\w+)\)/g,'(∑ₙ $1ₙ)')
    .replace(/ℱ\(([^()]*(?:\([^()]*\)[^()]*)*)\) (\w+)/g,'ℱ($1)($2)')
    .replace(/̂ ([\w₀-₉]+)/gu,'̂($1)')
    .replace(/(?<!\w)(t|Δ\(t\)) n\b(?: (n)\b)?/g,(_,f,m)=>f+'(n)'+(m?'(n)':''))
    .replace(/\bd x\b/g,'d(x)')
    .replace(/\bPrime\(([^()]+)\)/g,'$1 ∈ ℙ')
    .replace(/\bmod2\(([^()]*(?:\([^()]*\)[^()]*)*)\)/g,'($1) mod 2')
    .replace(/\bu([₀-₉ₖₙ]+) \(/gu,'u$1(')
    .replace(/\bIrreducible\(([^()]+)\)/g,'$1 ∈ Irr')
    .replace(/\b([fgh])(?= = [oO]\()/g,'$1(x)')
    .replace(/\bpred\((S\((?:[\w₀-₉]+|○\d+)\)|[\w₀-₉]+|○\d+)\)/gu,'max($1−1,0)')
    .replace(/κ\(([a-zA-Z0-9])\)/g,'$1̄')
    .replace(/κ\(([a-zA-Z0-9])̄\)/g,'$1̿')
    // A slot number labels a pending operand, not the numerator of a fraction.
    .replace(/(?<![○◎□◇])\b(\d+) \/ (\d+)\b/g,'$1/$2')
    .replaceAll(' * ',' × ').replaceAll(' % ',' mod ')
    .replace(/([_^])\{([^{}]+)\}/g,(all,op,s)=>script(s,op==='^')||all)
    .replace(/ \^ (\d+|[a-z])(?=$|[\s),，。;/])/gu,(_,n)=>script(n,true)||'^{'+n+'}')
    .replace(/ \^ (\((?:[^()]|\([^()]*\))*\)|[Sφ]\(\w+\)|\|\w+\||○\d+)/gu,(_,n)=>'^{'+(n.startsWith('(')?n.slice(1,-1):n)+'}')
    .replace(/(^|[ (])pred(?= : |$)/g,'$1(n ↦ max(n−1,0))')
    .replace(/\bmod2(?= : |$)/g,'(n ↦ n mod 2)')
    .replace(/ → /g,arrow)
    .replace(/¬\(([^()=]+) = ([^()=]+)\)/g,'$1 ≠ $2')
}
