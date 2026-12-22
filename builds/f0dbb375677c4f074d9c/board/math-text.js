// Apply after name resolution. The proof graph and Lean export keep their syntax.
const symbols={
  'Nat.succ':'S','Nat.pred':'P',Nat:'ℕ',Int:'ℤ',Rat:'ℚ',Bool:'𝔹',Real:'ℝ',Complex:'ℂ',
  'Nat.Prime':'Prime','Nat.Coprime':'Coprime','Nat.gcd':'gcd','Nat.lcm':'lcm',
  'Nat.totient':'φ','Nat.factorial':'fact','Nat.primeCounting':'π',
  'Real.sqrt':'√','Real.exp':'exp','Real.log':'log','Real.pi':'π',
  'Complex.I':'i','Complex.exp':'exp','Complex.log':'log','Complex.conj':'conj',
  riemannZeta:'ζ',
  Prop:'命题',Type:'类型','Type 1':'高阶类型',String:'字符串',
  True:'⊤',False:'⊥','Option.some':'some','Option.none':'none',
  'Int.neg':'−','Int.negSucc':'−S','Int.ofNat':'ι',
  'q.den':'den(q)','q.num':'num(q)','q.num.natAbs':'|num(q)|',
  'Q.RingLaws':'环公理','Q.FieldLaws':'域公理','Q.AddLaws':'加法公理',
  'Q.MulLaws':'乘法公理','Q.Distrib':'分配律','Q.Inverses':'逆元公理',
  'Q.EvenRule':'偶数判据','Q.Shrinks':'递减条件','Q.Body':'递归式'
}
const atom=String.raw`(?:[a-zA-Z0-9_][\w₀-₉']*|\?\w*[₀-₉]+|[○◎]\d+|§\d+§|\[\])`
const application=new RegExp(String.raw`(?<![\w.])([A-Zfgkh][₀-₉]*|fn|ι|id|some|mid|Root|Smaller|Least|Falls|Step|ConsStep|BitSpec|step|bits|mod2|List|Option|Quot|Prime|Coprime|gcd|lcm|fact|φ|π|ζ|exp|log|conj) (\(|den\(q\)|num\(q\)|${atom})(?: (${atom}))?`,'gu')
export function mathText(value){
  return String(value)
    .replace(/\bq_07_rec_iterate_0_0 _ /g,'iterate ')
    .replace(/\bFunction\.comp ([\w.]+) ([\w.]+)/g,'$1 ∘ $2')
    .replace(/Type 1|[A-Za-z][\w.]*/g,name=>Object.hasOwn(symbols,name)?symbols[name]:name.replace(/^Q\./,''))
    .replace(/fun (\w+|_) => /g,'$1 ↦ ')
    .replace(/([∀∃])\s*(\S+) : ([^,]+), /gu,(_,q,x,domain)=>q+x+(domain.includes('→')?' : ':' ∈ ')+domain+', ')
    .replace(/([∀∃])(\S+) → /gu,'$1$2. ')
    .replace(/Int\.natAbs (?:\(([^()]*)\)|(\w+))/g,'|$1$2|')
    .replace(/Rat\.divInt (\w+) (\w+)/g,'$1/$2')
    .replace(application,(_,fn,x,y)=>fn+(x==='('?'(':'('+x+(y?', '+y:'')+')'))
    .replace(/\b(\d+) \/ (\d+)\b/g,'$1/$2')
    .replaceAll(' * ',' × ').replaceAll(' % ',' mod ')
}
