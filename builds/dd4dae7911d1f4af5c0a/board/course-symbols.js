// Display templates are keyed by the actual declaration, not by a letter
// in the rendered string. Keep $i in the order used by each declaration.
const templates={
  'Q.gwLimit':'lim_{n→∞} Zₙ($1) = $2',
  'Q.baselZero':'h₀','Q.baselOne':'h₁','Q.admissible':'$1 ∈ 𝒜',
  'Q.residueBalance':'Iₙ($1,$2) = C($1)+Bₙ($1)−Zₙ($1,$2)  (n ≫ 1)',
  'Q.perronData':'P($1,$2)','Q.goodHeight':'$1 ∈ H','Q.approach':'∀ε > 0, H ∩ ($1,$1+ε) ≠ ∅',
  'Q.hardyImage':'{½+it ∣ t > 0, Z(t) = 0}','Q.symmetricOp':'∀v,w, ⟨$1(v),w⟩ = ⟨v,$1(w)⟩',
  'Q.NoSmall':'∀m ∈ [2,⌊√$1⌋] ∩ ℕ, m ∤ $1',
  'Q.Count':'v_{$2}($1)','Nat.primeFactorsList':'F($1)','List.prod':'∏($1)',
  'Q.AllPrime':'∀p ∈ $1, p ∈ ℙ','Q.Factors':'∏($2) = $1 ∧ (∀p ∈ $2, p ∈ ℙ)','List.Perm':'$1 ∼ $2',
  Fermat42:'($1,$2,$3) ∈ S','Q.MinimalFour':'$1 ∈ M',
  'Q.Residue':'∃t ∈ ℤ, t² ≡ $1 (mod $2)','Q.PowOne':'$1^{⌊$2/2⌋} ≡ 1 (mod $2)',
  'Q.LegSeven':'($1/7)','Nat.Coprime':'gcd($1,$2) = 1','Nat.Prime':'$1 ∈ ℙ',
  'Function.LeftInverse':'$1 ∘ $2 = id','Function.Injective':'$1 : A ↪ B','Function.Surjective':'$1 : A ↠ B',
  'Subgroup.index':'[G:$1]','Q.KernelIso':'G/ker($1) ≅ im($1)','f.ker':'ker(f)','f.range':'im(f)',
  'Q.image':'π_{$1}($2)','Q.numeral':'$2·1_{$1}','Nat.card':'|$1|',
  'Polynomial.IsRoot':'$1($2) = 0','Polynomial.C':'$1·1','Polynomial.derivative':'$1′',
  'Module.finrank':'dim_{$1}($2)','Q.EigenAt':'T($1) = 2$1','Q.NonzeroVec':'$1 ≠ 0',
  IsUnit:'$1 ∈ (ℤ/nℤ)ˣ',DirichletCharacter:'X_{$2}','Q.Units':'(ℤ/$1ℤ)ˣ',
  'Q.charSum':'S($1)','Q.charFilter':'W($1,$2)',
  IsAlgebraic:'[$1($2):$1] < ∞',Transcendental:'[$1($2):$1] = ∞',
  Irreducible:'$1 ∈ Irr',minpoly:'m_{$2,$1}','p.Monic':'lc(p) = 1','p.leadingCoeff':'lc(p)',
  'Q.SplitIn':'$1 ∈ 𝒮($2)',solvableByRad:'Rad($1,$2)','Q.SolvableGal':'Sol(Gal($1))',
  'Q.Eisen':'2 ∣ $1 ∧ 4 ∤ $1','Q.quintic':'p_{$1}','Q.fiveRoots':'|Z_{$1}| = 5',
  'Q.fullAction':'im(φ_{$1}) = Sym(Z_{$1})','Q.permSolvable':'Sol(Sym(Z_{$1}))',

  'Q.Upper':'∀t ∈ $1, t ≤ $2',IsLUB:'sup $1 = $2',IsGLB:'inf $1 = $2',
  'S.Nonempty':'S ≠ ∅',BddAbove:'∃M, ∀t ∈ $1, t ≤ M',BddBelow:'∃m, ∀t ∈ $1, m ≤ t',
  'Q.Tail':'∀n ≥ $2, 1/(n+1) < $1','Q.Limit':'lim_{n→∞} $1(n) = $2',
  CauchySeq:'$1 ∈ 𝒞(ℝ)','Set.range':'im($1)',Monotone:'$1 ↗',Antitone:'$1 ↘',
  'Q.Converges':'∃a, lim_{N→∞} ∑_{n<N} $1(n) = a','Q.absolute':'|$1|','Q.Escapes':'lim_{n→∞} $1(n) = +∞',
  Summable:'$1 ∈ ℓ¹','Q.ProductConverges':'∃L, lim_{F↑ℕ} ∏_{n∈F}(1+$1(n)) = L',
  IsOpen:'int($1) = $1',IsClosed:'cl($1) = $1',IsCompact:'$1 ∈ 𝒦',IsComplete:'$1 ∈ 𝒞',
  'Bornology.IsBounded':'diam($1) < ∞','Q.InSet':'∀n, $1(n) ∈ $2',
  'Q.SubLimit':'∃(nₖ) ↑, lim_{k→∞} $1(nₖ) = $2','Q.diagonal':'Δ($1)',
  ContinuousOn:'$1 ∈ C($2)',UniformContinuousOn:'$1 ∈ UC($2)',
  IsMaxOn:'∀t ∈ $2, $1(t) ≤ $1($3)','Q.GoodDelta':'δ($1,$2)',
  ContinuousAt:'lim_{t→$2} $1(t) = $1($2)',Continuous:'$1 ∈ C',
  'Q.SlopeLimit':'lim_{t→$2} ($1(t)−$1($2))/(t−$2) = $3',
  HasDerivAt:'$1′($3) = $2','Q.DerivInside':'∀t ∈ ($3,$4), $1′(t) = $2(t)',
  'Q.linearApprox':'T_{1,$2}$1($3)','Q.curvature':'$1″($2)',
  'Q.Between':'min($1,$2) < $3 < max($1,$2)','Q.SmoothTwo':'$1 ∈ C²(I($2,$3))',
  'Q.area':'∫_{$2}^{$3} $1(t) dt','Q.prefixArea':'F_{$1,$2}',
  'Q.CanIntegrate':'$1 ∈ L¹(I($2,$3))','Q.Primitive':'∀t ∈ I($3,$4), $1′(t) = $2(t)',
  'Q.MeasurableNear':'$1 ∈ ℳ_{$2}','Q.countArea':'∫_ℝ 𝟙_{$1}(t) dt','Q.mass':'m($1)',
  MeasurableSet:'$1 ∈ ℳ',ContinuousWithinAt:'lim_{t→$3⁺} $1(t) = $1($3)',
  'Q.IntegrableTail':'$1 ∈ L¹(($2,∞))','Q.AtInfinity':'lim_{t→∞} $1(t) = $2',
  'Q.RayDeriv':'∀t > $3, $1′(t) = $2(t)','Q.tailArea':'∫_{$2}^∞ $1(t) dt',
  HasSum:'∑ $1 = $2','Q.functionSum':'(∑ $1)','Q.seriesValue':'∑ $1',
  'Q.TermDerivs':'∀n, $1ₙ′ = $2ₙ','Q.Majorant':'∀n,t, |$1ₙ(t)| ≤ $2ₙ','Q.SumsAt':'∑ₙ |$1ₙ($2)| < ∞',

  'Q.polar':'$1·exp(i$2)','Q.Principal':'−π < Im($1) ≤ π','Q.along':'D_ℝ $1($2)[$3]',
  'Q.CR':'D_ℝ $1($2)[i] = iD_ℝ $1($2)[1]',
  DifferentiableAt:'$2 ∈ D_{$1}($3)',DifferentiableOn:'$2 ∈ D_{$1}[$3]',
  AnalyticAt:'$2 ∈ 𝒪_{$3}',AnalyticOnNhd:'$2 ∈ 𝒪($3)',
  'Q.travel':'γ*($1,$2,$3)','Q.BoundaryEq':'∀z ∈ ∂B($3,$4), $1(z) = $2(z)',
  'Q.contour':'∮_{|z−$2|=$3} $1(z) dz','Q.kernel':'K_{$1}',
  'Q.OnDisk':'$1 ∈ D_ℂ[cl B($2,$3)]','Q.SameNear':'$1 ≡_{$3} $2',
  IsPreconnected:'$1 ∈ 𝒦_c','Q.Peak':'∀z ∈ $2, |$1(z)| ≤ |$1($3)|',
  'Q.Entire':'$1 ∈ 𝒪(ℂ)','Q.BoundedImage':'∃M, ∀z, |$1(z)| ≤ M',
  'Q.VanishesFar':'lim_{|z|→∞} $1(z) = 0','Q.Nonconstant':'deg($1) > 0',
  'Q.Rootless':'∀z ∈ ℂ, $1(z) ≠ 0','Q.patch':'f_{$1}',
  'Q.Punctured':'$1 ∈ 𝒪*_{$2}','Q.FiniteNear':'∃a ∈ ℂ, lim_{z→$2} $1(z) = a',
  'Q.InfiniteNear':'lim_{z→$2} |$1(z)| = ∞','Q.NegativeOrder':'ord₀($1) < 0',
  MeromorphicAt:'$1 ∈ ℳ_{$2}','Q.Expansion':'E₀','Q.AllInside':'{zᵢ ∣ i ∈ I($1)} ⊆ B($2,$3)',
  'Q.residueSum':'∑ Res($1)','Q.Accumulate':'$3 ∈ Z′($1−$2)',
  'Q.MeroDisk':'$1 ∈ ℳ(cl B($2,$3))','Q.RegularRim':'∀z ∈ ∂B($2,$3), $1 ∈ 𝒪_z ∧ $1(z) ≠ 0',
  'Q.AnalyticDisk':'$1 ∈ 𝒪(cl B($2,$3))','Q.SmallChange':'∀z ∈ ∂B($3,$4), |$2(z)−$1(z)| < |$1(z)|',

  'Q.sample':'$1($2)','Q.Wave':'C(ℝ/ℤ,ℂ)','Q.tone':'e_{$1}','Q.coefficient':'$1̂',
  'Q.mix':'($1e₁ + $2e₂)','Q.atSignal':'($1ₙ eₙ($2))ₙ','Q.spectralEnergy':'∑ₙ |$1ₙ|²',
  'Q.waveEnergy':'∫₀¹ |$1(t)|² dt','Q.lineIntegral':'∫_ℝ $1(t) dt',
  'MeasureTheory.Integrable':'$1 ∈ L¹(ℝ)','Q.lattice':'∑_{n∈ℤ} $1(n)',
  'Q.samplesFT':'(ℱ($1)(n))ₙ','Q.Decays':'$1(t) = O(|t|⁻²)',
  'Q.waveMean':'∫₀¹ $1(t) dt','Q.rebuild':'∑ₙ $1ₙ eₙ($2)',
  'Complex.GammaIntegral':'∫₀^∞ exp(−t)t^($1−1) dt','Q.expMinus':'E','Q.scaled':'(t ↦ $1($2·t))',
  mellin:'ℳ($1)($2)','Q.dirTerm':'a_{$3}($1,$2)',LSeriesSummable:'∑_{n≥1} |$1(n)/n^$2| < ∞',
  LSeries:'D_{$1}($2)','Q.primeRecip':'(1/p)_{p∈ℙ}','Q.multNat':'∀a,b, gcd(a,b) = 1 ⇒ $1(ab) = $1(a)$1(b)',
  'Q.absNat':'∑ₙ |$1(n)| < ∞','Q.primeFactorsOf':'(∑ₖ $1(pᵏ))ₚ','Q.totalNat':'∑ₙ $1(n)',
  HasProd:'∏ $1 = $2','Q.geometricFactors':'((1−p^(−$1))⁻¹)ₚ',
  'Q.zetaLimit':'lim_{s→1} ζ(s) = $1','Q.poleLimit':'lim_{s→1} (s−1)ζ(s) = $1',
  'Q.reciprocalSquares':'(1/(n+1)²)ₙ','Q.charFactor':'((1−$1(p)p^(−$2))⁻¹)ₚ',
  'DirichletCharacter.LFunction':'L($2,$1)','Q.progressionWeight':'w_{$1,$2}',
  'Set.Finite':'|$1| < ∞','Set.Infinite':'|$1| = ∞','Q.inAP':'{p ∈ ℙ ∣ p ≡ $2 (mod $1)}',
  'Q.thetaEven':'θ₁','Q.thetaCos':'θ₂','Q.swapPair':'$1*',completedRiemannZeta:'Λ_ζ($1)',
  'Q.NontrivRoot':'$1 ∈ 𝒵','Q.lambdaSeries':'D_Λ($1)','Q.weightsNonnegative':'Λ ≥ 0',
  'Q.boundaryRegular':'$1 ∈ C({s ∣ Re(s) ≥ 1})','Q.summableWeights':'∀σ > 1, ∑_{n≥1} |Λ(n)/n^σ| < ∞',
  'Q.partialSummation':'π(x) = θ(x)/log x + R(x)  (x ≫ 1)',
  'Q.xiDerivative':'ξ′($1)/ξ($1)','Q.awayXi':'$1 ∉ Z(ξ)','Q.zeroTerm':'(1/($1−ρ)+1/ρ)_{ρ}',
  'Q.seqLimit':'lim_{n→∞} $1 = $2','Q.goodHeights':'(∀n, $1ₙ > 0) ∧ ($1ₙ→∞)',
  'Q.nonIntegral':'$1 ∉ ℕ','Q.distinctCount':'|Z_{$1}|','Q.rightLimit':'lim_{t→$1⁺} N(t) = N($1)',
  'Q.locationBound':'∀ρ ∈ Z_{$1}, Re(ρ) ≤ $2','Q.lowerZ':'A(t) ≥ t/2  (t ≫ 1)',
  'Q.upperZ':'∃C > 0, S(t) ≤ C·t^($1)  (t ≫ 1)','Q.finiteHardy':'|{t > 0 ∣ Z(t) = 0}| < ∞',
  'Q.lineZeros':'𝒵 ∩ ℓ','Q.toySet':'M','Q.symmetricSet':'∀s ∈ $1, s̄ ∈ $1 ∧ 1−s ∈ $1',
  'Q.middle':'($1 ∩ ℓ)',RiemannHypothesis:'RH','Q.eigen':'$2 ∈ σₚ($1)',
  'Q.shift':'(½ + i·$1)','Q.fieldZeta':'ζ_{$1}','Q.fieldResidue':'ρ_{$1}',
  'Q.residueLimit':'lim_{s→1⁺} (s−1)$1(s) = $2','Q.Sample':'ℂ³','Q.refSample':'A','Q.displaced':'B',
  'Q.onSample':'∀j ∈ {0,1,2}, Re($1ⱼ) = ½','Q.heights':'t($1)','Q.pairStatistic':'S($1)',
  'Q.prefixOK':'∀n ∈ [1,$2] ∩ ℕ, $1(n) ≥ 0','Q.truncatedTest':'u_{$1}',
  'Q.draftA':'h₁($1,$2)','Q.draftB':'h₂($1,$2)',
  'Q.psiUpper':'ψ(x)−x ≤ $2·x^(½+$1)  (x ≫ 1)','Nat.Primes':'ℙ',
  'Q.character':'χ_{$1}($2)','Q.realIndex':'ι($1)','Q.bound':'R($1,x) ≤ $2·x^{$3}  (x ≫ 1)',
  'Q.lifted':'L($1,χ₀)','Q.notTrivial':'$1 ∉ {−2n ∣ n ≥ 1}','Q.zero':'$1 ∈ 𝒵'
}

// Overloaded declarations have different types or arities across courses.
export function courseTemplate(key,original){
  if(key==='Q.weight'&&original.startsWith('λ'))return 'λ_{$1}($2)'
  if(key==='Q.charSeq'&&original.startsWith('系数'))return '($1(n))ₙ'
  if(key==='Q.liValue'&&original.includes('$1'))return 'λ_{$1}'
  if(key==='Q.conjugate')return original.includes('$1')?'κ($1)':'κ'
  if(key==='Q.reciprocalSquares'&&original==='S')return original
  return Object.hasOwn(templates,key)?templates[key]:original
}

export const variable=/^[a-z][₀-₉]*$/u
export const identifier=/[?a-zA-Z0-9₀-₉_'.]+/gu
// Match arguments only in the course's prefix notation. This affects the
// rendered formula, never substitution, grading or the exported statement.
export function notationRules(symbols,aliases,declarations){
  // An arrow property is a proposition about a map with specific endpoints.
  // A table of rows has sequences, not single booleans, as its values.
  const maps=new Map()
  for(const [,names,type] of declarations){
    const [from,...to]=type.split(' → ')
    if(!to.length)continue
    const target=to.join(' → ')
    for(const n of names.split(' '))maps.set(n,[from,target==='Nat → Bool'?'𝔹^ℕ':to.length>1?'('+target+')':target])
  }
  if(symbols?.['Q.decode'])maps.set(symbols['Q.decode'],['Real','𝔹^ℕ'])
  function arrowType(fn,arrow){
    const factors=fn.replace(/^\((.*)\)$/,'$1').split(' ∘ ')
    const from=maps.get(factors.at(-1))?.[0],to=maps.get(factors[0])?.[1]
    if(from&&to)return '('+fn+' : '+from+' '+arrow+' '+to+')'
    return arrow==='↪'?'∀x,y, '+fn+'(x) = '+fn+'(y) ⇒ x = y':'∀y, ∃x, '+fn+'(x) = y'
  }
  const rules=new Map()
  for(const [name,original] of Object.entries(symbols||{})){
    const value=courseTemplate(name,original)
    const arity=Math.max(0,...Array.from(value.matchAll(/\$([1-9])/g),m=>+m[1]))
    if(!arity&&variable.test(name))aliases.set(name,value)
    else rules.set(name,{arity,value})
  }
  if(!rules.size)return text=>text
  // Read parenthesized arguments before rendering aliases such as ½ or (1,0).
  // A nested application can be displayed without a second pair of brackets.
  // A numbered socket is a single argument, just like a filled-in variable.
  const atom=/[?\p{L}\p{N}_.']+|§\d+§|[□◇○◎]\d+/uy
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
      // A template can introduce its own bound index. Do not capture an
      // argument of the same name (e.g. a limit taken at the point t).
      let template=rule.value
      for(const m of rule.value.matchAll(/(?:[∀∃]|lim_\{|∑_\{|∫_\{\|)([tmnza])(?=[, →∈<≥−])/gu)){
        if(!args.some(arg=>arg===m[1]))continue
        const index=available('uvwk',new Set(args))
        template=template.replace(new RegExp('\\b'+m[1]+'\\b','g'),index)
      }
      const value=token[0]==='Function.Injective'?arrowType(args[0],'↪'):
        token[0]==='Function.Surjective'?arrowType(args[0],'↠'):
        template.replace(/\$([1-9])/g,(_,n)=>args[n-1])
      const negated=text[token.index-1]==='¬'&&/[∀∃=<>≤≥≠∈∉∼∧∨∣∤≅⊆]/.test(value)
      const scoped=/^[∀∃]| [∧∨] /.test(value)&&
        (/^ (→|∧|∨)/.test(text.slice(end))||/ [∧∨] $/.test(text.slice(0,token.index)))
      result+=text.slice(start,token.index)+(negated||scoped?'('+value+')':value)
      start=end
    }
    result+=text.slice(start)
    return group&&!single?'('+result+')':result
  }
}
export function available(letters,used){
  for(let i=0;;i++){
    const name=letters[i%letters.length]+(i<letters.length?'':String(Math.floor(i/letters.length)+1).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d]))
    if(!used.has(name))return name
  }
}

// Reusable arithmetic theorems can appear outside the lesson that gave
// their constants a local name, including in the catalog and source sheets.
const arithmetic=notationRules({
  'Rat.inv':'($1)⁻¹','Rat.num':'分子($1)','Rat.den':'分母($1)','Q.den':'分母($1)',
  'Q.frac':'($1 / $2)',min:'min($1, $2)'
},new Map(),[])
export function arithmeticNotation(text){
  return /\b(?:Rat\.(?:inv|num|den)|Q\.(?:frac|den)|min) /.test(text)?arithmetic(text):text
}
