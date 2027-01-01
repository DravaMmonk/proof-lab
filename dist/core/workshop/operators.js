// Public interfaces for the two introductory series. A primitive is either syntax,
// a data interface or a read-only instrument. Other operators are
// installed only after the corresponding program has been checked.
export const ops={}
const B='Bool',P='Prop',N='Nat',I='Int',Q='Rat',S='Bool → Prop'
function op(key,title,mark,inputs,out,expression,description,primitive){
  const tone=out===P?'lilac':out===B?'sky':out===Q?'gold':out===I?'berry':'mint'
  const print=(...args)=>expression.replace(/\$(\d)/g,(_,i)=>args[i])
  ops[key]={key,title,mark,inputs,out,expression,description,primitive,print,tone}
}
const syntax='命题构造器',data='构造器',elim='消去规则'
op('low','布尔假','𝟘',[],B,'false','布尔类型的第一个构造子。',data)
op('high','布尔真','𝟙',[],B,'true','布尔类型的第二个构造子。',data)
op('pTrue','永真命题','⊤',[],P,'True','写出在任何情况下都成立的命题 ⊤。输出是命题本身，证明 ⊤ 用「恒真证明」。')
op('truthIntro','恒真证明','⊤',[],'True','True.intro','给出 ⊤ 的标准证明。它能用作合取的一份证据，不能替其他命题提供证明。',data)
ops.truthIntro.theorem=true
op('pFalse','假命题','⊥',[],P,'False','构造一个无解的命题。它本身不是矛盾的证明。',syntax)
op('pAnd','写合取','∧',[P,P],P,'($0 ∧ $1)','两个命题都成立时为真。与合并两份证明分开。',syntax)
op('pOr','写析取','∨',[P,P],P,'($0 ∨ $1)','至少一个命题成立时为真。',syntax)
op('pIf','写蕴含','⇒',[P,P],P,'($0 → $1)','左边为真、右边为假时不成立。',syntax)
op('pNot','否定','¬',[P],P,'(¬ $0)','把命题变成它的否定。')
op('pIff','等价','↔',[P,P],P,'(($0 → $1) ∧ ($1 → $0))','A ↔ B 是 (A → B) ∧ (B → A) 的简写。两个命题同真同假。')
op('iffChain','等价传递','↔',['(P → Q) ∧ (Q → P)','(Q → R) ∧ (R → Q)'],'(P → R) ∧ (R → P)',
  'q_lab_iff_directions_2_0_0 _ _ _ $0 $1','用 P ↔ Q 和 Q ↔ R 得到 P ↔ R。两条等价式相接的命题须一致。')
ops.iffChain.theorem=true
op('forkImp','共用前提','⇉',['P → Q','P → R'],'P → Q ∧ R',
  'q_lab_fan_1_0_0 _ _ _ $0 $1','两条规则接收同一份前提。把它们的结论按顺序组成合取。')
ops.forkImp.theorem=true
op('mapAnd','分别推导','∧↦',['P → R','Q → S'],'P ∧ Q → R ∧ S',
  'q_lab_fan_2_0_0 _ _ _ _ $0 $1','把两条规则分别用在合取的左项和右项上，按原顺序合并结果。')
ops.mapAnd.theorem=true
op('eqBit','布尔相等','≟',[B,B],P,'($0 = $1)','构造关于两个布尔值的相等命题。',syntax)
op('eachBit','全称量化','∀',[S],P,'(∀ b₀ : Bool, ($0) b₀)','接入一个布尔值上的性质，要求每个布尔值都满足它。',syntax)
op('someBit','存在量化','∃',[S],P,'(∃ b₀ : Bool, ($0) b₀)','接入一个布尔值上的性质，要求至少一个值满足它。',syntax)
op('setDiff','集合差','∖',[S,S],S,'(fun b₀ => ($0) b₀ ∧ ¬ ($1) b₀)','返回只属于第一个集合的成员判定函数。')
op('subsetB','包含','⊆',[S,S],P,'(∀ b₀ : Bool, ($0) b₀ → ($1) b₀)','第一个集合的每个成员都是第二个集合的成员。')
op('xor','异或','⊕',[B,B],B,'(Bool.xor $0 $1)','两路开关状态相反时开启。')
op('zero','自然数零','0',[],N,'(0 : Nat)','从这里开始数。',data)
op('twice','两倍','2×',[N],N,'($0 + $0)','把同样的量合在一起。')
op('subN','截断减法','∸',[N,N],N,'($0 - $1)','从第一个数退回指定步数，到零停下。')
op('evenB','判偶','2∣',[N],B,'($0 % 2 == 0)','零为偶数。每前进一步，奇偶性切换一次。')
op('isZeroB','判零','0?',[N],B,'($0 == 0)','零返回真，所有后继返回假。可以控制布尔分支。')
op('sameB','编号相等','=?',[N,N],B,'($0 == $1)','比较两个自然数编号。相同返回真，能用来决定更新哪一格。')
op('lessN','自然数小于','<',[N,N],P,'($0 < $1)','严格比较排除相等。')
op('equalN','自然数相等','=ₙ',[N,N],P,'($0 = $1)','构造自然数相等命题。',syntax)
op('atMost','自然数不超过','≤',[N,N],P,'($0 ≤ $1)','包含相等在内的自然数比较。')
op('minN','较小值','↓',[N,N],N,'(min $0 $1)','给出两个自然数的共同下界中最大的一个。')
op('maxN','较大值','↑',[N,N],N,'(max $0 $1)','给出两个自然数的共同上界中最小的一个。')
op('ofNatI','非负整数','↑',[N],I,'(Int.ofNat $0)','把自然数 n 写成非负整数。零属于这一支。',data)
op('negSuccI','负整数','−S',[N],I,'(Int.negSucc $0)','把 n 写成整数 −(n+1)。输入 0 得到 −1。',data)
op('intCases','整数分支','±?',['Nat → Nat','Nat → Nat'],'Int → Nat','(Int.rec (motive := fun _ => Nat) $0 $1)','接入两个函数。非负分支收到 n，负分支收到 −(n+1) 中的 n。',elim)
op('balance','整数差','±',[N,N],I,'((↑$0 : Int) - ↑$1)','用两份自然数的差表示整数，第一份是收入，第二份是支出。')
op('credit','正部','+ₙ',[I],N,'(Int.toNat $0)','正整数给出大小，非正时给出零。')
op('debt','负部','−ₙ',[I],N,'(Int.toNat (-$0))','负整数给出欠下的数量，非负时给出零。')
op('negI','相反数','−ℤ',[I],I,'(-$0)','把整数关于零反射。')
op('plusI','整数加法','+ℤ',[I,I],I,'($0 + $1)','先后发生的两个变化量相加。')
op('timesI','整数乘法','×ℤ',[I,I],I,'($0 * $1)','同号相乘为正，异号相乘为负，任一为零时积为零。')
op('absI','绝对值','|x|',[I],N,'(Int.natAbs $0)','整数到零的距离。')
op('distI','整数距离','↔ℤ',[I,I],N,'(Int.natAbs ($0 - $1))','数轴上两点之间的距离。')
op('ratio','分数','⁄',[I,I],Q,'(Rat.divInt $0 $1)','Lean 的 Rat.divInt 把两个整数规范化为有理数。分母为零时值为零。','标准库定义')
op('topQ','分子','ⁿ⁄',[Q],I,'(Rat.num $0)','读取最简分数的带符号分子。','结构投影')
op('denQ','自然数分母','den',[Q],N,'(Rat.den $0)','读取最简分数的自然数分母，分母总是正数。','结构投影')
op('bottomQ','整数分母','⁄ₙ',[Q],I,'(↑(Rat.den $0) : Int)','将最简分母转成整数，可与带符号的分子运算。')
op('oneQ','有理数一','1ℚ',[],Q,'(1 : Rat)','乘法的单位元。')
op('plusQ','有理数加法','+ℚ',[Q,Q],Q,'($0 + $1)','合并两份有理数。')
op('timesQ','有理数乘法','×ℚ',[Q,Q],Q,'($0 * $1)','两个有理数的乘积。')
op('negQ','有理数取反','−ℚ',[Q],Q,'(-$0)','取加法逆元。')
op('invQ','倒数','⁻¹',[Q],Q,'($0)⁻¹','非零数的乘法逆元。零的倒数约定为零，不能用来消去零。')
op('divQ','有理数除法','÷ℚ',[Q,Q],Q,'($0 / $1)','分母非零时，乘回分母得到原分子。分母为零时结果为零。')
op('betweenQ','内分点','·│·',[Q,Q],Q,'(inside $0 $1)','当左端严格小于右端时，返回一个严格位于两端之间的有理数。保留你的构造。')

// Expose the object parameters as ordinary input sockets. Proof obligations
// remain as implications, discharged with application. Higher-order statements
// (e.g. descent) stay available as complete, universally quantified terms.
function theorem(key,title,mark,level,out){
  const inputs=[]
  let body=out
  for(let m;(m=body.match(/^∀ \w+ : (Nat|Int|Rat), /));){
    inputs.push(m[1])
    body=body.slice(m[0].length)
  }
  const call='q_lab_'+level+'_1_0_0'+inputs.map((_,i)=>' $'+i).join('')
  const usage=inputs.length?'接入你选的对象。如果还有条件，用函数应用传入证明。':'接到函数应用，自己选择要代入的对象。'
  op(key,title,mark,inputs,out,call,usage+out)
  ops[key].theorem=true
  ops[key].tone='mint'
}
theorem('inductWith','指定归纳性质','P(n)','principle','∀ P : Nat → Prop, P 0 → (∀ n : Nat, P n → P (Nat.succ n)) → ∀ n : Nat, P n')
theorem('zeroLeft','零在左侧','0+','left_zero','∀ n : Nat, 0 + n = n')
theorem('succLeft','左侧后继','S+','shift','∀ m : Nat, ∀ n : Nat, Nat.succ m + n = Nat.succ (m + n)')
theorem('assocN','加法结合律','+()','nest','∀ a : Nat, ∀ b : Nat, ∀ c : Nat, a + b + c = a + (b + c)')
theorem('unitSides','两侧单位元','×1','unit_sides','∀ x : Rat, x * 1 = x ∧ 1 * x = x')
theorem('undoQ','左逆元律','×⁻¹','left_inverse','∀ x : Rat, x ≠ 0 → Rat.inv x * x = 1')
theorem('uniqueQ','逆元唯一','∃!','unique','∀ a : Rat, ∀ b : Rat, ∀ c : Rat, b * a = 1 → a * c = 1 → b = c')
const L='List Nat'
op('emptyL','空列表','[]',[],L,'([] : List Nat)','还没有任何一项。',data)
op('pushL','添加表头','∷',[N,L],L,'($0 :: $1)','把一个自然数放到列表最前面。顺序与重复次数都会保留。',data)
op('listRec','列表分类递归','∷?',[N,'Nat → List Nat → Nat → Nat'],'List Nat → Nat','(List.rec (motive := fun _ => Nat) $0 $1)','给出空表结果。非空时依次收到表头、尾表、尾表的处理结果。',elim)
op('foldL','列表折叠','∷↦',[N,'Nat → Nat → Nat'],'List Nat → Nat','(q_lab_fold_1_0_0 $0 $1)','接入空表的结果，再给出一步处理规则。第一个参数是表头，第二个参数是尾表的处理结果。')
op('lengthL','列表长度','#',[L],N,'(List.length $0)','数出列表中有多少项，包含重复项与零。')
op('sumL','列表总和','∑',[L],N,'(List.sum $0)','把列表中所有项相加。空表总和是零。')
const historyStep='Nat → (Nat → Nat) → Nat'
op('historyN','递归记录表','T',[N,historyStep],'Nat → Nat → Nat','(q_lab_table_1_0_0 $0 $1)','T(n)(j) 读取走完 n 步后第 j 格的记录。零格是初值，每步只写一个新格，未写的格子为零。')
op('earlier','向前递归','↙',[N,historyStep],'Nat → Nat','(q_lab_earlier_1_0_0 $0 $1)','接入零步和正数步。正数步接收当前位置 n 和查询函数 h，只能向 h 传入严格小于 n 的位置。')
op('bitLength','二进制位数','ℓ₂',[N],N,'(q_lab_digits_1_0_0 $0)','零使用空串。每去掉非零数的末位，表示就少一位。')
op('halfN','折半','÷2',[N],N,'($0 / 2)','每完整的两步算一份，余下的一步舍去。')
theorem('squareEven','平方与偶数','²∣','square_even','∀ a : Nat, ∀ b : Nat, a * a = 2 * (b * b) → a % 2 = 0')
theorem('splitEven','偶数拆半','2k','split_even','∀ n : Nat, n % 2 = 0 → n = 2 * (n / 2)')
theorem('scaleDown','约去公因子','÷²','scale_down','∀ a : Nat, ∀ b : Nat, ∀ k : Nat, a = 2 * k → a * a = 2 * (b * b) → b * b = 2 * (k * k)')
theorem('falling','无穷递降','↘','descent','∀ P : Nat → Prop, (∀ n : Nat, P n → (∃ m : Nat, m < n ∧ P m)) → ∀ n : Nat, P n → False')

// Export a theorem only after the named proof, or its defining computation,
// has been checked. The suffix chooses a verified equation of that computation.
function law(key,title,mark,level,type,arity,lawNumber=0,parent=null,task='1'){
  const term='q_'+level.replaceAll('-','_')+'_'+task+'_0_0'+(lawNumber?'_law'+lawNumber:'')
  const call=term+Array.from({length:arity},(_,i)=>' $'+i).join('')
  op(key,title,mark,[],type,call,'')
  Object.assign(ops[key],{tone:'mint',theorem:true,law:{type,term,arity,level,task,parent,lawNumber},
    description:(arity?'按顺序接入对象与所需的证据。':'可直接引用已验证的结论。')+type})
}
law('notFalse','假取反为真','¬𝟘','07-select','Bool.not false = true',0,2,'flip')
law('notTrue','真取反为假','¬𝟙','07-select','Bool.not true = false',0,1,'flip')
law('predSucc','前驱消去后继','PS','s2-1-pred','∀ n : Nat, Nat.pred (Nat.succ n) = n',1,2,'predNat')
law('succInjective','后继单射','S=','lab-successor','∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n',3)
law('zeroRight','右加零','+0','s2-2-count','∀ n : Nat, n + 0 = n',1,2,'addNat')
law('succRight','加法递推','+S','s2-2-count','∀ a : Nat, ∀ n : Nat, a + Nat.succ n = Nat.succ (a + n)',2,3,'addNat')
law('cancelNat','加法左消去','+−','lab-cancel','∀ b : Nat, ∀ c : Nat, ∀ a : Nat, a + b = a + c → b = c',4)
law('peelN','缩短前缀','S↓','lab-peel','∀ a : Nat, ∀ b : Nat, ∀ c : Nat, Nat.succ a + b = Nat.succ a + c → a + b = a + c',4)
law('throughN','后继穿过两层和','S++','lab-through','∀ a : Nat, ∀ b : Nat, ∀ c : Nat, a + (b + Nat.succ c) = Nat.succ (a + (b + c))',3)
law('suffixN','加法右消去','−+','lab-suffix','∀ a : Nat, ∀ b : Nat, ∀ u : Nat, a + u = b + u → a = b',4)
law('timesCommI','整数乘法交换律','×ℤ','lab-turn','∀ a : Int, ∀ b : Int, a * b = b * a',2)
law('timesCommQ','分数乘法交换律','×ℚ','lab-rat-turn','∀ x : Rat, ∀ y : Rat, x * y = y * x',2)
law('timesAssocQ','分数乘法结合律','×()','lab-rat-group','∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = x * (y * z)',3)
law('productQ','分数相乘','×/','lab-product','∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d)',4,3,'timesQ')
law('unitRightQ','分数右乘一','×1','lab-unit-sides','∀ x : Rat, x * 1 = x',1,0,null,'right')
law('invFormQ','倒数的展开','1/','lab-reciprocal','∀ x : Rat, Rat.inv x = Q.frac (Q.den x) (Rat.num x)',1,1,'invQ')
law('cancelFrac','互倒分数相乘','/×','lab-cancel-fraction','∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1',4)
law('undoPair','撤销末两项','×↶','lab-undo-pair','∀ b : Rat, ∀ a : Rat, ∀ c : Rat, a * c = 1 → b * a * c = b',4)
law('halfLess','折半递降','½<','lab-reduce','∀ n : Nat, 0 < n → n / 2 < n',2,1)
law('halfRem','除二商余式','%2','lab-reduce','∀ n : Nat, 2 * (n / 2) + n % 2 = n',1,2)
law('squareRem','平方的余数','²%','lab-square-sign','∀ x : Nat, Q.mod2 (x * x) = x % 2',1,0,null,'parity')
law('squareBound','平方大小关系','²<','lab-smaller','∀ x : Nat, ∀ y : Nat, 0 < x → x * x = 2 * (y * y) → 0 < y ∧ y < x',4)
law('halfRoot','变换平方方程','²↓','lab-half-root','∀ a : Nat, ∀ n : Nat, a * a = 2 * (n * n) → n * n = 2 * (a / 2 * (a / 2))',3)
law('rootDescent','根式递降步骤','√↓','lab-drop','∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m)',0)
