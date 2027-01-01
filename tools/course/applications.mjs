// Short, separately checked proofs between problems in the Mathlib bank.
// General statements use explicit hypotheses. A later exercise can cite a
// previous submission by its stable declaration, never by its page number.
import {A,N,I,constant,lesson,prove} from './author.mjs'

const rev=h=>['symm',h],join=(h,k)=>['trans',h,k],both=(h,k)=>['pair',h,k]
const via=(h,k,e)=>join(join(h,k),e)
const eq=(f,h)=>['congr',f,h]
const plus=(a,b)=>['addNat',a,b],prod=(a,b)=>['mulNat',a,b]
const period='∀ x : Nat, f (x + p) = f x'
const periodSum='∀ x : Nat, f (x + (p + q)) = f x'
const parity='∀ b : Bool, Bool.not b = b → False'

export const applications=[
  lesson('add-witness','把两份倍数合起来','practice','a = du，b = dv　⇒　d ∣ (a+b)',
    '两批货都按每箱 d 件恰好装完。把货合并后，怎样给出新的箱数和验证箱数的等式？',
    prove('已知 a = d × u 且 b = d × v，交出一个自然数 k 并证明 a + b = d × k。',{
      d:N,a:N,b:N,u:N,v:N,h:'a = d * u',k:'b = d * v',
      dist:constant('∀ d : Nat, ∀ u : Nat, ∀ v : Nat, d * (u + v) = d * u + d * v','Nat.left_distrib','乘法对加法分配')},
      '∃ w : Nat, a + b = d * w',['witness',plus('u','v'),join(['addEq','h','k'],rev(A('dist','d','u','v')))],
      {hints:['先确定 k，再看分配律要从哪一端读。']})),
  lesson('add-divides','不知道箱数时','master','d ∣ a　且　d ∣ b　⇒　d ∣ (a + b)',
    '打开两份整除证明，取出各自的倍数。新的见证可以藏在存在命题里，最终结论不能留下原来的局部名字。',
    prove('两批货的装箱数都没有直接给出。仅凭两份整除证明，证明合并后仍能恰好装完。',{
      d:N,a:N,b:N,h:'∃ u : Nat, a = d * u',k:'∃ v : Nat, b = d * v',
      combine:constant('∀ u : Nat, ∀ v : Nat, a = d * u → b = d * v → ∃ w : Nat, a + b = d * w',
        'q_lab_add_witness_1_0_0 d a b','知道两份倍数时的装箱规则')},
      '∃ w : Nat, a + b = d * w',['unpack','h',u=>x=>['unpack','k',v=>y=>A('combine',u,v,x,y)]],
      {alternate:[['unpack','k',v=>y=>['unpack','h',u=>x=>A('combine',u,v,x,y)]]]})),
  lesson('inverse-map','两台撤销机器','master','g(f(x)) = x，f(h(y)) = y　⇒　g(y) = h(y)',
    '先用 h 还原输入，再送回 f。对结果应用 g，同一个中间项就有了两种化简方法。',
    prove('f 把 A 送到 B。g 能从左边撤销 f，h 能从右边撤销 f。证明它们在每个 y 上给出相同答案。',{
      f:'A → B',g:'B → A',h:'B → A',left:'∀ x : A, g (f x) = x',right:'∀ y : B, f (h y) = y'},
      '∀ y : B, g y = h y',y=>join(rev(eq('g',A('right',y))),A('left',A('h',y))),
      {context:'(A B : Type)',alternate:[y=>['subst',A('right',y),A('left',A('h',y))]]})),
  lesson('flip-diagonal','没有不变的位','practice','!b ≠ b',
    '对角线法要制造一位一定不同的读数。先把“取反一定改变布尔值”从两次计算提升为对任意位的结论。',
    prove('证明每个布尔值都和自己的反值不同。',{
      different:constant('false = true → False','Bool.false_ne_true','两个构造子不同'),
      split:constant('(Bool.not false = false → False) → (Bool.not true = true → False) → ∀ b : Bool, Bool.not b = b → False',
        'Q.byBool (fun b => Bool.not b = b → False)','布尔分类')},parity,
      A('split',h=>A('different',join(rev(h),['notFalse'])),h=>A('different',join(rev(['notTrue']),h))),
      {start:[A('split',()=>null,()=>null)],hints:['两个分支都要把假设化成 false = true。注意等号方向。']})),
  lesson('diagonal','一张表漏掉了谁','master','d(n) = !t(n,n)',
    '若第 k 行和 d 处处相等，只看第 k 列，原位和反值就会相等。行号本身决定了要检查的列号。',
    prove('表格 t 的每行都是一个布尔序列。任取行号 k，证明这一行不可能处处等于对角线的反值。',{
      t:'Nat → Nat → Bool',k:N,flip:constant(parity,'q_lab_flip_diagonal_1_0_0','取反没有不变的位')},
      '(∀ j : Nat, t k j = Bool.not (t j j)) → False',
      h=>A('flip',A('t','k','k'),rev(A(h,'k'))),
      {intro:'给定的 k 可以是任意自然数。设想第 k 行没有一列与新序列不同。'})),
  lesson('invert-at-zero','倒数在零点附近','practice','f(a) = 0　⇒　¬∃g，∀z，f(z)g(z) = 1',
    '要把一个函数变成处处有定义的乘法逆，必须先排除零点。这里只用零乘任何数为零，以及零和一不同。',
    prove('给定 f 的零点 a。证明不存在一个函数 g，使得每个输入 z 都满足 f(z) × g(z) = 1。',{
      f:'K → K',a:'K',h:'f a = zero',
      vanish:'∀ y : K, mul zero y = zero',different:'zero = one → False'},
      '(∃ g : K → K, ∀ z : K, mul (f z) (g z) = one) → False',
      inv=>['unpack',inv,g=>e=>A('different',join(rev(A('vanish',A(g,'a'))),['subst','h',A(e,'a')]))],
      {context:'(K : Type) (zero one : K) (mul : K → K → K)',start:[inv=>['unpack',inv,()=>()=>A('different',join(null,null))]],
        intro:'把复数看成一种带乘法的类型 K。zero、one 表示零和一，mul 表示乘法。已知条件也适用于其他有相同性质的系统。'})),
  lesson('period-sum','把两个周期接起来','practice','f(x+p) = f(x)，f(x+q) = f(x)',
    '先研究只在自然数时刻采样的波。两次平移都不改变读数，把两段拼在一起会怎样？',
    prove('证明自然数采样序列的两个周期之和仍是周期。',{
      f:'Nat → Nat',p:N,q:N,h:period,k:'∀ x : Nat, f (x + q) = f x',
      assoc:constant('∀ x : Nat, ∀ y : Nat, ∀ z : Nat, x + y + z = x + (y + z)','Nat.add_assoc','自然数加法结合律')},
      periodSum,x=>via(rev(eq('f',A('assoc',x,'p','q'))),A('k',plus(x,'p')),A('h',x)),
      {start:[()=>join(join(null,null),null)],
        alternate:[x=>via(rev(eq('f',['assocN',x,'p','q'])),A('k',plus(x,'p')),A('h',x))],hints:['改写 x+(p+q) 后，外面是哪段平移？']})),
  lesson('many-periods','连续采样的重复','practice','f(x+n × p) = f(x)',
    '次数 n 是归纳变量。把对每个时刻都成立的性质留下，才能把整个上一轮的结果交给周期相加规则。',
    prove('已知 p 是周期。证明对任意重复次数 n，n × p 也是周期，包括零次。',{
      f:'Nat → Nat',p:N,h:period,
      base:constant('∀ x : Nat, f (x + 0 * p) = f x','fun x => by simp','零次平移'),
      step:constant('∀ n : Nat, Nat.succ n * p = n * p + p','fun n => Nat.succ_mul n p','多走一段'),
      add:constant('∀ q : Nat, (∀ x : Nat, f (x + q) = f x) → ∀ x : Nat, f (x + (q + p)) = f x',
        'fun q r => q_lab_period_sum_1_0_0 f q p r h','接上一个周期')},
      '∀ n : Nat, ∀ x : Nat, f (x + n * p) = f x',
      ['induction','base',n=>ih=>x=>['subst',rev(A('step',n)),A('add',prod(n,'p'),ih,x)]],
      {start:[['induction',null,()=>()=>()=>null]],hints:['第 n 轮的周期长度是多少？把整份归纳假设作为一个函数传入。']})),
  lesson('two-windows','让两个界同时成立','practice','D ≤ a 或 D ≤ b　⇒　D ≤ max(a,b)',
    '高度分两段估计，在低处有一个界，在高处有另一个界。先用固定的计数 D 练习合并，不需要知道 D 属于哪一段。',
    prove('给定 D ≤ a 或 D ≤ b，证明 D 不超过两者的较大值。',{
      d:N,a:N,b:N,h:'d ≤ a ∨ d ≤ b',
      lo:constant('a ≤ max a b','Nat.le_max_left a b','第一个上界'),
      hi:constant('b ≤ max a b','Nat.le_max_right a b','第二个上界')},
      'd ≤ max a b',A(['either',x=>['leChain',x,'lo'],x=>['leChain',x,'hi']],'h'))),
  lesson('uniform-window','先选界，再看高度','master','∃ c，∀ t，D(t) ≤ c',
    '两段的常数都在观察高度之前给出。取它们的较大者，再对任一高度使用相应的估计，得到一个与高度无关的界。',
    prove('自然数计数函数 D 在每个位置 t 都满足两份界中的至少一份。证明存在适用于全部 t 的共同上界。',{
      a:N,b:N,d:'Nat → Nat',h:'∀ t : Nat, d t ≤ a ∨ d t ≤ b',
      bound:constant('∀ x : Nat, x ≤ a ∨ x ≤ b → x ≤ max a b','fun x => q_lab_two_windows_1_0_0 x a b','合并两段的上界')},
      '∃ c : Nat, ∀ t : Nat, d t ≤ c',
      ['witness',['maxN','a','b'],t=>A('bound',A('d',t),A('h',t))],
      {intro:'这是一个有界计数的练习。实际的零点总数会增长，后面要控制的是估计里的常数。'})),
  lesson('reflect-bound','镜像补上另一半','practice','R(σ(z)) → L(z)',
    '一侧的界只有用在正确的反射点上，才能转回原点的另一侧。把这个论证从具体的复数运算中单独抽出来。',
    prove('S 中的点经 σ 反射后仍在 S 中。已知每一点都有右界，且反射点的右界能给出原点的左界。证明每一点同时满足两侧的界。',{
      r:'A → A',keep:'∀ z : A, S z → S (r z)',bound:'∀ z : A, S z → R z',mirror:'∀ z : A, R (r z) → L z'},
      '∀ z : A, S z → L z ∧ R z',z=>h=>both(A('mirror',z,A('bound',A('r',z),A('keep',z,h))),A('bound',z,h)),
      {context:'(A : Type) (S L R : A → Prop)',start:[z=>h=>both(null,A('bound',z,h))]})),
  lesson('translate-gaps','把所有高度平移','practice','(y + t) − (x + t) = y − x',
    '所有高度增加同一个量，相邻间距不变。用三个整数作样本，先区分观测到的差值和原来的坐标。',
    prove('三个高度同时平移 t，新的高度依次记成 x、y、z。证明两段间距都没有改变。',{
      a:I,b:I,c:I,t:I,x:I,y:I,z:I,h:'x = a + t',k:'y = b + t',m:'z = c + t',
      slide:constant('∀ u : Int, ∀ v : Int, u + t - (v + t) = u - v','fun u v => by omega','同向平移消去')},
      'y - x = b - a ∧ z - y = c - b',
      both(['subst',rev('k'),['subst',rev('h'),A('slide','b','a')]],
        ['subst',rev('m'),['subst',rev('k'),A('slide','c','b')]]),
      {start:[both(['subst',null,null],['subst',null,null])]}))
]
