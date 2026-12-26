import {A,at,B,N,I,P,Q,task,lesson,prove,make,same,rule,claim,all,model,constant} from './author.mjs'
import {orderedN,orderedI,interval} from '../../dist/core/workshop/contracts.js'
import {ops} from '../../dist/core/workshop/operators.js'

const z=['zero'],u=['one'],one=['oneQ'],succ=a=>['succ',a],two=succ(u)
const plus=(a,b)=>['addNat',a,b],times=(a,b)=>['mulNat',a,b],double=x=>['twice',x],cut=(a,b)=>['subN',a,b]
const bal=(a,b)=>['balance',a,b],credit=x=>['credit',x],debt=x=>['debt',x]
const timesI=(a,b)=>['timesI',a,b],negI=a=>['negI',a],plusI=(a,b)=>['plusI',a,b]
const top=a=>['topQ',a],bottom=a=>['bottomQ',a],div=(a,b)=>['ratio',a,b]
const plusQ=(a,b)=>['plusQ',a,b],timesQ=(a,b)=>['timesQ',a,b],divQ=(a,b)=>['divQ',a,b],negQ=a=>['negQ',a]
const rev=x=>['symm',x],chain=(a,...xs)=>xs.reduce((h,k)=>['trans',h,k],a)
const appl=(f,h)=>['congr',f,h],left=h=>['left',h],right=h=>['right',h],both=(h,k)=>['pair',h,k]
const iterate=(x,f)=>['iterate',x,f],rec=(x,f)=>['recur',x,f],ind=(x,f)=>['induction',x,f]
const add0=constant('∀ n : Nat, n + 0 = n','q_s2_2_count_1_0_0_law2','加法的零步')
const addS=constant('∀ a : Nat, ∀ n : Nat, a + Nat.succ n = Nat.succ (a + n)','q_s2_2_count_1_0_0_law3','加法的递推')
const S=constant('Nat → Nat','Nat.succ','后继函数')
const parts={add0,addS,S}
const orderType='(A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A]'
const toMin=constant('∀ u : A, ∀ v : A, u ≤ v → min u v = u','Q.toMin A','较小值刻画')
const fromMin=constant('∀ u : A, ∀ v : A, min u v = u → u ≤ v','Q.fromMin A','还原比较')
const law=(k,objective,given,answer,options)=>prove(objective,given,ops[k].out,answer,{...options,creates:k})
const switchQ=constant('∀ x : Rat, ∀ y : Rat, x * y = y * x','q_lab_product_1_0_0_law1','分数乘法交换律')
const assocQ=constant('∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = x * (y * z)','q_lab_product_1_0_0_law2','分数乘法结合律')
const symbolQ={'Rat.inv':'($1)⁻¹','Q.frac':'($1 / $2)','Rat.num':'分子($1)','Q.den':'分母($1)'}
const parity=[model({k:N},{a:['*',2,'k']}),model({k:N},{a:['+',['*',2,'k'],1]})]
const sq=a=>['*',a,a]
// All 13 weak orders of three numbers. Equalities are separate cases
// so a strict/non-strict comparison is always decided, including ties.
const triples=[]
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
  const positions=[a,b,c],d=new Set(positions).size
  if(Math.max(...positions)!==d-1)continue
  const steps=['t',['+','t','d'],['+',['+','t','d'],'e']]
  triples.push(model({t:N,...(d>1?{d:'Nat+'}:{}),...(d>2?{e:'Nat+'}:{})},{a:steps[a],b:steps[b],x:steps[c]}))
}
const natProbe='打开观察，比较零、一和更大的输入。单个例子可以推翻猜想，普遍结论还需要检查所有输入。'
export const arithmetic={
  1:[
    's2-1-step','s2-1-unit','s2-1-pred',
    lesson('edge','找不到前一格','explore','S(pred n)　与　pred(S n)',
      '退到零时会停下。让同一个数走两条线路，观察走动的顺序怎样影响结果。',
      task('分别交出从 n 先退再进、先进再退的终点。',{n:N},{退进:N,进退:N},
        [succ(['predNat','n']),['predNat',succ('n')]],
        all([model({},{n:0}),model({k:N},{n:['+',1,'k']})],
          same(['max',1,'n'],'先退时要留意起点。'),same('n','再检查前进一步的结果。','$1')),
        {unlock:['zero'],hints:['把输入接出两条支路，观察最左端。'],outro:'先退再进只在零处出错。先进再退对每个自然数都有效。'}),
      task('自己构造一个起点，反驳“先退再进总回到原位”。',{}, {反例:N},[z],
        rule(claim(['≠',['succ',['cut','$0',1]],'$0'],'从这个起点又回到了原位。')),
        {intro:'同一个操作顺序，只要有一个起点失败，就不再能说总成立。'})),
    's2-1-stride',
    lesson('successor','能从终点找回起点吗','build','S(a) = S(b)',
      '有的函数会把不同输入送到相同的输出。后继能否这样做？先利用以前做出的前驱，证明后继保留了起点的信息。',
      prove('任取两个自然数，若它们的后继相等，证明它们相等。',{
        pred:constant('Nat → Nat','Nat.pred','前驱函数'),
        recover:constant('∀ n : Nat, Nat.pred (Nat.succ n) = n','q_s2_1_pred_1_0_0_law2','前驱递推')},
        '∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n',
        m=>n=>h=>chain(rev(A('recover',m)),appl('pred',h),A('recover',n)),
        {hints:['把同一个函数作用在两个后继上。','输入端的递推规律只说了任意 n 的情形。你需要自己选出两个代入。']}),
      prove('为何一步的终点不可能也是两步的终点？证明从零走一步，不能和从任意 n 走两步相遇。',{
        inj:constant('∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n','q_lab_successor_1_0_0','后继单射'),
        nz:constant('∀ n : Nat, Nat.succ n = 0 → False','Nat.succ_ne_zero','后继不为零')},
        '∀ n : Nat, Nat.succ 0 = Nat.succ (Nat.succ n) → False',
        n=>h=>A('nz',n,rev(A('inj',z,succ(n),h))),
        {intro:'自然数从零出发。后继永远不为零，且后继不会合并两个起点。把这两个事实合起来。'})),
    's2-1-all','s2-1-gap',
    lesson('staircase','错开的两条路','master','f(0) 与 f(n+1)',
      '两个起点划分了两条奇偶路线。递归构造路线，归纳说明它覆盖哪些位置。',
      task('只经过奇数格，从最小奇数开始，每次到下一个奇数。交出迭代器。',{},
        {位置:'Nat → Nat'},[iterate(u,x=>succ(succ(x)))],
        {recurrence:{type:N,base:1,step:['+','r',2]}},
        {kind:'definition',intro:'输入是走过的次数。零步也有一个位置。'}),
      task('在 n 和它的后继中，交出唯一的偶数。',{n:N},{偶数:N},
        [A(['choose',succ('n'),'n'],['evenB','n'])],
        all(parity.map(m=>model(m.vars,{n:m.args.a})),claim(['≤','n','$0'],'输出不能更小。'),
          claim(['≤','$0',['+',1,'n']],'跳得太远了。'),claim(['even','$0'],'输出应当为偶数。')),
        {intro:'偶数包括零。结果必须对任意自然数成立。'}))
  ],
  2:[
    's2-2-count',
    lesson('join','两段一样长','build','2n',
      '同一个输出端可以同时供给两个输入。把刚刚定义的加法用于两段相同的路程。',
      make('twice','定义两倍函数。输入每段的长度 a，交出两段的总长。',plus('a','a'),{outro:'以后可以直接使用两倍元件。'})),
    lesson('left-zero','零放到左边','build','0 + n = n',
      '加法按右边的步数递归，所以 a + 0 可以直接计算，0 + n 却需要解释所有步数。接入归纳，让目标等式决定归纳命题。长按通用规则可看它需要哪些代入。',
      law('zeroLeft','只使用加法的零步与递推规律，证明对任意 n，零加 n 等于 n。',parts,
        ind(A('add0',z),n=>h=>chain(A('addS',z,n),appl('S',h))),
        {hints:['先把归纳接到目标，分别检查基础和递推两个端口。','在递推式中先代入零，再代入局部步号。两边同时取后继能保留相等。'],
          outro:'你把一条只描述零步的规则推广到了零作为起点的全部情形。新的通用定理可以从元件库取出。'})),
    lesson('shift','把第一步挪到起点','build','S(m) + n = S(m + n)',
      '递推方程告诉我们右边多一步会怎样。左边起点向前挪一格，也会让结果多一格吗？',
      law('succLeft','让 m、n 都任意，证明后继可以从左加数移到整个和的外侧。',parts,
        m=>ind(chain(A('add0',succ(m)),rev(appl('S',A('add0',m)))),
          n=>h=>chain(A('addS',succ(m),n),appl('S',h),rev(appl('S',A('addS',m,n))))),
        {hints:['先任取 m，对 n 归纳。','零步时等式两端都能化到 S(m)。','下一步把两边的加法递推展开，寻找归纳假设的两端。']})),
    lesson('swap','哪边当起点','build','a + b = b + a',
      '零步和后继在两侧的规律已经分别建立。现在检验把起点和步数交换，结果会不会改变。',
      prove('证明自然数加法交换律。用自己建立的左侧规律处理任意步数。',parts,
        '∀ a : Nat, ∀ b : Nat, a + b = b + a',
        a=>ind(chain(A('add0',a),rev(A(['zeroLeft'],a))),
          b=>h=>chain(A('addS',a,b),appl('S',h),rev(A(['succLeft'],b,a)))),
        {creates:'addComm',hints:['从元件库取出你做过的定理，把需要代入的数接到它的参数端。','证明交换后的零步，再考虑任意 b 到后继的变化。']})),
    lesson('cancel','拿走相同的一段','build','a + b = a + c → b = c',
      '相同的前缀可以逐格缩短。证明后继一一对应，能消去的是一个后继。要消去任意长的前缀，还要找出归纳用的命题。',
      prove('对任意 b、c、a，从 a + b = a + c 推出 b = c。',{
        inj:constant('∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n','q_lab_successor_1_0_0','后继的单射性')},
        '∀ b : Nat, ∀ c : Nat, ∀ a : Nat, a + b = a + c → b = c',
        b=>c=>ind(h=>chain(rev(A(['zeroLeft'],b)),h,A(['zeroLeft'],c)),
          a=>ih=>h=>A(ih,A('inj',plus(a,b),plus(a,c),chain(rev(A(['succLeft'],a,b)),h,A(['succLeft'],a,c))))),
        {hints:['先取 b 和 c，对前缀 a 归纳。','归纳假设是一条能把较短前缀的等式转成 b = c 的规则。']})),
    's2-2-addEq',
    lesson('nest','分三段走','build','(a + b) + c = a + (b + c)',
      '起点、总步数和分段位置是三件不同的事。加法定义决定了从哪个位置拆步最方便。',
      law('assocN','固定前两段，证明任意第三段都可以改变括号。',parts,
        a=>b=>ind(chain(A('add0',plus(a,b)),rev(['addEq',['refl',a],A('add0',b)])),
          c=>h=>chain(A('addS',plus(a,b),c),appl('S',h),rev(A('addS',a,plus(b,c))),rev(['addEq',['refl',a],A('addS',b,c)]))),
        {hints:['在第三段上归纳。把已证等式搬进更大的和时，另一项可以保持自身相等。']})),
    lesson('rewire','相邻两段换位','practice','a + b + c',
      '结合律让一段和可以成为一次操作的对象。只交换相邻两段而保持首段不动。',
      prove('只用元件库，让后两段互换位置。',{a:N,b:N,c:N},'a + b + c = a + c + b',
        chain(A(['assocN'],'a','b','c'),['addEq',['refl','a'],['addComm','b','c']],rev(A(['assocN'],'a','c','b'))),
        {hints:['要先让后两项成为一个整体。']})),
    lesson('cut','减到零为止','build','a − n',
      '把减法看成从 a 出发退 n 步。使用已经定义的前驱。交出能接受退回步数的递归或迭代器，系统会核对任意一步的规则。',
      make('subN','定义自然数减法。从 a 开始，每次后退一格，在零停住。',iterate('a',x=>['predNat',x]),
        {alternate:[rec('a',n=>x=>['predNat',x])],outro:'丢掉了低于零的信息，有些加法等式便不能倒过来使用。'})),
    's2-2-mul','s2-2-mulEq','s2-2-power','s2-2-machine',
    lesson('power-tiles','每层有多少小格','explore','从平面到立体',
      '把边长 n 的立方体沿三个方向各加厚一格。你可以按新格碰到几个新表面来分类。观察 n 为零的情形，检查角落是否被算过。',
      task('已知原立方体边长 n。分别给出只碰到一个、恰好两个、恰好三个新外表面的小格数。',{n:N},
        {面:N,棱:N,角:N},[times(succ(two),['powNat','n',two]),times(succ(two),'n'),u],
        rule(same(['*',3,sq('n')],'不要把新棱上的格子算进面内。'),
          same(['*',3,'n'],'检查三条新棱的长度。','$1'),same(1,'三个新表面有一个共同点。','$2'),
          same(['^',['succ','n'],3],'总体积不符。',['+',['^','n',3],['+','$0',['+','$1','$2']]])),
        {hints:['新表面只算增加的三个方向。画一个原边长为 1 的立方体，检查八个格子各在哪一类。'],
          outro:'从小立方体的分类数得到 (n+1)³ = n³ + 3n² + 3n + 1。'})),
    lesson('border','长出来的一圈','explore','正方形的面积',
      '给边长 n 的正方形增加一行一列，新增部分可以沿两个方向数。两个边都算角落时，会多算一格。',
      task('不能用减法。接出新增的格数 k，使 n² + k = (n+1)²。',{n:N},{新增:N},[succ(double('n'))],
        rule(same(sq(['+',1,'n']),'检查角落有没有漏算或重复计算。',['+',sq('n'),'$0'])),
        {disabled:['subN','predNat'],hints:['一边数 n 格，另一边带上角落。'],outro:'相邻两个平方差了 2n+1。这也解释了为什么连续奇数之和是平方数。'})),
    lesson('repairs','能消去什么','master','乘积相等　与　因子相等',
      '截断减法与乘零都会丢失信息。找不到逆操作时，可以先研究哪些不同的输入会得到同一个输出。',
      prove('给定 a + u = b + u，以及 b + v = c + v。证明 a = c。',{
        a:N,b:N,c:N,u:N,v:N,h:'a + u = b + u',k:'b + v = c + v',
        cancel:constant('∀ b : Nat, ∀ c : Nat, ∀ a : Nat, a + b = a + c → b = c','q_lab_cancel_1_0_0','前缀消去')},'a = c',
        chain(cancelRight('a','b','u','h'),cancelRight('b','c','v','k')),
        {intro:'你已经证明过一个消去律。它能直接用在这里吗？'}),
      task('构造三个自然数 a、b、c，使 a 和 b 不同，乘同一个 c 却相等。',{},
        {a:N,b:N,c:N},[u,two,z],rule(claim(['≠','$0','$1'],'前两个数必须不同。'),same(['*','$1','$2'],'乘积仍然不同。',['*','$0','$2'])),
        {intro:'请交出一组自己构造的反例。没有给定数字卡。'}),
      task('构造 a、b，让 (a − b) + b 不等于 a。',{}, {a:N,b:N},[u,two],
        rule(claim(['≠',['+',['cut','$0','$1'],'$1'],'$0'],'这组数能还原，不能推翻猜想。')),
        {intro:'此处使用的是自然数减法。'}),
      task('每边延长任意 k 格。用 n 和 k 算出增加的面积，不使用减法。',{n:N,k:N},{新增:N},
        [times('k',plus(double('n'),'k'))],
        rule(same(sq(['+','n','k']),'这份面积不能拼成新正方形。',['+',sq('n'),'$0'])),
        {disabled:['subN','predNat'],alternate:[plus(double(times('n','k')),times('k','k'))],intro:'旧正方形边长为 n。增加量必须对任意 n、k 都正确。'}))
  ],
  3:[
    lesson('pay','差额藏在哪里','explore','a ≤ b',
      '上限是 b，实际用量是 a。小于上限和刚好用完都算合格。观察两条数轴在相等时的判定。',
      task('构造差额。若 a 不超过 b，补足差额应恰好等于 b。若超出，差额应为零。',{a:N,b:N},{差额:N},[cut('b','a')],
        all(orderedN,same(['max','a','b'],'重新加回去，应该得到较大的一方。',['+','a','$0'])),
        {unlock:['lessN','equalN'],hints:['试一组余量为零、另一组还缺几格的输入。']})),
    lesson('order','把顺序写成命题','build','a ≤ b',
      '严格小于不包括相等。可以从严格比较和相等出发，也可以研究刚才构造的差额。',
      make('atMost','定义自然数的不超过关系，交出命题。',or(['lessN','a','b'],['equalN','a','b']),
        {alternate:[['equalN',cut('a','b'),z]],outro:'a ≤ b 等价于 a − b = 0，也等价于 b 不严格小于 a。'})),
    lesson('lower','共同下界','build','min(a,b)',
      '给两个人分配同样的预算。每人最多只能拿自己原有的数量，怎样让两个人都尽可能多拿？',
      make('minN','接出较小值函数。允许相等和零。',cut('a',cut('a','b')),
        {hints:['先从 a 中找出多于 b 的那部分。'],alternate:[cut('b',cut('b','a'))]})),
    lesson('upper','共同上界','build','max(a,b)',
      '两条生产线都要扩充到同一容量。选择足够容纳两者的最小容量。',
      make('maxN','定义较大值函数。你的线路应当自动适应两种顺序。',plus('a',cut('b','a')),
        {alternate:[cut(plus('a','b'),['minN','a','b'])]})),
    lesson('meet-order','从运算得到次序','build','a ≤ b　当且仅当　min(a,b) = a',
      '若从两个数中拿出较小的一个，得到的正好是第一个数，就能读出这两个数的先后。先把这个想法接成一个判断，再研究它为什么遵守次序的规律。',
      task('只用取较小值、取较大值和相等判断，接出一个命题，恰好在 a 不大于 b 时成立。',{a:N,b:N},{次序:P},
        [['equalN',['minN','a','b'],'a']],all(orderedN,same(['≤','a','b'],'检查两个数相等的情形。')),
        {only:['testWire','minN','maxN','equalN'],alternate:[['equalN',['maxN','a','b'],'b']],hints:['允许用等号。给两个数排序时，排在第一位的应该是谁？']}),
      prove('抽象到任意全序。证明两个方向的比较同时成立时，两个对象相等。',{
        toMin,comm:constant('∀ u : A, ∀ v : A, min u v = min v u','Q.minComm A','较小值的交换律')},
        '∀ a : A, ∀ b : A, a ≤ b → b ≤ a → a = b',
        a=>b=>h=>k=>chain(rev(A('toMin',a,b,h)),A('comm',a,b),A('toMin',b,a,k)),
        {context:orderType,creates:'leAnti',intro:'A 代表任意全序类型。把不等式变回等式，再看交换两个输入会改变什么。'}),
      prove('从较小值的结合律推出次序的传递性。',{
        toMin,fromMin,assoc:constant('∀ u : A, ∀ v : A, ∀ w : A, min (min u v) w = min u (min v w)','Q.minAssoc A','较小值的结合律')},
        '∀ a : A, ∀ b : A, ∀ c : A, a ≤ b → b ≤ c → a ≤ c',
        a=>b=>c=>h=>k=>{
          const ab=A('toMin',a,b,h),bc=A('toMin',b,c,k)
          return A('fromMin',a,c,chain(['subst',bc,['subst',ab,A('assoc',a,b,c)]],ab))
        },{context:orderType,creates:'leChain',intro:'对同三个对象，先取前两个的较小者，或先取后两个的较小者，不会改变最终的最小值。',
          hints:['想从 a ≤ b 和 b ≤ c 得到 a ≤ c，需要证明哪个较小值的等式？','先选出结合律里的三个对象，再分别利用两份条件。']})),
    lesson('strict','严格的那一段','learn','a < b　与　a ≤ b',
      '有些比较允许打平，有些要求领先。把严格小于拆成关于次序和相等的两个条件，再研究严格比较和普通比较串起来会怎样。',
      task('用不超过和相等构造严格小于的判断。不能用小于元件。',{a:N,b:N},{严格比较:P},
        [['pAnd',['atMost','a','b'],['pNot',['equalN','a','b']]]],
        all(orderedN,same(['<','a','b'],'平手时应该得到哪一种判断？')),
        {only:['testWire','atMost','equalN','pAnd','pNot','pOr','pIf','pIff','pFalse'],
          alternate:[['pNot',['atMost','b','a']]],hints:['试试用反方向的不超过表达“没有严格领先”。']}),
      prove('从 a 严格小于 b、b 不超过 c，证明 a 严格小于 c。这里用不超过且不相等表示严格小于。',{
        a:N,b:N,c:N,h:'a ≤ b ∧ (a = b → False)',k:'b ≤ c'},'a ≤ c ∧ (a = c → False)',
        both(['leChain',left('h'),'k'],e=>A(right('h'),['leAnti',left('h'),['subst',rev(e),'k']])),
        {intro:'如果首尾能打平，中间的 b 还能与 a 不同吗？',
          hints:['首尾之间的不超过只是第一个目标。','把假设的首尾相等用在第二段比较上。能否得出一个新的等式？']})),
    lesson('bounds','闭合的比较链','practice','a ≤ b ≤ c ≤ a',
      '传递性把几段比较合成一段。若起点与终点相同，研究每个中间点还能否有严格差别。',
      prove('已知 a ≤ b，b ≤ c，c ≤ d，d ≤ a。证明 a = c 且 b = d。',{a:N,b:N,c:N,d:N,h:'a ≤ b',k:'b ≤ c',r:'c ≤ d',s:'d ≤ a'},'a = c ∧ b = d',
        both(['leAnti',['leChain','h','k'],['leChain','r','s']],['leAnti',['leChain','k','r'],['leChain','s','h']]),
        {hints:['分别沿环的两个方向拿到所需的两段比较。']})),
    lesson('clamp','限制在一段区间里','master','l ≤ y ≤ h',
      '保持区间内的数不变，把左边拉到下界，把右边压到上界。两次操作合起来才给出投影到闭区间的函数。',
      task('给定 lo ≤ hi，把 x 移到区间内距离它最近的自然数。',{lo:N,hi:N,x:N},{落点:N},
        [['minN','hi',['maxN','lo','x']]],
        all([
          model({x:N,d:N,e:N},{lo:['+','x','d'],hi:['+',['+','x','d'],'e']}),
          model({lo:N,d:N,e:N},{x:['+','lo','d'],hi:['+',['+','lo','d'],'e']}),
          model({lo:N,d:N,e:N},{hi:['+','lo','d'],x:['+',['+','lo','d'],'e']})
        ],same(['min','hi',['max','lo','x']],'检查区间左侧、内部和右侧。')),
        {alternate:[['maxN','lo',['minN','hi','x']]],intro:'区间可以退化成一个点。所有位置都要用同一条线路。'}),
      task('现在端点 a 和 b 没有排好顺序。写出命题，恰好判断 x 落在两端之间，允许重合。',{a:N,b:N,x:N},
        {在内:P},[['pAnd',['atMost',['minN','a','b'],'x'],['atMost','x',['maxN','a','b']]]],
        all(triples,same(['or',['and',['≤','a','x'],['≤','x','b']],['and',['≤','b','x'],['≤','x','a']]],
          '端点可以交换，也可能只有一个允许的位置。')),
        {intro:'要对三者的一切大小关系成立。相等也要考虑。'}),
      task('把 a、b、x 从小到大排，交出排在第二位的数。重复的数分别占一个位置。',{a:N,b:N,x:N},{中位数:N},
        [['minN',['maxN','a','b'],['maxN','x',['minN','a','b']]]],
        all(triples,same(['max',['min','a','b'],['max',['min','a','x'],['min','b','x']]],'请检查被夹在中间的数。')),
        {alternate:[cut(plus(plus('a','b'),'x'),plus(['minN',['minN','a','b'],'x'],['maxN',['maxN','a','b'],'x']))],
          intro:'三个输入的顺序任意。系统会分别检验严格大小和各种并列情形。',outro:'把任意两个数当作区间端点，第三个数投到这个区间，得到的恰好就是中位数。'}))
  ],
  4:[
    lesson('overdraft','退回到零的左侧','explore','ℤ',
      '在自然数中，2 减 5 会停在零。整数用两份自然数的差保留方向。把收入接到「整数差」左端、支出接到右端。观察同一对数在两种表示下的结果。',
      task('用两组不同的收支记录表示 −2。两组的收入不能相等。',{}, {收入甲:N,支出甲:N,收入乙:N,支出乙:N},
        [z,two,u,succ(two)],rule(
          same(-2,'第一笔没有留下两份欠款。',['-',['int','$0'],['int','$1']]),
          same(-2,'第二笔没有留下两份欠款。',['-',['int','$2'],['int','$3']]),
          claim(['≠','$0','$2'],'两笔收入仍然相同。')),
        {unlock:['balance','credit','debt'],hints:['收入和支出同时增加相同的量，净变化会怎样？']}),
      task('把任意整数 a 还原成两份不会同时非零的自然数，左减右必须得到 a。',{a:I},{收入:N,支出:N},
        [credit('a'),debt('a')],all([model({a:'signed'})],
          same('a','收入减支出不能恢复原整数。',['-',['int','$0'],['int','$1']]),same(0,'两份都非零，还能继续抵消。',['*','$0','$1'])),
        {intro:'正部和负部都是自然数。用观察尝试正数、零、负数。'})),
    lesson('mirror','换个方向看','build','a + (−a) = 0',
      '数轴的原点保持不动。把同样的变化朝相反方向执行一次，就能回到起点。',
      make('negI','定义整数的相反数。',bal(debt('a'),credit('a')),{hints:['收入和支出在反向记录中各扮演什么角色？']})),
    lesson('merge','合并两本账','build','(p − q) + (r − s)',
      '合并前可以分别记录收入与支出，合并后再求一次差。两笔净额的符号彼此独立。',
      make('plusI','定义整数加法。输入两个整数，输出合并的净变化。',
        bal(plus(credit('a'),credit('b')),plus(debt('a'),debt('b'))),
        {hints:['先让两个整数各自给出正部和负部。'],outro:'两个正部、两个负部分别相加。相等的收支在最后相减时抵消。'})),
    lesson('cross','两次反向','build','(p − q)(r − s)',
      '正负号可以理解为方向。把两个差的乘积拆成四块，决定哪些项计作收入、哪些计作支出。系统会对四类符号分别验证。',
      make('timesI','定义整数乘法。对任意两个整数，包括负数和零都要成立。',
        integerProduct(),{hints:['先只看两个数都为负的情况。','展开 (p − q)(r − s)。哪两项取正号？'],outro:'正正和负负贡献正项，正负和负正贡献负项。每种情况使用同一条线路。'})),
    lesson('distance','把方向忘掉','build','|a|',
      '绝对值输出自然数。输入 a 和相反数时，输出应相同，并且只有零的距离为零。',
      make('absI','定义绝对值，交出到零的距离。',plus(credit('a'),debt('a')),
        {alternate:[['maxN',credit('a'),debt('a')]]})),
    lesson('separation','两点之间','build','d(a,b)',
      '把两点一起平移，不会改变距离。现在把到零的距离推广到任意两点。',
      make('distI','定义整数距离函数。两点重合时返回零。',['absI',plusI('a',negI('b'))],
        {alternate:[['absI',plusI('b',negI('a'))]],hints:['尝试把其中一个点移到零。']})),
    lesson('symmetry','镜面在哪儿','master','d(x,c) = d(y,c)',
      '镜像点与原来的点到中心的距离相同，而且两个点的和是中心的两倍。一个条件单独使用往往不够。',
      task('以 c 为中心反射整数 x。交出镜像 y 和它到原来的点 x 的距离。',{x:I,c:I},
        {镜像:I,间距:N},reflection(),
        all(['+','-'].map(op=>model({t:I,d:N},{x:'t',c:[op,'t',['int','d']]})),
          same(['+','c','c'],'两个点的中点不是 c。',['+','x','$0']),
          same(['nat',['abs',['-','$0','x']]],'两点间的距离不对。','$1')),
        {intro:'输入点可能位于中心任意一侧，也可能与中心重合。'}),
      task('构造两个不同的非零整数，平方相同。再交出它们的距离。',{},
        {甲:I,乙:I,距离:N},squarePair(),
        rule(claim(['≠','$0','$1'],'两点必须不同。'),claim(['≠','$0',0],'第一个点不能是零。'),
          same(sq('$1'),'两边平方不相同。',sq('$0')),same(['nat',['abs',['-','$1','$0']]],'距离不正确。','$2')),
        {intro:'这次没有给定整数。所有量都要从元件库里构造。'}))
  ],
  5:[
    lesson('fraction','同一个点的两种写法','explore','p / q',
      '用「分数」接入两个整数，构造有理数。分母非零时，同时把分子和分母乘同一非零数不会移动数轴上的点。分子与分母元件读回约分后的标准表示。',
      task('交出两个不同的正分母 d、e 和一个整数 p，使 1/d = p/e，且 d > 1。',{},
        {d:I,e:I,p:I},[bal(two,z),bal(double(two),z),bal(two,z)],
        rule(claim(['<',1,'$0'],'d 要大于一。'),claim(['<',0,'$1'],'e 要为正。'),
          claim(['≠','$0','$1'],'分母必须不同。'),
          same(['/',['rat','$2'],['rat','$1']],'它们表示不同的有理数。',['/',1,['rat','$0']])),
        {unlock:['ratio','topQ','bottomQ'],hints:['从一个简单的正分母开始，观察放大分母会发生什么。']}),
      task('交出一个严格在零和一之间的有理数。',{}, {内点:Q},[div(bal(u,z),bal(two,z))],
        rule(claim(['<',0,'$0'],'左端是严格的。'),claim(['<','$0',1],'右端是严格的。')),
        {intro:'在自然数中，零和一之间没有别的数。换成有理数会怎样？'})),
    lesson('product','先缩小，再放大','build','a × b',
      '每个有理数都能读取带符号的分子与严格为正的分母。先把分数当作缩放倍数，连续缩放两次，共同的缩放倍数是多少？',
      make('timesQ','用整数工具定义有理数乘法。输入 a、b 都是任意分数。',
        div(timesI(top('a'),top('b')),timesI(bottom('a'),bottom('b'))),
        {hints:['先考虑两次缩小到原来的几分之一。','分子之间与分母之间要分别进行什么运算？']})),
    lesson('unit','什么都不改变','build','a × e = a',
      '找一个常量，不论它乘在哪一个有理数上，都保持那个数不变。不同分数可以表示同一个单位元。',
      make('oneQ','构造有理数乘法单位元。',div(bal(u,z),bal(u,z)),{hints:['一个非零数除以自己会得到什么？']})),
    lesson('reciprocal','怎样撤销缩放','build','a ≠ 0 → a × r = 1',
      '把比例颠倒，先缩小再放大，或者先放大再缩小。零需要单独考虑。游戏沿用 Lean 的约定，分母为零时分数值为零，但零没有乘法逆元。',
      make('invQ','构造倒数函数。非零时乘回原数得到单位元，零处返回零。',div(bottom('a'),top('a')),
        {hints:['把一个非零分数的分子和分母接到观察。怎样让乘积的分子与分母相同？']})),
    lesson('divide','把份数找回来','build','b ≠ 0 → (a / b) × b = a',
      '除法要撤销分母带来的缩放。分母为零时仍按约定返回零。',
      make('divQ','用已建立的运算定义有理数除法。',timesQ('a',['invQ','b']))),
    lesson('common','两段不一样的刻度','build','a + b',
      '两份分数的单位可能不同。想一想如何找到同样大小的小格，再分别数每一份占多少格。',
      make('plusQ','构造有理数加法。分母可以不同。',fractionSum(),
        {hints:['选择一个同时包含两种刻度的公共细分。','分母放大几倍，分子也要放大相同倍数。'],outro:'分母相乘给出一种共同细分。每个分子都要乘另一份的分母。'})),
    lesson('opposite','回到原点','build','a + (−a) = 0',
      '撤销平移与撤销缩放是两个问题。它们对应两种不同的逆元。',
      make('negQ','构造有理数的加法逆元。',div(negI(top('a')),bottom('a')))),
    lesson('unit-sides','等式能从两侧使用吗','build','x × 1 = x ∧ 1 × x = x',
      '非零前提属于乘法逆元。乘法单位元则对零也适用。现在把两侧的单位元定理打包，供后面的证明使用。',
      law('unitSides','证明任意有理数 x 左右乘一都等于 x。',{right:constant('∀ x : Rat, x * 1 = x','q_lab_unit_1_0_0_law1','单位元的性质'),switchQ},
        x=>{const h=A('right',x);return both(h,chain(A('switchQ',one,x),h))},
        {hints:['用函数应用实例化全称规律。需要哪两个相乘的对象？']})),
    lesson('hole','被压成一个点','explore','a / a',
      '算式在零处有约定值，和定理是否适用是两件事。把自除得到的值接到观察，找出会让断言失败的输入。',
      task('找出有理数 a，使 a 乘自己的倒数不等于一。再交出实际的乘积。',{},
        {例外:Q,乘积:Q},zeroTest(),rule(claim(['≠','$1',1],'仍然得到了单位元。'),
          same(['*','$0',['/',1,'$0']],'乘积必须与选定的 a 对应。','$1')),
        {hints:['哪种缩放会把数轴上的所有点送到同一个位置？']})),
    lesson('cancel-fraction','约分时不能丢的条件','learn','p ≠ 0，d ≠ 0',
      '把两个分数相乘，得到的新分数何时表示一？除了分子与分母相等，你还得保证什么？这里的 p 和 d 可以是任意非零整数，不要求分数已经约到最简。',
      prove('证明整数 p 和 d 都非零时，(d / p) × (p / d) 等于一。',{
        product:constant('∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d)','q_lab_product_1_0_0_law3','任意两份分数相乘'),
        unit:constant('∀ a : Int, ∀ b : Int, a = b → b ≠ 0 → Q.frac a b = 1','Q.toOne','相等的两份'),
        swap:constant('∀ a : Int, ∀ b : Int, a * b = b * a','q_lab_cross_1_0_0_law1','整数乘法交换律'),
        nz:constant('∀ a : Int, ∀ b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0','@Int.mul_ne_zero','整数无零因子')},
        '∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1',
        p=>d=>hp=>hd=>chain(A('product',d,p,p,d),
          A('unit',timesI(d,p),timesI(p,d),A('swap',d,p),A('nz',p,d,hp,hd))),
        {symbols:symbolQ,hints:['把两份分数的分子与分母依次交给乘法规则。','新分母是哪两个数的积？它们都不为零吗？']})),
    lesson('left-inverse','什么时候能约掉自己','build','x ≠ 0 → x⁻¹ × x = 1',
      '这一次从任意有理数 x 出发。你已经知道如何读取它的标准分子与分母，也做出了倒数。现在要为刚证明的整数结论找到合适的输入。',
      law('undoQ','对任意非零有理数 x，从分数的表示证明左逆元律。',{
        repr:constant('∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x)','Q.expand','分数表示'),
        inv:constant('∀ x : Rat, Rat.inv x = Q.frac (Q.den x) (Rat.num x)','q_lab_reciprocal_1_0_0_law1','倒数的定义'),
        num:constant('∀ x : Rat, x ≠ 0 → Rat.num x ≠ 0','Q.numNz','非零分数的分子'),
        den:constant('∀ x : Rat, Q.den x ≠ 0','Q.denNz','标准分母'),
        cancel:constant('∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1','q_lab_cancel_fraction_1_0_0','刚证明的整数结论')},
        x=>h=>chain(['mulEq',A('inv',x),A('repr',x)],A('cancel',top(x),bottom(x),A('num',x,h),A('den',x))),
        {symbols:symbolQ,hints:['把乘积的两项分别改写成分数。哪个条件需要用到 x 非零？']})),
    lesson('unique','两种撤销方式','master','b × a = 1，a × c = 1',
      '在有结合律和单位元的系统中，左逆与右逆必定相等。这一结论并不依赖乘法交换律。',
      law('uniqueQ','对任意 a、b、c，若 ba = 1 且 ac = 1，证明 b = c。',{assocQ},
        a=>b=>c=>h=>k=>chain(rev(left(A(['unitSides'],b))),['mulEq',['refl',b],rev(k)],
          rev(A('assocQ',b,a,c)),['mulEq',h,['refl',c]],right(A(['unitSides'],c))),
        {intro:'这里只有通用的乘法结合律。自己从元件库取用已证明的结果。'})),
    lesson('affine','从结果找回输入','explore','x ↦ a × x + b',
      '想象把一条数轴先伸缩再平移。已知某个点最后落在 y，要找回出发位置。试着比较两个操作的次序，尤其在伸缩倍数为负时。',
      task('a 不为零。交出一个 x 使 a × x + b = y。',{a:Q,b:Q,y:Q},{原像:Q},
        [divQ(plusQ('y',negQ('b')),'a')],
        all([model({a:'Rat!',b:Q,y:Q})],same('y','把原像送回原变换后没有回到 y。',['+',['*','a','$0'],'b'])),
        {hints:['先把平移撤销，再用你已经定义的除法。'],
          outro:'加法逆元帮你撤销平移。伸缩只有在倍数不为零时才可逆。这两类逆元让我们能在有理数域里解一次方程。'}),
      task('找一组 a、b、y，使同一个方程同时接受两个不同的输入 x、z。要求 b 不为零。',{},
        {a:Q,b:Q,y:Q,x:Q,z:Q},[plusQ(one,negQ(one)),one,one,one,negQ(one)],
        rule(claim(['≠','$1',0],'平移量不能为零。'),claim(['≠','$3','$4'],'需要两个不同的输入。'),
          same('$2','第一个输入没到 y。',['+',['*','$0','$3'],'$1']),
          same('$2','第二个输入没到 y。',['+',['*','$0','$4'],'$1'])),
        {intro:'这次去掉关于伸缩倍数的限制。用两个不同的输入亲自证明唯一性会失败。'})),
    lesson('inside','两端之间','build','a < x < b',
      '在自然数中，两个相邻点之间没有别的自然数。给你任意两个严格有序的有理数，你能设计一种方法，保证每次都能找到新点吗？',
      make('betweenQ','对任意 a < b 构造一个严格内分点。所有区间共用一条线路。',divQ(plusQ('a','b'),plusQ(one,one)),
        {alternate:[divQ(plusQ(plusQ('a','a'),'b'),plusQ(plusQ(one,one),one))],
          hints:['观察区间很窄或两端都为负时，你的办法是否仍然成立。','可以先找出区间的长度，再从左端向右走其中的一部分。'],
          outro:'中点只是一个解。任何始终把左端向右移动一部分、又不越过右端的构造都可以。以后内分点元件保留你自己的选择。'})),
    lesson('refine','两点还不够','master','a < x < y < b',
      '在任意一段非空开区间里反复应用稠密性，就可以得到任意多个有序的内点。内点可以不等距。',
      task('对任意 a < b，交出两个严格有序的内点。',{a:Q,b:Q},{靠左:Q,靠右:Q},refine(),
        all(interval,claim(['<','a','$0'],'第一点未越过左端。'),claim(['<','$0','$1'],'两个点必须分开并按顺序排列。'),
          claim(['<','$1','b'],'第二点必须在右端之前。')),
        {intro:'输入可以为负，也可以无限接近。不能假定以前封装的内分点总在正中间。'}),
      task('给定 a < b，找出 x，使 x 到左端的距离恰好是到右端距离的两倍。',{a:Q,b:Q},{位置:Q},
        [divQ(plusQ('a',plusQ('b','b')),plusQ(one,plusQ(one,one)))],
        all(interval,claim(['<','a','$0'],'不能停在左端。'),claim(['<','$0','b'],'必须落在区间内。'),
          same(['*',2,['-','b','$0']],'两段距离不满足规定的比例。',['-','$0','a'])),
        {intro:'这一次要满足指定的比例。能落在内部仍然不够。'}),
      task('先平移 b，再乘 a，最后又平移 b 到了 y。a 非零。接出能恢复原输入的线路。',{a:Q,b:Q,y:Q},{输入:Q},
        [plusQ(divQ(plusQ('y',negQ('b')),'a'),negQ('b'))],
        all([model({a:'Rat!',b:Q,y:Q})],same('y','按照题目的先后次序再检查一次。',['+',['*','a',['+','$0','b']],'b'])),
        {intro:'平移和缩放重复出现。它们的顺序可以换吗？'}),
      prove('已知 a 非零且 a × c = 1。证明 c 是 a 的倒数。',{a:Q,c:Q,h:'a ≠ 0',k:'a * c = 1'},'c = Rat.inv a',
        rev(A(['uniqueQ'],'a',['invQ','a'],'c',A(['undoQ'],'a','h'),'k')),
        {symbols:symbolQ,intro:'从自己的通用定理中找出这里能用的性质。'}))
  ],
  6:[
    lesson('lists','一项和剩下的一串','build','[]　或　a ∷ xs',
      '自然数列表只有两种形状。它可以是空的，也可以有一个表头和一张更短的尾表。列表递归接收空表结果和处理一步的函数。函数的两个输入依次是表头的数，和处理完尾表得到的数。',
      task('用空表和添加表头元件接出一张清单，要求恰有两项，合计是五。',{}, {清单:'List Nat'},
        [['pushL',two,['pushL',succ(two),['emptyL']]]],
        rule(same(2,'清单的长度不对。',['length','$0']),same(5,'两项的和不对。',['sumList','$0'])),
        {unlock:['emptyL','pushL','foldL'],alternate:[['pushL',u,['pushL',double(two),['emptyL']]]]}),
      make('lengthL','用列表递归定义长度。每一项都要数，哪怕这一项本身是零。',['foldL',z,n=>r=>succ(r)],
        {hints:['表头是一个数。要数有多少项，是否需要用到这个数的大小？']})),
    lesson('total','同样的结构，不同的计算','build','总和(xs)',
      '刚才数的是项数。这次要保留每项的值。空表、全零清单和只有一个大数的清单各自应该得到什么？',
      make('sumL','用列表递归定义总和。',['foldL',z,n=>r=>plus(n,r)],
        {alternate:[['foldL',z,n=>r=>plus(r,n)]],hints:['用加法合并表头和尾表的结果。']})),
    lesson('inventory','一件也不能漏','explore','任意长度的列表',
      '清单的长度和总和能回答不同的问题。即使两张清单总价相同，每件物品的运费也可能让最终的账单不同。',
      task('给定清单 xs 和每件运费 d。清单的每一项是单件价格。算出含运费的总价。',{xs:'List Nat',d:N},{总价:N},
        [plus(['sumL','xs'],times('d',['lengthL','xs']))],
        rule(same(['+',['sumList','xs'],['*','d',['length','xs']]],'检查含零价物品的订单，以及空表。')),
        {hints:['你刚做好的两个元件都能接收同一张清单。']}),
      task('给任意清单 xs 加一项，使新清单的总和恰好翻倍。即使是空清单也要多一项。',{xs:'List Nat'},{清单:'List Nat'},
        [['pushL',['sumL','xs'],'xs']],
        rule(same(['succ',['length','xs']],'新清单要多一项。',['length','$0']),
          same(['*',2,['sumList','xs']],'检查新增项的数量。',['sumList','$0'])))),
    's2-6-prefix','s2-6-strong',
    lesson('halves','把步数对半分','build','⌊n / 2⌋',
      '两步组成一对。走到第 n 步时已有 r 对，现在再走一步，什么时候要把已经完成的对数加一？可以从库中取出判偶器、布尔分支和递归。',
      make('halfN','定义折半函数。输入 n，交出 n 中完整的两步对数。',rec(z,n=>r=>A(['choose',succ(r),r],['evenB',n])),
        {hints:['写出 0、1、2、3、4 步的结果。','递归的步号是迈出下一步之前的位置，第一步收到 0。'],
          outro:'原步号为奇数时，新的一步刚好凑齐下一对。折半可以把大问题缩到更小的规模。'})),
    lesson('reduce','只递归到更小的位置','explore','n = 2q + r　　0 ≤ r < 2',
      '二进制的最后一位只记录奇偶。去掉这一位得到更短的前缀。对正整数，前缀一定严格变小，这保证反复去掉末位会终止。',
      task('输入正整数 n，构造前缀 q 与末位 r，满足 n = 2q + r、r < 2、q < n。',{n:N},
        {前缀:N,末位:N},[['halfN','n'],A(['choose',u,z],['evenB','n'])],
        all([model({k:N},{n:['+',2,['*',2,'k']]}),model({k:N},{n:['+',1,['*',2,'k']]})],
          same('n','前缀与末位还原不出原数。',['+',['*',2,'$0'],'$1']),
          claim(['<','$1',2],'末位必须能用一位二进制表示。'),claim(['<','$0','n'],'递归位置必须严格变小。')),
        {hints:['想一想前缀对应多少个完整的二步对。']})),
    lesson('digits','沿更小的位置计算','build','二进制位数',
      '「向前递归」从零开始。正数步依次收到当前位置 n 和查询函数 h。向 h 传入严格更小的 m，就能得到那里的计算结果。不同于普通递归，你必须自己决定要查询哪个位置。',
      make('bitLength','交出二进制位数函数。零用空串。每删去正数的最后一位，长度减少一。',['earlier',z,n=>h=>succ(A(h,['halfN',n]))],
        {unlock:['earlier'],hints:['把删除末位解释成一个自然数运算。','函数应用的函数端接查询函数，实参端要放入严格变小的位置。'],
          outro:'二进制末位只记录奇偶。删去它以后，自然数变成原来的一半向下取整。严格变小让反复查询终能回到零。'})),
    lesson('overflow','恰好装不下','explore','二进制表示的边界',
      '一个五位计数器刚好用完空间，再走一步就必须增加一位。可以用自己做的位数函数检查附近的数。',
      task('交出相邻的自然数 a、b 和它们的位数。a 用五位，b 要多一位。',{}, {a:N,b:N,位数甲:N,位数乙:N},
        bitBoundary(),rule(same(['succ','$0'],'两个数必须相邻。','$1'),
          same(5,'a 要用五位。',['bits','$0']),same(6,'b 要用六位。',['bits','$1']),
          same(['bits','$0'],'甲的位数与所选的数不符。','$2'),
          same(['bits','$1'],'乙的位数与所选的数不符。','$3')),
        {hints:['五位都是一时，再加一会有几个连续的进位？']})),
    lesson('bit-depth','要写多少位','learn','位数(0) = 0',
      '二进制位数按反复去掉末位的次数计算。递归时你能得到所有更小位置的答案，但只能使用带有严格下降证明的位置。',
      prove('已知对 n 的全部更小位置都能正确计数，证明下一层计数也正确。',{
        half:constant('∀ n : Nat, 0 < n → n / 2 < n','q_lab_reduce_1_0_0_law1','折半递降'),
        base:'P 0',branch:constant('∀ n : Nat, n = 0 ∨ 0 < n','Nat.eq_zero_or_pos','自然数分支'),
        step:'∀ n : Nat, 0 < n → P (n / 2) → P n'},
        '∀ n : Nat, P n',
        ['strong',n=>ih=>A(['either',h=>['subst',rev(h),'base'],h=>A('step',n,h,A(ih,['halfN',n],A('half',n,h)))],A('branch',n))],
        {context:'(P : Nat → Prop)',hints:['用强归纳。自然数的零分支和正分支分别需要什么？','在正分支中，历史函数接受一个更小的数和严格不等式。']})),
    lesson('descent','没有最后一格','build','∀ n, P n → ∃ m, m < n ∧ P m',
      '如果从任何一个满足 P 的位置都能跳到更小的同类位置，就连起点也不可能存在。用强归纳建立这个工具。这里的 P 代表任意自然数性质。',
      law('falling','证明无穷递降原理。每个满足 P 的数都有更小的同类时，证明任意 n 都不满足 P。',{},
        p=>step=>['strong',n=>ih=>pn=>['unpack',A(step,n,pn),m=>h=>A(ih,m,left(h),right(h))]],
        {hints:['先任取性质，再假设递降方法。把强归纳直接接到余下目标。','假设当前格满足性质。打开递降产生的见证，再把更小位置交给归纳假设。'],
          outro:'这条定理对任何性质都能用。它会成为排除有理数平方根的工具。'})),
    lesson('least','抓住最小的一个','learn','∃ k, P k ∧ (∀ j, j < k → ¬P j)',
      '如果某个数满足 P，而它又不是最小的，就能找到更小的同类。若处处都能更小，会与刚刚建立的原理冲突。',
      prove('非空自然数集合 P 必有最小元。刻画它时，排除所有更小的成员。',
        {p:'Nat → Prop',h:'∃ n : Nat, p n'},'∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)',
        ['dne',none=>['unpack','h',n=>pn=>A(['falling'],'p',
          a=>pa=>['dne',no=>A(none,['witness',a,both(pa,m=>lt=>pm=>A(no,['witness',m,both(lt,pm)]))])],n,pn)]],
        {hints:['反设没有最小元。要对 p 使用无穷递降，需给每个成员构造什么？','对“存在更小的成员”再做一次反证。若不存在，这个成员自身就满足最小元的定义。']})),
    lesson('square-sign','平方藏不住的那一位','explore','n² mod 2',
      '先把任意数写成两种形式，找出平方除以二的余数。试着从展开式中把成对的部分单独取出来。',
      task('对每个 k，构造 q 和 r，使 (2k+1)² = 2q + r 且 r < 2。',{k:N},{商:N,余数:N},
        [double(times('k',succ('k'))),u],rule(same(sq(['+',['*',2,'k'],1]),'平方展开不一致。',['+',['*',2,'$0'],'$1']),claim(['<','$1',2],'余数还可以再凑成一对。')),
        {hints:['把两份 2k+1 相乘，再提取所有带因子 2 的部分。']}),
      task('给定任意 a，构造布尔开关，在 a² 是偶数时点亮。不能直接算平方。',{a:N},{开关:B},
        [['evenB','a']],all(parity,same(['even',sq('a')],'检查原数与平方的奇偶关系。')),
        {disabled:['mulNat','powNat'],intro:'上一步检查了奇数的平方。偶数的平方会怎样？此处系统分别代入 2k 和 2k+1，k 为任意自然数。'})),
    lesson('square-even','等式留下的余数','build','a² = 2b² → 2 ∣ a',
      '把模二看成一台只保留末位的机器。模二可以作用在任意自然数上。现在把它用在一个未知解满足的等式上。',
      law('squareEven','从 a² = 2b² 得到 a 除以二余零。',{
        rem:constant('Nat → Nat','Q.mod2','模二函数'),
        sq:constant('∀ x : Nat, Q.mod2 (x * x) = x % 2','q_lab_square_sign_2_0_0_law1','平方的余数'),
        dbl:constant('∀ x : Nat, Q.mod2 (2 * x) = 0','Q.doubleRem','两倍的余数')},
        a=>b=>h=>chain(rev(A('sq',a)),appl('rem',h),A('dbl',times(b,b))),
        {symbols:{'Q.mod2':'($1 % 2)'},hints:['两边送入同一个函数时，相等性仍保留。']})),
    lesson('split-even','从余数到分解','build','n % 2 = 0 → n = 2 × (n / 2)',
      '余数为零时可以恢复完整的两步对。把商与余数的通用等式变成以后能调用的工具。',
      law('splitEven','把偶数写成它的一半的两倍。',{split:constant('∀ n : Nat, 2 * (n / 2) + n % 2 = n','q_lab_reduce_1_0_0_law2','商余恒等式'),add0},
        n=>h=>chain(rev(['subst',h,A('split',n)]),A('add0',times(twoLiteral(),['halfN',n]))),
        {hints:['把余数改写成零。再用加法零步。']})),
    lesson('scale-down','约掉共同的一份','build','a = 2k，a² = 2b²',
      '如果把偶数 a 写成 2k，代入后是否出现一份同样形式的新方程？这次 b 将成为新的分子。',
      law('scaleDown','构造新的平方等式，证明 b² = 2k²。',{
        factor:constant('∀ x : Nat, 2 * x * (2 * x) = 2 * (2 * (x * x))','Q.scale','平方与两倍'),
        cancel:constant('∀ x : Nat, ∀ y : Nat, 2 * x = 2 * y → x = y','Q.cancel','消去两倍')},
        a=>b=>k=>e=>h=>A('cancel',times(b,b),times(twoLiteral(),times(k,k)),chain(rev(h),['mulEq',e,e],A('factor',k))),
        {hints:['要消去哪两个量外面的 2？先构造那两个量。']})),
    lesson('smaller','新分母够小吗','learn','x² = 2y²　且　x > 0',
      '得到一个新方程只走了一半。无穷递降需要严格变小，而且下一轮的分母仍须为正。试着先判断平方的大小，再回到原数。',
      prove('任取自然数 x、y，若 x 为正且 x² = 2y²，证明 y 也为正且严格小于 x。',{
        positive:constant('∀ u : Nat, 0 < u → 0 < u * u','Q.squarePos','正数的平方'),
        factor:constant('∀ u : Nat, 0 < 2 * u → 0 < u','Q.factorPos','正乘积的因子'),
        root:constant('∀ u : Nat, 0 < u * u → 0 < u','Q.rootPos','平方为正'),
        double:constant('∀ u : Nat, 0 < u → u < 2 * u','Q.ltDouble','正数与两倍'),
        strict:constant('∀ u : Nat, ∀ v : Nat, u * u < v * v → u < v','Q.squareLt','平方严格保序')},
        '∀ x : Nat, ∀ y : Nat, 0 < x → x * x = 2 * (y * y) → 0 < y ∧ y < x',
        x=>y=>p=>e=>{
          const yy=times(y,y),h=A('factor',yy,['subst',e,A('positive',x,p)])
          return both(A('root',y,h),A('strict',y,x,['subst',rev(e),A('double',yy,h)]))
        },{hints:['y 可能为零吗？如果是零，等式右边会变成什么？','先单独证明 y² 是正数。能不能把这个中间结论用两次？']})),
    lesson('drop','制造一个更小的解','master','D(n) ↔ ∃ a, 0 < n ∧ a² = 2n²',
      '从一个候选分母出发，原分子一定是偶数。把原分子的一半作为新分母、原分母作为新分子，就能得到严格更小的解。',
      prove('D(n) 表示正分母 n 对应某个解。证明每个候选分母都有严格更小的候选分母。',{
        open:constant('∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n))','Q.openRoot','展开 D'),
        pack:constant('∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n','Q.packRoot','折叠 D'),
        compare:constant('∀ x : Nat, ∀ y : Nat, 0 < x → x * x = 2 * (y * y) → 0 < y ∧ y < x','q_lab_smaller_1_0_0','平方的大小关系')},
        '∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m)',
        descentStep(),{symbols:rootSymbols(),intro:'D(n) 表示存在自然数 a，使 n 为正且 a² = 2n²。请自己构造新分母、新分子，以及它们满足条件的证明。'})),
    lesson('sqrt','对角线能写成分数吗','master','q² ≠ 2',
      '只有先断定分母是正自然数，才能把无穷递降用在它上面。清除分母后得到的整数平方等式与这一点共同排除了有理数解。',
      prove('证明任意自然数 n 都不能是候选分母。',{
        D:constant('Nat → Prop','Q.Root','候选分母'),
        step:constant('∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m)','q_lab_drop_1_0_0','前一关的结果')},
        '∀ n : Nat, Q.Root n → False',A(['falling'],'D','step'),
        {symbols:rootSymbols(),intro:'从自己的数学库中选择一般原理，排除整个候选集合。'}),
      prove('对任意有理数 q，证明 q 的平方不等于二。',{
        q:Q,den:constant('Rat → Nat','Rat.den','正分母'),num:constant('Rat → Int','Rat.num','带符号分子'),
        pos:constant('∀ x : Rat, 0 < Rat.den x','Rat.den_pos','标准分母'),
        clear:constant('∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y)','Q.clear','乘积为自然数时清除分母'),
        cast:constant('2 = Q.cast 2','Q.two','把二看成有理数'),
        pack:constant('∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n','Q.packRoot','折叠 D'),
        none:constant('∀ n : Nat, Q.Root n → False','q_lab_sqrt_1_0_0','已证结论')},
        'q * q = 2 → False',h=>{
          const n=A('den','q'),a=['absI',A('num','q')]
          return A('none',n,A('pack',n,a,A('pos','q'),A('clear','q','q',twoLiteral(),chain(h,'cast'))))
        },{symbols:{...rootSymbols(),'Rat.num':'分子($1)','Rat.den':'分母($1)','Int.natAbs':'|$1|','Q.cast':'↑$1'},intro:'前一个任务排除了所有候选分母。现在不再给出分子、分母的具体表达式。'}))
  ]
}
function or(a,b){return ['pOr',a,b]}
function integerProduct(){
  const p=credit('a'),q=debt('a'),r=credit('b'),s=debt('b')
  return bal(plus(times(p,r),times(q,s)),plus(times(p,s),times(q,r)))
}
function reflection(){
  const y=plusI(plusI('c','c'),negI('x'))
  return [y,['distI','x',y]]
}
function squarePair(){
  const x=bal(u,z),y=negI(x)
  return [x,y,['distI',x,y]]
}
function bitBoundary(){
  const b=['powNat',two,succ(double(two))],a=['predNat',b]
  return [a,b,['bitLength',a],['bitLength',b]]
}
function cancelRight(a,b,x,h){
  return A('cancel',a,b,x,chain(['addComm',x,a],h,['addComm',b,x]))
}
function fractionSum(){
  const p=top('a'),q=bottom('a'),r=top('b'),s=bottom('b')
  return div(plusI(timesI(p,s),timesI(r,q)),timesI(q,s))
}
function zeroTest(){
  const a=plusQ(one,negQ(one))
  return [a,timesQ(a,['invQ',a])]
}
function refine(){
  const x=['betweenQ','a','b']
  return [x,['betweenQ',x,'b']]
}
function rootSymbols(){return {'Q.Root':'D($1)'}}
function twoLiteral(){return ['twice',u]}
function descentStep(){
  return n=>h=>['unpack',A('open',n,h),a=>pair=>{
    const positive=left(pair),equation=right(pair),m=['halfN',a]
    const even=A(['squareEven'],a,n,equation)
    const split=A(['splitEven'],a,even)
    const smaller=A(['scaleDown'],a,n,m,split,equation)
    const range=A('compare',n,m,positive,smaller)
    return ['witness',m,both(right(range),A('pack',m,n,left(range),smaller))]
  }]
}
