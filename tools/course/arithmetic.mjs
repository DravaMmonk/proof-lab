import {A,at,B,N,I,P,Q,task,lesson,revisit,withText,prove,make,same,rule,claim,all,model,constant} from './author.mjs'
import {orderedN,orderedI,interval} from '../../dist/core/workshop/contracts.js'
import {ops} from '../../dist/core/workshop/operators.js'

const refl=x=>['refl',x]
const z=['zero'],u=['one'],one=['oneQ'],succ=a=>['succ',a]
const plus=(a,b)=>['addNat',a,b],times=(a,b)=>['mulNat',a,b],double=x=>['twice',x],cut=(a,b)=>['subN',a,b]
const two=double(u)
const bal=(a,b)=>['balance',a,b],credit=x=>['credit',x],debt=x=>['debt',x]
const pos=n=>['ofNatI',n],negative=n=>['negSuccI',n],testZero=n=>['isZeroB',n]
const when=(test,yes,no)=>A(['choose',no,yes],test)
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
const stepsI={
  next:constant('∀ a : Int, ∀ b : Int, a * (b + 1) = a * b + a','Q.mulStep','右因子加一'),
  prev:constant('∀ b : Int, ∀ a : Int, (b + 1) * a = b * a + a','Q.stepMul','左因子加一')
}
const upI='∀ a : Int, ∀ b : Int, a * b = b * a → a * (b + 1) = (b + 1) * a'
const downI='∀ a : Int, ∀ b : Int, a * (b + 1) = (b + 1) * a → a * b = b * a'
const expandQ=constant('∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x)','Q.expand','分数的标准表示')
const productQ=constant('∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d)','q_lab_product_1_0_0_law3','任意两份分数相乘')
const normalQ=constant('∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y)','q_lab_normal_1_0_0','乘积的分数表示')
const switchQ=constant('∀ x : Rat, ∀ y : Rat, x * y = y * x','q_lab_rat_turn_1_0_0','分数乘法交换律')
const assocQ=constant('∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = x * (y * z)','q_lab_rat_group_1_0_0','分数乘法结合律')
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
const natProbe='比较零、一和更大的输入。单个例子可以推翻猜想，普遍结论还需要检查所有输入。'
export const arithmetic={
  1:[
    's2-1-step',
    withText('s2-1-unit',{1:{objective:'无论输入的自然数怎样变化，都要构造出自然数 1。',
      intro:'托盘里的「自然数零」总是给出 0。画布上的数会随案例变化。要做出固定的 1，哪种起点更可靠？',
      hints:['先切换案例，比较输入值。','零的后继是多少？']}}),
    withText('s2-1-pred',{1:{hints:['递归步骤收到位置 n 和前一次的返回值。求 n 的后继的前驱时，哪一个有用？','想想怎样把一个数交给常值函数，让它忽略下一份输入。']}}),
    lesson('edge','找不到前一格','explore','S(pred n)　与　pred(S n)',
      '退到零时会停下。让同一个数走两条线路，观察走动的顺序怎样影响结果。',
      task('两次都从自然数 n 出发，每步走一格，在零处后退仍停在零。分别交出先退后进、先进后退的终点。',{n:N},{退进:N,进退:N},
        [succ(['predNat','n']),['predNat',succ('n')]],
        all([model({},{n:0}),model({k:N},{n:['+',1,'k']})],
          same(['max',1,'n'],'先退时要留意起点。'),same('n','再检查前进一步的结果。','$1')),
        {hints:['把输入接出两条支路，观察最左端。'],outro:'先退再进只有从零出发时回不到原位。先进再退总能回到原位。'}),
      task('自己构造一个起点，反驳“先退再进总回到原位”。',{}, {反例:N},[z],
        rule(claim(['≠',['succ',['cut','$0',1]],'$0'],'从这个起点又回到了原位。')),
        {intro:'同一个操作顺序，只要有一个起点失败，就不再能说总成立。'})),
    lesson('timer','归零后重新计时','practice','3 → 2 → 1 → 0 → 3 → …',
      '倒计时器的起始值是 a。每秒减少一，显示零整整一秒后再跳回 a。把一秒内的变化记作 F(a,n)，这里的 n 是当前读数。',
      task('接出下一秒的读数。若现在显示 0，就回到 a。其余情况都只退一格。',
        {a:N,n:N},{'F(a,n)':N},[when(testZero('n'),'a',['predNat','n'])],
        all([model({a:N},{n:0}),model({a:N,k:N},{n:succ('k')})],
          same(['if',['beq','n',0],'a',['cut','n',1]],'先看零点，再检查正数时有没有只退一格。')),
        {hints:['要做判断的是起始值，还是眼前的读数？','布尔选择函数的第一个输入对应 false。']}),
      task('从 a 开始，构造一个函数，输入经过的秒数 n，返回那一秒的读数。',
        {a:N},{'u₀ = a, uₙ₊₁ = F(a,uₙ)':'Nat → Nat'},[iterate('a',x=>when(testZero(x),'a',['predNat',x]))],
        {recurrence:{type:N,base:'a',step:['if',['beq','r',0],'a',['cut','r',1]]}},
        {kind:'definition',intro:'现在 n 表示经过的秒数。a = 2 时，读数依次是 2、1、0、2、1、0……。每过一秒，把上一秒的读数代入刚才的规则 F。',
          hints:['零秒时还没有倒数。','起始值 a 始终不变。把会变化的读数作为局部输入，交给上一题的判断。'],
          outro:'倒计时要显示到零，因此每 a + 1 秒才回到原来的读数。起始值是零时，每一秒都显示零。'})),
    lesson('successor','能从终点找回起点吗','build','S(a) = S(b)',
      '有的函数会把不同输入送到相同的输出。后继能否这样做？先利用以前做出的前驱，证明后继保留了起点的信息。',
      prove('任取两个自然数，若它们的后继相等，证明它们相等。',{
        pred:constant('Nat → Nat','Nat.pred','前驱函数'),
        recover:constant('∀ n : Nat, Nat.pred (Nat.succ n) = n','q_s2_1_pred_1_0_0_law2','前驱递推')},
        '∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n',
        m=>n=>h=>chain(rev(A('recover',m)),appl('pred',h),A('recover',n)),
        {hints:['把同一个函数作用在两个后继上。','「前驱消去后继」对任意 n 成立。试着选两个不同的代入对象。']}),
      prove('从零前进一步，另从任意自然数 n 前进两步。证明两个终点不会重合。',{
        inj:constant('∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n','q_lab_successor_1_0_0','后继单射'),
        nz:constant('∀ n : Nat, Nat.succ n = 0 → False','Nat.succ_ne_zero','后继不为零')},
        '∀ n : Nat, Nat.succ 0 = Nat.succ (Nat.succ n) → False',
        n=>h=>A('nz',n,rev(A('inj',z,succ(n),h))),
        {intro:'自然数从零出发。后继永远不为零，且后继不会合并两个起点。把这两个事实合起来。'})),
    withText('s2-1-all',{
      warmup:{objective:'已知第 n 格满足 P。利用给出的两条规则，证明第 n + 1 格也满足 P。'},
      1:{objective:'已知第 0 格满足 P，且两条推进规则在每一格都适用。证明所有自然数都满足 P。'}
    }),
    withText('s2-1-gap',{
      induct:{objective:'起点可以选第 0 格或第 1 格，每次向前跳两格。证明每个自然数对应的格子都能从某个起点到达。'}
    }),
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
    withText('s2-2-count',{1:{hints:['增加一步时，上一次的结果应该怎样变化？','试试「迭代」。选一个初值，再交出每一步都要用的同一个函数。']}}),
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
    lesson('peel','只去掉第一步','build','S(a)+b = S(a)+c → a+b = a+c',
      '两边有相同的非零前缀。先试着把前缀各缩短一步，再考虑能否重复使用这个动作。',
      prove('证明相同的前缀各退一步，等式仍成立。',{},ops.peelN.out,
        a=>b=>c=>h=>['succInjective',plus(a,b),plus(a,c),chain(rev(A(['succLeft'],a,b)),h,A(['succLeft'],a,c))],
        {start:[()=>()=>()=>()=>['succInjective',null,null,null]],
          hints:['先把前缀上的后继移到整个和上，再用后继的单射性。']})),
    lesson('cancel','拿走相同的一段','build','a + b = a + c → b = c',
      '后继是单射，所以从两个后继相等能推出原数相等。要把相同的前缀逐格消去，归纳时应该对哪个量提出假设？',
      prove('对任意 b、c、a，从 a + b = a + c 推出 b = c。',{},ops.cancelNat.out,
        b=>c=>ind(h=>chain(rev(A(['zeroLeft'],b)),h,A(['zeroLeft'],c)),
          a=>ih=>h=>A(ih,['peelN',a,b,c,h])),
        {start:[()=>()=>ind(()=>['trans',null,null],()=>()=>()=>null)],hints:['先取 b 和 c，对前缀 a 归纳。','归纳假设是一条能把较短前缀的等式转成 b = c 的规则。']})),
    withText('s2-2-addEq',{1:{objective:'已知 a = b 且 c = d。证明 a + c = b + d。'}}),
    lesson('through','从最里层多走一步','build','a + (b + S(c)) = S(a + (b+c))',
      '一次递推只处理一层加法。把里面的等式带到外层时，别让 a 改变。',
      prove('证明第三段多走一步，三段的总长也多一步。',{},ops.throughN.out,
        a=>b=>c=>chain(['addEq',refl(a),['succRight',b,c]],['succRight',a,plus(b,c)]),
        {start:[()=>()=>()=>['trans',null,null]],hints:['先展开内层的递推，用加法保等把它移进外层。']})),
    lesson('nest','分三段走','build','(a + b) + c = a + (b + c)',
      '起点、总步数和分段位置是三件不同的事。加法定义决定了从哪个位置拆步最方便。',
      law('assocN','证明任意三段长度相加时，先合并前两段或先合并后两段，总长都相同。',parts,
        a=>b=>ind(chain(A('add0',plus(a,b)),rev(['addEq',['refl',a],A('add0',b)])),
          c=>h=>chain(A('addS',plus(a,b),c),appl('S',h),rev(['throughN',a,b,c]))),
        {start:[a=>b=>ind(chain(['zeroRight',plus(a,b)],rev(['addEq',refl(a),['zeroRight',b]])),
          ()=>()=>chain(null,null,null))],hints:['在第三段上归纳。把已证等式搬进更大的和时，另一项可以保持自身相等。']})),
    lesson('rewire','相邻两段换位','master','a + b + c',
      '结合律让一段和可以成为一次操作的对象。只交换相邻两段而保持首段不动。',
      prove('只用元件库，让后两段互换位置。',{a:N,b:N,c:N},'a + b + c = a + c + b',
        chain(A(['assocN'],'a','b','c'),['addEq',['refl','a'],['addComm','b','c']],rev(A(['assocN'],'a','c','b'))),
        {hints:['要先让后两项成为一个整体。']})),
    lesson('cut','减到零为止','build','n ↦ max(a−n,0)',
      '把减法看成从 a 出发退 n 步。使用已经定义的前驱。交出能接受退回步数的递归或迭代器，系统会核对任意一步的规则。',
      make('subN','从 a 后退 n 步，到零就停。定义 n ↦ max(a−n,0)。',iterate('a',x=>['predNat',x]),
        {alternate:[rec('a',n=>x=>['predNat',x])],outro:'丢掉了低于零的信息，有些加法等式便不能倒过来使用。'})),
    withText('s2-2-mul',{
      1:{objective:'每盒装 a 件。定义一个从盒数算出总件数的乘法函数。零盒有 0 件，每多一盒就在原总数右边加 a。',
        hints:['每多一盒，改变总数的办法会随盒数变化吗？','用「迭代」时，更新函数只需要接收当前总数。']}
    }),
    withText('s2-2-mulEq',{1:{objective:'已知 a = b 且 c = d。证明 a × c = b × d。'}}),
    withText('s2-2-power',{1:{hints:['比较乘方与乘法。每次更新时，运算从加法变成了什么？','试着用「迭代」。从能反映零次幂的初值出发，重复同一个更新步骤。']}}),'s2-2-machine',
    revisit('lab-join','again-double','两段路，一次乘法','a + a',
      '以前你把同一段路接到加法的两边。现在加法和两倍元件都收起来了。',
      task('用给定的元件算出两段等长道路的总长，每段长 a。',{a:N},{全长:N},
        [times(succ(u),'a')],rule(same(['+','a','a'],'要对任意一段的长度都成立。')),
        {only:['one','succ','mulNat'],alternate:[times('a',succ(u))],hints:['乘法的一个输入表示有几段路。'],
          outro:'两条等长的路，既是同一个数相加，也是把这个数乘二。'})),
    lesson('power-tiles','每层有多少小格','explore','从平面到立体',
      '原立方体固定在左前下角，加上单位小方块后，边长变成 n + 1。小方块有一整面露在指定的外表面上，才算贴着这个面。n 为零时原立方体为空。',
      task('边长 n 的立方体向右、向后、向上各扩一层。只看这三个方向的新外表面，分别数出恰好贴着 1、2、3 个面的新增方块。',{n:N},
        {贴一面:N,贴两面:N,贴三面:N},[times(succ(two),['powNat','n',two]),times(succ(two),'n'),u],
        rule(same(['*',3,sq('n')],'不要把新棱上的格子算进面内。'),
          same(['*',3,'n'],'检查三条新棱的长度。','$1'),same(1,'三个新表面有一个共同点。','$2'),
          same(['^',['succ','n'],3],'总体积不符。',['+',['^','n',3],['+','$0',['+','$1','$2']]])),
        {hints:['试试 n = 1。画出扩大的立方体，先从八个小方块中找出新增的，再给它们分类。'],
          outro:'从小立方体的分类数得到 (n+1)³ = n³ + 3n² + 3n + 1。'})),
    lesson('border','长出来的一圈','explore','正方形的面积',
      '给边长 n 的正方形增加一行一列，新增部分可以沿两个方向数。两个边都算角落时，会多算一格。',
      task('不能用减法。接出新增的格数 k，使 n² + k = (n+1)²。',{n:N},{新增:N},[succ(double('n'))],
        rule(same(sq(['+',1,'n']),'检查角落有没有漏算或重复计算。',['+',sq('n'),'$0'])),
        {disabled:['subN','predNat'],hints:['一边数 n 格，另一边带上角落。'],outro:'相邻两个平方差了 2n+1。这也解释了为什么连续奇数之和是平方数。'}),
      task('正方形边长从 n 格增至 n + k 格。用同一条线路求增加的面积，不能用减法。',{n:N,k:N},{新增:N},
        [times('k',plus(double('n'),'k'))],
        rule(same(sq(['+','n','k']),'这份面积不能拼成新正方形。',['+',sq('n'),'$0'])),
        {formerLevel:'lab-repairs@4',disabled:['subN','predNat'],alternate:[plus(double(times('n','k')),times('k','k'))],intro:'旧正方形边长为 n。增加量必须对任意 n、k 都正确。'})),
    lesson('loss','原来的数还在吗','master','截断减法与乘零',
      '截断减法与乘零都会丢失信息。找不到逆操作时，可以先研究哪些不同的输入会得到同一个输出。',
      task('构造自然数 a、b，使 (a − b) + b 不等于 a。减到零就停住。',{}, {a:N,b:N},[u,two],
        rule(claim(['≠',['+',['cut','$0','$1'],'$1'],'$0'],'这组数能还原，不能推翻猜想。')),
        {formerLevel:'lab-repairs@3',intro:'此处使用的是自然数减法。'}),
      task('构造三个自然数 a、b、c，使 a 和 b 不同，乘同一个 c 却相等。',{},
        {a:N,b:N,c:N},[u,two,z],rule(claim(['≠','$0','$1'],'前两个数必须不同。'),same(['*','$1','$2'],'乘积仍然不同。',['*','$0','$2'])),
        {formerLevel:'lab-repairs@2',intro:'请交出一组自己构造的反例。没有给定数字卡。'})),
    lesson('suffix','换到同一侧','build','a + u = b + u → a = b',
      '前缀消去要求相同的量在左侧。把等式两端的加数分别换位，得到以后可直接使用的后缀消去。',
      prove('制作加法右消去。只要两边加上了同一段，就能从结果相等推出起点相等。',{},ops.suffixN.out,
        a=>b=>u=>h=>['cancelNat',a,b,u,chain(['addComm',u,a],h,['addComm',b,u])],
        {start:[()=>()=>()=>()=>null],hints:['一边要把共同加数换到左边，另一边要从换过的位置接回原式。']})),
    lesson('repairs','能消去什么','master','a + u = b + u',
      '交换律可以把两边相同的一段移到起点。消去共同前缀后，再通过等式传递把两步结论连起来。',
      prove('给定 a + u = b + u，以及 b + v = c + v。证明 a = c。',{
        a:N,b:N,c:N,u:N,v:N,h:'a + u = b + u',k:'b + v = c + v',
        cancel:constant('∀ b : Nat, ∀ c : Nat, ∀ a : Nat, a + b = a + c → b = c','q_lab_cancel_1_0_0','前缀消去')},'a = c',
        chain(['suffixN','a','b','u','h'],['suffixN','b','c','v','k']),
        {intro:'两段等式有不同的附加量。需要消去的是哪两段？',alternate:[chain(cancelRight('a','b','u','h'),cancelRight('b','c','v','k'))]}),
      prove('两侧的附加量位置交错。找出 a、b、c、d 之间的联系，证明 d = a。',
        {a:N,b:N,c:N,d:N,u:N,v:N,h:'a + u = b + u',k:'v + c = v + b',j:'d + v = c + v'},'d = a',
        chain(['suffixN','d','c','v','j'],['cancelNat','c','b','v','k'],rev(['suffixN','a','b','u','h'])),
        {taskId:'cross',intro:'中间等式的方向和另外两条不同。'}))
  ],
  3:[
    lesson('is-zero','哪一步还在起点','build','z(0) = 真　z(n+1) = 假',
      '先把自然数变成能控制布尔分支的信号。无论到了第几步，只要走过一次就离开了起点。',
      make('isZeroB','制作判零器。输入零时返回真，所有正数都返回假。',rec(['high'],()=>()=>['low']),
        {alternate:[rec(['high'],['constant',['constant',['low']]])],
          hints:['递推规则要接收两个参数。它的输出需要依赖步号或上一步吗？']})),
    lesson('same','两个编号是否相同','build','a = b　⇔　(a ∸ b) + (b ∸ a) = 0',
      '命题可以用来证明，开关需要布尔值。截断减法会丢掉负数的部分，只看一个方向能分清小于和等于吗？',
      make('sameB','把两个编号接成开关。恰好在它们相等时开。',testZero(plus(cut('a','b'),cut('b','a'))),
        {alternate:[['boolAnd',testZero(cut('a','b')),testZero(cut('b','a'))]],hints:['让 3 和 5 分别做第一个编号，观察两个方向的差额。']})),
    lesson('reconcile','差额藏在哪里','explore','实际扣款 + 剩余额度 = 额度',
      '用量 a 可能超过限额 b。实际扣款不能超过限额。少用的部分保留，多用的部分另记为欠款。三个数都要用自然数表示。',
      task('给出实际扣款、剩余额度、欠款。三项都不得虚增，剩余额度和欠款至多一项非零。',{a:N,b:N},
        {扣款:N,余额:N,欠款:N},[['minN','a','b'],cut('b','a'),cut('a','b')],
        all(orderedN,same('a','扣款加欠款应当恢复用量。',['+','$0','$2']),
          same('b','扣款加余额应当恢复限额。',['+','$0','$1']),
          same(0,'余额和欠款不能同时为正。',['min','$1','$2'])),
        {hints:['实际扣款取决于用量和限额里较小的一个。再试试用量恰好等于限额。']})),
    lesson('order','把顺序写成命题','build','a ≤ b',
      '截断减法在零处停下。比较 2 和 5、5 和 5、7 和 5，找出前两对共有的特征。',
      make('atMost','接出命题，判断自然数 a 是否不超过 b。相等时也应成立。',['equalN',cut('a','b'),z],
        {unlock:['equalN'],alternate:[['equalN',z,cut('a','b')]],outro:'自然数减到零就停，所以 a ≤ b 等价于 a − b = 0。交换两个输入，检查的就是 b ≤ a。'})),
    lesson('lower','共同下界','build','min(a,b)',
      '两人各自的领取上限是 a 份和 b 份。如果两人必须领一样多，每人最多能领几份？',
      make('minN','接出较小值函数。允许相等和零。',cut('a',cut('a','b')),
        {hints:['先从 a 中找出多于 b 的那部分。'],alternate:[cut('b',cut('b','a'))]})),
    lesson('upper','共同上界','build','max(a,b)',
      '两条生产线原来的容量分别为 a 和 b。要把两条线调到相同容量，且都不能降低，最小能调到多少？',
      make('maxN','定义较大值函数。你的线路应当自动适应两种顺序。',cut(plus('a','b'),['minN','a','b']),
        {alternate:[plus('a',cut('b','a'))]})),
    lesson('meet-order','从运算得到次序','build','a ≤ b　当且仅当　min(a,b) = a',
      '若从两个数中拿出较小的一个，得到的正好是第一个数，就能读出这两个数的先后。先把这个想法接成一个判断，再研究它为什么遵守次序的规律。',
      task('用给定的元件构造一个命题，使它恰好在 a ≤ b 时成立。',{a:N,b:N},{次序:P},
        [['equalN',['minN','a','b'],'a']],all(orderedN,same(['≤','a','b'],'检查两个数相等的情形。')),
        {only:['minN','maxN','equalN'],alternate:[['equalN',['maxN','a','b'],'b']],hints:['允许用等号。给两个数排序时，排在第一位的应该是谁？']}),
      prove('抽象到任意全序。证明两个方向的比较同时成立时，两个对象相等。',{
        toMin,comm:constant('∀ u : A, ∀ v : A, min u v = min v u','Q.minComm A','较小值的交换律')},
        '∀ a : A, ∀ b : A, a ≤ b → b ≤ a → a = b',
        a=>b=>h=>k=>chain(rev(A('toMin',a,b,h)),A('comm',a,b),A('toMin',b,a,k)),
        {context:orderType,creates:'leAnti',start:[()=>()=>()=>()=>chain(null,null,null)],intro:'A 代表任意全序类型。把不等式变回等式，再看交换两个输入会改变什么。'}),
      prove('从较小值的结合律推出次序的传递性。',{
        toMin,fromMin,assoc:constant('∀ u : A, ∀ v : A, ∀ w : A, min (min u v) w = min u (min v w)','Q.minAssoc A','较小值的结合律')},
        '∀ a : A, ∀ b : A, ∀ c : A, a ≤ b → b ≤ c → a ≤ c',
        a=>b=>c=>h=>k=>{
          const ab=A('toMin',a,b,h),bc=A('toMin',b,c,k)
          return A('fromMin',a,c,chain(['subst',bc,['subst',ab,A('assoc',a,b,c)]],ab))
        },{context:orderType,creates:'leChain',start:[a=>b=>c=>()=>()=>A('fromMin',a,c,chain(['subst',null,['subst',null,null]],null))],intro:'对同三个对象，先取前两个的较小者，或先取后两个的较小者，不会改变最终的最小值。',
          hints:['想从 a ≤ b 和 b ≤ c 得到 a ≤ c，需要证明哪个较小值的等式？','先选出结合律里的三个对象，再分别利用两份条件。']})),
    lesson('strict','严格的那一段','learn','a < b　与　a ≤ b',
      '有些比较允许打平，有些要求领先。把严格小于拆成关于次序和相等的两个条件。',
      make('lessN','用给定的元件制作严格小于。它在 a 落后于 b 时成立。',
        ['pAnd',['atMost','a','b'],['pNot',['equalN','a','b']]],
        {only:['atMost','equalN','pAnd','pNot','pOr','pIf','pIff','pFalse'],
          alternate:[['pNot',['atMost','b','a']]],hints:['a 不超过 b 的情况中，有哪一种不满足严格小于？']})),
    lesson('strict-chain','能把领先保持到终点吗','practice','a < b ≤ c → a < c',
      '第一段有严格差距，第二段允许打平。比较首尾时，传递性给出次序，反对称性帮助排除相等。',
      prove('从 a 严格小于 b、b 不超过 c，证明 a 严格小于 c。这里用不超过且不相等表示严格小于。',{
        a:N,b:N,c:N,h:'a ≤ b ∧ (a = b → False)',k:'b ≤ c'},'a ≤ c ∧ (a = c → False)',
        both(['leChain',left('h'),'k'],e=>A(right('h'),['leAnti',left('h'),['subst',rev(e),'k']])),
        {formerLevel:'lab-strict@2',intro:'如果首尾能打平，中间的 b 还能与 a 不同吗？',
          hints:['首尾之间的不超过只是第一个目标。','把假设的首尾相等用在第二段比较上。能否得出一个新的等式？']})),
    lesson('bounds','闭合的比较链','practice','a ≤ b ≤ c ≤ d ≤ a',
      '传递性把几段比较合成一段。若起点与终点相同，研究每个中间点还能否有严格差别。',
      prove('已知 a ≤ b，b ≤ c，c ≤ d，d ≤ a。证明 a = c 且 b = d。',{a:N,b:N,c:N,d:N,h:'a ≤ b',k:'b ≤ c',r:'c ≤ d',s:'d ≤ a'},'a = c ∧ b = d',
        both(['leAnti',['leChain','h','k'],['leChain','r','s']],['leAnti',['leChain','k','r'],['leChain','s','h']]),
        {hints:['沿着给定的不等号方向，从 a 出发能走到 c 吗？再从 c 出发试试。']})),
    lesson('clamp','限制在一段区间里','master','lo ≤ y ≤ hi',
      '保持区间内的数不变，把左边拉到下界，把右边压到上界。两次操作合起来才给出投影到闭区间的函数。',
      task('给定 lo ≤ hi，在闭区间 [lo, hi] 内找出离 x 最近的自然数。两个端点都算在区间内。',{lo:N,hi:N,x:N},{落点:N},
        [['minN','hi',['maxN','lo','x']]],
        all([
          model({x:N,d:N,e:N},{lo:['+','x','d'],hi:['+',['+','x','d'],'e']}),
          model({lo:N,d:N,e:N},{x:['+','lo','d'],hi:['+',['+','lo','d'],'e']}),
          model({lo:N,d:N,e:N},{hi:['+','lo','d'],x:['+',['+','lo','d'],'e']})
        ],same(['min','hi',['max','lo','x']],'检查区间左侧、内部和右侧。')),
        {alternate:[['maxN','lo',['minN','hi','x']]],intro:'区间可以退化成一个点。所有位置都要用同一条线路。'}),
      task('端点 a、b 的顺序任意，也可能相等。判断 x 是否在它们确定的闭区间内，包含两个端点。',{a:N,b:N,x:N},
        {在内:P},[['pNot',['pOr',['lessN','x',['minN','a','b']],['lessN',['maxN','a','b'],'x']]]],
        all(triples,same(['or',['and',['≤','a','x'],['≤','x','b']],['and',['≤','b','x'],['≤','x','a']]],
          '端点可以交换，也可能只有一个允许的位置。')),
        {alternate:[['pAnd',['atMost',['minN','a','b'],'x'],['atMost','x',['maxN','a','b']]]],
          intro:'要对三者的一切大小关系成立。相等也要考虑。'}),
      task('把 a、b、x 从小到大排，交出排在第二位的数。重复的数分别占一个位置。',{a:N,b:N,x:N},{中位数:N},
        [['minN',['maxN','a','b'],['maxN','x',['minN','a','b']]]],
        all(triples,same(['max',['min','a','b'],['max',['min','a','x'],['min','b','x']]],'请检查被夹在中间的数。')),
        {alternate:[cut(plus(plus('a','b'),'x'),plus(['minN',['minN','a','b'],'x'],['maxN',['maxN','a','b'],'x']))],
          intro:'三个输入的顺序任意。系统会分别检验严格大小和各种并列情形。',outro:'把任意两个数当作区间端点，第三个数投到这个区间，得到的恰好就是中位数。'}))
  ],
  4:[
    lesson('signed','零在哪一边','learn','↑n　或　−(n+1)',
      'Lean 给每个整数恰好一种写法。非负整数直接记录 n，负整数记录离 −1 还有几步。试着让两种构造都收到零。',
      task('给定自然数 n，交出数轴上距零向右 n 步和向左 n+1 步的两个整数。',{n:N},{右端:I,左端:I},
        [pos('n'),negative('n')],rule(same(['int','n']),same(['neg',['int',['succ','n']]] ,'负数从 −1 开始。','$1')),
        {unlock:['ofNatI','negSuccI']}),
      task('给定 n，交出在零两侧、距离都为 n+1 的两个整数，先负后正。',{n:N},{左端:I,右端:I},
        [negative('n'),pos(succ('n'))],rule(same(['neg',['int',['succ','n']]]),same(['int',['succ','n']],'到零的距离应当相同。','$1')),
        {intro:'两端的距离要相同。正负构造收到的自然数也相同吗？'})),
    lesson('int-parts','从整数读回收支','build','x = ↑x⁺ − ↑x⁻',
      '整数分支接收两个函数。第一个处理 ↑n，第二个处理 −(n+1)。用函数应用把这条规则作用到这笔账上。',
      make('credit','把收入读成自然数。欠款时，收入记为零。',A(['intCases',['identity'],['constant',z]],'a'),
        {unlock:['intCases'],alternate:[A(['intCases',n=>n,()=>z],'a')],
          hints:['在非负分支，要把收到的 n 交给哪个函数才能原样返回？']}),
      make('debt','把欠款的大小读成自然数。没有欠款时返回零。',A(['intCases',['constant',z],n=>succ(n)],'a'),
        {intro:'负数分支收到 0 时欠多少？用 −1、−2、0 检查你的线路。'})),
    lesson('balance','差额落在零的哪一侧','build','净额 = ↑a − ↑b',
      '收入 a 和支出 b 都是自然数。先计算两个方向的差额。只要没有超支，就用非负分支。超支一元要写成 −1。',
      make('balance','定义整数差。收入不足也要准确算出净额，不能在零处停下。',balanceCircuit(),
        {hints:['支出减收入的截断差能判断是否超支。','从欠款的大小退一步，才是负整数构造所需的输入。']})),
    lesson('overdraft','退回到零的左侧','explore','ℤ',
      '净变化用整数表示，可以小于零。四个目标口要接的是两笔收入和两笔支出，都是自然数。用「整数差」可以核对各个案例的净变化。',
      task('填两组收支记录，每组的收入减去支出都等于 −2，且两组的收入不同。',{}, {收入甲:N,支出甲:N,收入乙:N,支出乙:N},
        [z,two,u,succ(two)],rule(
          same(-2,'甲的收入减去支出不等于 −2。',['-',['int','$0'],['int','$1']]),
          same(-2,'乙的收入减去支出不等于 −2。',['-',['int','$2'],['int','$3']]),
          claim(['≠','$0','$2'],'两笔收入仍然相同。')),
        {hints:['收入和支出同时增加相同的量，净变化会怎样？']}),
      task('给定任意整数 a，交出收入和支出两个自然数，使收入减去支出等于 a，且至少有一项为零。',{a:I},{收入:N,支出:N},
        [credit('a'),debt('a')],all([model({a:'signed'})],
          same('a','收入减支出不能恢复原整数。',['-',['int','$0'],['int','$1']]),same(0,'两份都非零，还能继续抵消。',['*','$0','$1'])),
        {intro:'正部和负部都是自然数。分别尝试正数、零、负数。'})),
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
      make('distI','每步在数轴上走一格。定义整数距离函数，返回从 a 走到 b 最少需要的步数。两点重合时返回零。',['absI',plusI('a',negI('b'))],
        {alternate:[['absI',plusI('b',negI('a'))]],hints:['尝试把其中一个点移到零。']})),
    lesson('symmetry','镜面在哪儿','master','d(x,c) = d(y,c)',
      '只要求到中心等距，原来的点本身也符合。镜像还要求中心恰好是两点的中点。当原来的点就在中心时，镜像才与它重合。',
      task('在数轴上，点 x 和它的镜像 y 以 c 为中点。交出 y 和从 x 到 y 的距离。',{x:I,c:I},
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
    lesson('factor-step','把等式平移一格','build','a × b = b × a　⇔　a × (b + 1) = (b + 1) × a',
      '先不假定整数乘法满足交换律。固定 a，可以把两种记账法看成沿整数轴行走的两个读数。每往右走一步，两边都增加 a。',
      prove('已知两种乘法顺序在 b 处给出同一个数。证明在 b + 1 处也相同。',stepsI,upI,
        a=>b=>e=>chain(A('next',a,b),['addEq',e,refl(a)],rev(A('prev',b,a))),
        {start:[()=>()=>()=>null],hints:['把两个新乘积都写成旧乘积加上相同的数。']}),
      prove('这次只知道在 b + 1 处相同。证明在 b 处已经相同。',{
        ...stepsI,cancel:constant('∀ u : Int, ∀ v : Int, ∀ c : Int, u + c = v + c → u = v','Q.eraseLast','整数加法消去')},
        downI,a=>b=>e=>A('cancel',timesI(a,b),timesI(b,a),a,chain(rev(A('next',a,b)),e,A('prev',b,a))),
        {start:[a=>b=>()=>A('cancel',timesI(a,b),timesI(b,a),null,null)],
          intro:'如果只会向右走，从零出发能走到 −1 吗？现在要反过来使用刚才的两条展开式。'})),
    lesson('turn','从零走向两边','build','a × b = b × a　（a, b ∈ ℤ）',
      '整数归纳从零向两个方向推进。固定 a，需要在零处证明两个乘积相等，再分别交出向右和向左的推进方法。',
      prove('任取整数 a，证明它与每一个整数 b 相乘都可以交换顺序。',{
        zeroR:constant('∀ a : Int, a * 0 = 0','Int.mul_zero','右乘零'),
        zeroL:constant('∀ a : Int, 0 * a = 0','Int.zero_mul','左乘零'),
        up:constant(upI,'q_lab_factor_step_1_0_0','向右推进'),
        back:constant(downI,'q_lab_factor_step_2_0_0','向左推进'),
        walk:constant('∀ a : Int, a * 0 = 0 * a → (∀ b : Int, a * b = b * a → a * (b + 1) = (b + 1) * a) → (∀ b : Int, a * (b + 1) = (b + 1) * a → a * b = b * a) → ∀ b : Int, a * b = b * a',
          'fun a => Q.walkZ (fun b => a * b = b * a)','整数双向归纳')},ops.timesCommI.out,
        a=>A('walk',a,chain(A('zeroR',a),rev(A('zeroL',a))),A('up',a),A('back',a)),
        {start:[a=>A('walk',a,null,null,null)],hints:['起点需要一个等式。后两个输入则是还在等 b 的规则。']})),
    lesson('fraction','同一个点的两种写法','explore','p / q',
      '用「分数」接入两个整数，构造有理数。分母非零时，同时把分子和分母乘同一非零数不会移动数轴上的点。分子与分母元件读回约分后的标准表示。',
      task('交出两个不同的正分母 d、e 和一个整数 p，使 1/d = p/e，且 d > 1。',{},
        {d:I,e:I,p:I},[bal(two,z),bal(double(two),z),bal(two,z)],
        rule(claim(['<',1,'$0'],'d 要大于一。'),claim(['<',0,'$1'],'e 要为正。'),
          claim(['≠','$0','$1'],'分母必须不同。'),
          same(['/',['rat','$2'],['rat','$1']],'它们表示不同的有理数。',['/',1,['rat','$0']])),
        {unlock:['ratio','topQ','denQ'],hints:['从一个简单的正分母开始，观察放大分母会发生什么。']}),
      task('交出一个严格在零和一之间的有理数。',{}, {内点:Q},[div(bal(u,z),bal(two,z))],
        rule(claim(['<',0,'$0'],'左端是严格的。'),claim(['<','$0',1],'右端是严格的。')),
        {intro:'在自然数中，零和一之间没有别的数。换成有理数会怎样？'}),
      make('bottomQ','读取任意最简分数的分母，把它转成能与分子互换位置的整数。',pos(['denQ','a']),
        {intro:'把 −2/4 化简为 −1/2，符号留在分子。Lean 用整数记录分子，用自然数记录正分母。'})),
    lesson('rescale','两张折扣牌','explore','1/2 = a/b = c/d',
      '同样的折扣可以用两组不同的整数写出来。每张牌上的数字都得大于一，两块牌的分母还要不同。',
      task('用四个大于一的整数 a、b、c、d 表示两份五折折扣。要求 a/b = c/d = 1/2 且 b < d。',{},
        {a:I,b:I,c:I,d:I},[pos(two),pos(double(two)),pos(succ(two)),pos(double(succ(two)))],
        rule(...[0,1,2,3].map(i=>claim(['<',1,'$'+i],'每个整数都要大于一。')),
          same('$1','第一张牌的分母应当是分子的两倍。',['*',2,'$0']),
          same('$3','请核对第二张牌。',['*',2,'$2']),claim(['<','$1','$3'],'第二张牌需要更大的分母。')),
        {start:[pos(two),null,pos(succ(two)),null],hints:['先选两个不同的分子，观察分母和折扣的关系。']})),
    lesson('negative-price','方向相反的倍率','explore','r < −1　且　−1 < 1/r < 0',
      '负倍率会把点送到原点的另一侧。取倒数后方向怎么变？放大的距离又会怎样？',
      task('构造一个小于 −1 的有理数 r，再交出它的倒数 s 和 r 的最简分母。要求 r 不是整数。',{},
        {倍率:Q,倒数:Q,分母:N},negativePrice(),
        rule(claim(['<','$0',-1],'第一个倍率应该小于 −1。'),
          claim(['<',1,['den','$0']],'约分后还要有大于一的分母。'),
          same(1,'两个倍率应当互为倒数。',['*','$0','$1']),same(['den','$0'],'请读取最简正分母。','$2')),
        {hints:['取一个负的奇数作分子，试一试分母为二的情形。']})),
    lesson('price-pair','找回原来的倍率','master','0 < r < 1 < s　　r + s = 5/2',
      '两张倍率卡相乘等于一，相加等于 5/2。化成最简分数以后，它们分别是 1/2 和 2。',
      task('交出互为倒数的两个正有理数 r 和 s，满足 r < 1 < s 且两数之和是 5/2。再用整数写出较小者的最简分子与分母。',{},
        {较小倍率:Q,较大倍率:Q,分子:I,分母:I},pricePair(),
        rule(claim(['<',0,'$0'],'倍率必须为正。'),claim(['<','$0',1],'第一个倍率应当小于一。'),
          same(1,'两个倍率没有互相抵消。',['*','$0','$1']),same(5,'两数之和的两倍应当为五。',['*',2,['+','$0','$1']]),
          same(['den','$0'],'请检查标准分母。',['nat','$3']),claim(['<',0,'$3'],'分母必须为正。'),
          same('$0','请核对写出的分数。',['/',['rat','$2'],['rat','$3']])),
        {intro:'两张倍率卡正好能互相撤销。你收到了它们的和与乘积，试着恢复原来的卡片。'})),
    lesson('normal','乘积的两种写法','build','x × y = (p × r) / (q × s)',
      '具体的分数有自己的最简分子和分母。把乘法的两个输入换成它们的标准表示，再应用两份分数相乘的规则。',
      prove('证明任意两个有理数的乘积，可以写成标准分子的积除以标准分母的积。',{expandQ,productQ},normalQ.type,
        x=>y=>chain(['mulEq',A('expandQ',x),A('expandQ',y)],A('productQ',top(x),bottom(x),top(y),bottom(y))),
        {symbols:symbolQ,start:[x=>y=>chain(['mulEq',A('expandQ',x),null],null)],hints:['第一段等式应当同时改写哪个乘积的两个输入？']})),
    lesson('rat-turn','两次缩放能交换吗','build','x × y = y × x',
      '交换整数因子的顺序后，分子与分母各自的值都不会变。把这个事实带回有理数等式。',
      prove('用整数的交换律证明任意两个分数相乘可以交换顺序。',{normalQ},ops.timesCommQ.out,
        x=>y=>chain(['subst',['timesCommI',bottom(x),bottom(y)],['subst',['timesCommI',top(x),top(y)],A('normalQ',x,y)]],rev(A('normalQ',y,x))),
        {symbols:symbolQ,start:[x=>y=>chain(null,rev(A('normalQ',y,x)))],
          hints:['分子和分母要分别交换。只改写其中一个，能与另一端的展开式衔接吗？']})),
    lesson('rat-group','三次缩放怎样分组','build','(x × y) × z = x × (y × z)',
      '同样沿着分子、分母分两路检查。两种分组的展开只依赖分数乘法规则，不能预先假定有理数乘法的结合律。',
      prove('从整数乘法的结合律，推出任意三个有理数相乘的结合律。',{
        first:constant('∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = Q.frac (Rat.num x * Rat.num y * Rat.num z) (Q.den x * Q.den y * Q.den z)',
          'by intro x y z; rw [q_lab_normal_1_0_0 x y, Q.expand z, q_lab_product_1_0_0_law3]; simp [Q.den, Q.frac, Rat.num_divInt_den]','先合并前两项'),
        last:constant('∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * (y * z) = Q.frac (Rat.num x * (Rat.num y * Rat.num z)) (Q.den x * (Q.den y * Q.den z))',
          'by intro x y z; rw [q_lab_normal_1_0_0 y z, Q.expand x, q_lab_product_1_0_0_law3]; simp [Q.den, Q.frac, Rat.num_divInt_den]','先合并后两项'),
        assoc:constant('∀ a : Int, ∀ b : Int, ∀ c : Int, a * b * c = a * (b * c)','Int.mul_assoc','整数乘法结合律')},ops.timesAssocQ.out,
        x=>y=>z=>chain(['subst',A('assoc',bottom(x),bottom(y),bottom(z)),['subst',A('assoc',top(x),top(y),top(z)),A('first',x,y,z)]],rev(A('last',x,y,z))),
        {symbols:symbolQ,start:[x=>y=>z=>chain(['subst',null,['subst',null,A('first',x,y,z)]],rev(A('last',x,y,z)))],
          hints:['左边先计算哪一对？把两边的分子都读成三项连乘，先找出括号不同的位置。']})),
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
        {hints:['比较非零分数的分子和分母。怎样让乘积的分子与分母相同？']})),
    lesson('divide','把份数找回来','build','b ≠ 0 → (a / b) × b = a',
      '当除数 b 不为零时，把商乘以 b 就能得到被除数 a。除数为零时的返回值是游戏的约定，零仍然没有乘法逆元。',
      make('divQ','定义有理数除法，接出 a 除以 b 的结果。游戏约定 b 为零时返回零。',timesQ('a',['invQ','b']))),
    lesson('common','两段不一样的刻度','build','a + b',
      '两份分数的单位可能不同。想一想如何找到同样大小的小格，再分别数每一份占多少格。',
      make('plusQ','构造有理数加法。分母可以不同。',fractionSum(),
        {hints:['选择一个同时包含两种刻度的公共细分。','分母放大几倍，分子也要放大相同倍数。'],outro:'分母相乘给出一种共同细分。每个分子都要乘另一份的分母。'})),
    lesson('opposite','回到原点','build','a + (−a) = 0',
      '撤销平移与撤销缩放是两个问题。它们对应两种不同的逆元。',
      make('negQ','构造有理数的加法逆元。',div(negI(top('a')),bottom('a')))),
    lesson('unit-sides','等式能从两侧使用吗','build','x × 1 = x ∧ 1 × x = x',
      '非零前提属于乘法逆元。乘法单位元则对零也适用。现在把两侧的单位元定理打包，供后面的证明使用。',
      prove('把 x × 1 的分子和分母分别化简，证明右乘一不改变 x。',{
        normalQ,expandQ,
        num:constant('∀ a : Int, a * Rat.num 1 = a','fun a => show a * 1 = a from Int.mul_one a','一的分子'),
        den:constant('∀ a : Int, a * Q.den 1 = a','fun a => show a * 1 = a from Int.mul_one a','一的分母')},
        ops.unitRightQ.out,x=>chain(['subst',A('den',bottom(x)),['subst',A('num',top(x)),A('normalQ',x,one)]],rev(A('expandQ',x))),
        {taskId:'right',symbols:symbolQ,start:[x=>chain(null,rev(A('expandQ',x)))],
          intro:'一个分数乘一，先用自己的乘积公式展开。标准形式里，一的分子和分母都是一。'}),
      law('unitSides','证明任意有理数 x 左右乘一都等于 x。',{right:constant('∀ x : Rat, x * 1 = x','q_lab_unit_sides_right_0_0','单位元的性质'),switchQ},
        x=>{const h=A('right',x);return both(h,chain(A('switchQ',one,x),h))},
        {taskId:'1',hints:['先交出右乘一的证据。左乘一能通过什么规律用到同一份证据？']})),
    lesson('hole','被压成一个点','explore','a × a⁻¹',
      '倒数元件对每个输入都有返回值。检查 a 与元件返回值的乘积是否总等于一。',
      task('设 r 是把 a 接到「倒数」元件后得到的值。找一个有理数 a，使 a × r ≠ 1。交出 a 和乘积。',{},
        {例外:Q,乘积:Q},zeroTest(),rule(claim(['≠','$1',1],'仍然得到了单位元。'),
          same(['*','$0',['/',1,'$0']],'乘积必须与选定的 a 对应。','$1')),
        {hints:['哪种缩放会把数轴上的所有点送到同一个位置？']})),
    lesson('cancel-fraction','约分时不能丢的条件','learn','p ≠ 0，d ≠ 0',
      '把两个分数相乘，得到的新分数何时表示一？除了分子与分母相等，你还得保证什么？这里的 p 和 d 可以是任意非零整数，不要求分数已经约到最简。',
      prove('证明整数 p 和 d 都非零时，(d / p) × (p / d) 等于一。',{
        product:constant('∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d)','q_lab_product_1_0_0_law3','任意两份分数相乘'),
        unit:constant('∀ a : Int, ∀ b : Int, a = b → b ≠ 0 → Q.frac a b = 1','Q.toOne','相等的两份'),
        swap:constant('∀ a : Int, ∀ b : Int, a * b = b * a','q_lab_turn_1_0_0','整数乘法交换律'),
        nz:constant('∀ a : Int, ∀ b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0','@Int.mul_ne_zero','整数无零因子')},
        '∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1',
        p=>d=>hp=>hd=>chain(A('product',d,p,p,d),
          A('unit',timesI(d,p),timesI(p,d),A('swap',d,p),A('nz',p,d,hp,hd))),
        {symbols:symbolQ,start:[p=>d=>()=>()=>chain(A('product',d,p,p,d),null)],hints:['把两份分数的分子与分母依次交给乘法规则。','新分母是哪两个数的积？它们都不为零吗？']})),
    lesson('left-inverse','什么时候能约掉自己','build','x ≠ 0 → x⁻¹ × x = 1',
      '这一次从任意有理数 x 出发。你已经知道如何读取它的标准分子与分母，也做出了倒数。现在要为刚证明的整数结论找到合适的输入。',
      law('undoQ','对任意非零有理数 x，从分数的表示证明左逆元律。',{
        repr:constant('∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x)','Q.expand','分数表示'),
        inv:constant('∀ x : Rat, Rat.inv x = Q.frac (Q.den x) (Rat.num x)','q_lab_reciprocal_1_0_0_law1','倒数的定义'),
        num:constant('∀ x : Rat, x ≠ 0 → Rat.num x ≠ 0','Q.numNz','非零分数的分子'),
        den:constant('∀ x : Rat, Q.den x ≠ 0','Q.denNz','标准分母'),
        cancel:constant('∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1','q_lab_cancel_fraction_1_0_0','刚证明的整数结论')},
        x=>h=>chain(['mulEq',A('inv',x),A('repr',x)],A('cancel',top(x),bottom(x),A('num',x,h),A('den',x))),
        {symbols:symbolQ,start:[()=>()=>chain(['mulEq',null,null],null)],hints:['把乘积的两项分别改写成分数。哪个条件需要用到 x 非零？']})),
    lesson('undo-pair','恢复起始值','build','a × c = 1 → (b × a) × c = b',
      '连续两次缩放合起来等于一。证明它们对任何起始值都没有影响。注意撤销规则给出的是哪一个方向的等式。',
      prove('从 a × c = 1 推出任意 b 先乘 a 再乘 c 都回到 b。',{},ops.undoPair.out,
        b=>a=>c=>h=>chain(['timesAssocQ',b,a,c],['mulEq',refl(b),h],['unitRightQ',b]),
        {start:[()=>()=>()=>()=>null]})),
    lesson('unique','两种撤销方式','master','b × a = 1，a × c = 1',
      '在有结合律和单位元的系统中，左逆与右逆必定相等。这一结论并不依赖乘法交换律。',
      law('uniqueQ','对任意有理数 a、b、c，若 b × a = 1 且 a × c = 1，证明 b = c。',{assocQ},
        a=>b=>c=>h=>k=>chain(['subst',h,rev(['undoPair',b,a,c,k])],right(A(['unitSides'],c))),
        {intro:'请自行选择一个能同时用到两条已知等式的中间式。',alternate:[
          a=>b=>c=>h=>k=>chain(rev(left(A(['unitSides'],b))),['mulEq',refl(b),rev(k)],
            rev(A('assocQ',b,a,c)),['mulEq',h,refl(c)],right(A(['unitSides'],c)))]})),
    lesson('affine','从结果找回输入','explore','x ↦ a × x + b',
      '想象把一条数轴先伸缩再平移。已知某个点最后落在 y，要找回出发位置。试着比较两个操作的次序，尤其在伸缩倍数为负时。',
      task('a 不为零。交出一个 x 使 a × x + b = y。',{a:Q,b:Q,y:Q},{原像:Q},
        [divQ(plusQ('y',negQ('b')),'a')],
        all([model({a:'Rat!',b:Q,y:Q})],same('y','把原像送回原变换后没有回到 y。',['+',['*','a','$0'],'b'])),
        {hints:['先把平移撤销，再用你已经定义的除法。'],
          outro:'加法逆元帮你撤销平移。伸缩只有在倍数不为零时才可逆。这两类逆元让我们能在有理数域里解一次方程。'}),
      task('这次不限制 a。构造 a、b、y 和两个不同的输入 x、z，使 b ≠ 0 且 a × x + b = a × z + b = y。',{},
        {a:Q,b:Q,y:Q,x:Q,z:Q},[plusQ(one,negQ(one)),one,one,one,negQ(one)],
        rule(claim(['≠','$1',0],'平移量不能为零。'),claim(['≠','$3','$4'],'需要两个不同的输入。'),
          same('$2','第一个输入没到 y。',['+',['*','$0','$3'],'$1']),
          same('$2','第二个输入没到 y。',['+',['*','$0','$4'],'$1'])),
        {intro:'这次去掉关于伸缩倍数的限制。用两个不同的输入亲自证明唯一性会失败。'}),
      task('原数先加 b，再乘非零数 a，最后再加一次 b，结果为 y。给定 a、b、y，求原数。',{a:Q,b:Q,y:Q},{输入:Q},
        [plusQ(divQ(plusQ('y',negQ('b')),'a'),negQ('b'))],
        all([model({a:'Rat!',b:Q,y:Q})],same('y','按照题目的先后次序再检查一次。',['+',['*','a',['+','$0','b']],'b'])),
        {formerLevel:'lab-refine@3',intro:'平移和缩放重复出现。它们的顺序可以换吗？'})),
    lesson('inside','两端之间','build','a < x < b',
      '在自然数中，两个相邻点之间没有别的自然数。给你任意两个严格有序的有理数，你能设计一种方法，保证每次都能找到新点吗？',
      make('betweenQ','对任意 a < b 构造一个严格内分点。所有区间共用一条线路。',divQ(plusQ('a','b'),plusQ(one,one)),
        {alternate:[divQ(plusQ(plusQ('a','a'),'b'),plusQ(plusQ(one,one),one))],
          hints:['观察区间很窄或两端都为负时，你的办法是否仍然成立。','可以先找出区间的长度，再从左端向右走其中的一部分。'],
          outro:'中点只是一个解。只要每次得到的点都严格在两端之间，构造就成立。以后内分点元件保留你自己的选择。'})),
    lesson('refine','两点还不够','master','a < x < y < b',
      '在任意一段非空开区间里反复应用稠密性，就可以得到任意多个有序的内点。内点可以不等距。',
      task('对任意 a < b，分别交出左点 x 和右点 y，满足 a < x < y < b。',{a:Q,b:Q},{靠左:Q,靠右:Q},refine(),
        all(interval,claim(['<','a','$0'],'第一点未越过左端。'),claim(['<','$0','$1'],'两个点必须分开并按顺序排列。'),
          claim(['<','$1','b'],'第二点必须在右端之前。')),
        {intro:'输入可以为负，也可以无限接近。不能假定以前封装的内分点总在正中间。'}),
      task('给定 a < b，在开区间 (a, b) 内找一点 x，使 x 到 a 的距离恰好是它到 b 的距离的两倍。',{a:Q,b:Q},{位置:Q},
        [divQ(plusQ('a',plusQ('b','b')),plusQ(one,plusQ(one,one)))],
        all(interval,claim(['<','a','$0'],'x 必须严格大于左端点 a。'),claim(['<','$0','b'],'x 必须严格小于右端点 b。'),
          same(['*',2,['-','b','$0']],'两段距离不满足规定的比例。',['-','$0','a'])),
        {intro:'这一次要满足指定的比例。能落在内部仍然不够。'})),
    lesson('identify','哪一个是倒数','master','a ≠ 0, a × c = 1',
      '找到了右逆元，也就找到了倒数。左逆元和右逆元的唯一性把两份结论连接起来。',
      prove('已知 a 非零且 a × c = 1。证明 c 是 a 的倒数。',{a:Q,c:Q,h:'a ≠ 0',k:'a * c = 1'},'c = Rat.inv a',
        rev(A(['uniqueQ'],'a',['invQ','a'],'c',A(['undoQ'],'a','h'),'k')),
        {formerLevel:'lab-refine@4',symbols:symbolQ,intro:'从自己的通用定理中找出这里能用的性质。'}))
  ],
  6:[
    lesson('lists','一项和剩下的一串','explore','[]　或　a ∷ xs',
      '自然数列表只有两种形状。它可以是空的，也可以有一个表头和一张更短的尾表。添加表头将一个新数放到整张清单之前。',
      task('用空表和添加表头元件接出一张清单，要求恰有两项，合计是五。',{}, {清单:'List Nat'},
        [['pushL',two,['pushL',succ(two),['emptyL']]]],
        rule(same(2,'清单的长度不对。',['length','$0']),same(5,'两项的和不对。',['sumList','$0'])),
        {unlock:['emptyL','pushL'],alternate:[['pushL',u,['pushL',double(two),['emptyL']]]]})),
    lesson('fold','只留下两份信息','build','F([]) = a　F(x∷s) = b(x,F(s))',
      '列表分类递归会交来表头 x、尾表 s 和处理尾表的结果 r。把通用规则 b 接进来，以后求长度和总和都能复用同一个折叠方法。',
      make('foldL','空表返回 a。非空时让 b 依次接收表头和尾表的处理结果，不传入尾表本身。',
        ['listRec','a',x=>()=>A('b',x)],{unlock:['listRec'],alternate:[['listRec','a',x=>()=>r=>A('b',x,r)]],
          hints:['把表头交给 b 后，得到的函数还在等哪一项？']})),
    lesson('length','一张清单有几项','build','L([]) = 0　L(x∷s) = L(s)+1',
      '用自己封装的列表折叠。它把表头和尾表的结果交给你，省去处理尾表本身的步骤。',
      make('lengthL','定义列表长度。每一项都要数，哪怕这一项本身是零。',['foldL',z,['constant',r=>succ(r)]],
        {formerLevel:'lab-lists@2',hints:['要数有多少项，是否需要用到表头的大小？']})),
    lesson('total','同样的结构，不同的计算','build','总和(xs)',
      '列表长度只记录项数。求总和还要用到每一项的值。空表、全零清单和只有一个大数的清单各自应该得到什么？',
      make('sumL','用列表折叠定义总和。',['foldL',z,n=>r=>plus(n,r)],
        {alternate:[['foldL',z,n=>r=>plus(r,n)]],hints:['用加法合并表头和尾表的结果。']})),
    lesson('inventory','一件也不能漏','explore','任意长度的列表',
      '清单的长度和总和能回答不同的问题。即使两张清单总价相同，每件物品的运费也可能让最终的账单不同。',
      task('清单 xs 每项是一个物品的价格。每件收运费 d，零价物品也收，空单不收。求含运费的总价。',{xs:'List Nat',d:N},{总价:N},
        [plus(['sumL','xs'],times('d',['lengthL','xs']))],
        rule(same(['+',['sumList','xs'],['*','d',['length','xs']]],'检查含零价物品的订单，以及空表。')),
        {hints:['你刚做好的两个元件都能接收同一张清单。']}),
      task('构造一张新清单，项数比 xs 多 1，总和恰好是 xs 的两倍。xs 可能为空。',{xs:'List Nat'},{清单:'List Nat'},
        [['pushL',['sumL','xs'],'xs']],
        rule(same(['succ',['length','xs']],'新清单要多一项。',['length','$0']),
          same(['*',2,['sumList','xs']],'新清单的总和应恰好是原来的两倍。',['sumList','$0'])),
        {intro:'这次只比较两张清单的项数和总和，不计运费。想一想原清单为空时，新清单应该满足什么条件。'})),
    lesson('parcel','把账单装回清单','practice','新清单的和 = 原价 + 含运费的总价',
      '把原订单整笔复制一次，副本合并成一行。运费只计在新增加的这一行里，金额是原订单的总运费。原有的每行照抄。',
      task('在 xs 前加一行，记录这笔订单含运费的总价。每件收 d，免费物品也要算一件。同时交出新清单的总和。',
        {xs:'List Nat',d:N},{新清单:'List Nat',新总和:N},parcel(),
        rule(same(['succ',['length','xs']],'新清单应当多一行。',['length','$0']),
          same(['+',['*',2,['sumList','xs']],['*','d',['length','xs']]],'请核对总价与运费。',['sumList','$0']),
          same(['sumList','$0'],'请从新清单读取总和。','$1')),
        {hints:['同一张清单可以同时交给列表长度和列表总和。']})),
    lesson('freight','总价一样，件数不同','master','总价 = 商品价格之和 + 件数 × 运费',
      '两件商品多花的价格可以抵消另一张清单多出的一份运费。分开计算总价和件数，比单看一张清单的价格更可靠。',
      task('每件收一元运费。构造两张清单，一张两件，一张三件。商品总价都为正，含运费的最终金额相等。再交出这个金额。',{},
        {甲:'List Nat',乙:'List Nat',应付:N},freight(),
        rule(same(2,'甲要有两件。',['length','$0']),same(3,'乙要有三件。',['length','$1']),
          claim(['<',0,['sumList','$1']],'三件商品不能全免费。'),
          same('$2','甲的账单算错了。',['+',['sumList','$0'],['length','$0']]),
          same('$2','乙的账单算错了。',['+',['sumList','$1'],['length','$1']])),
        {intro:'每件商品的价格是自然数，允许有免费样品。同一个空表、尾表或价格可以使用多次。'})),
    withText('s2-6-prefix',{
      1:{objective:'H(n) 表示所有小于 n 的自然数都满足 P。已知 H(n) 能推出 P(n)，证明对任意 n，H(n) 能推出 H(n + 1)。'},
      all:{objective:'已知对每个自然数 n，如果所有比 n 小的自然数都满足 P，就能推出 P(n)。证明所有自然数都满足 P。'}
    }),
    withText('s2-6-strong',{
      2:{objective:'已知所有小于 n 的自然数都满足 P，且 m < n。证明 P(m)。'},
      step:{objective:'已知每个 n 都有两条规则。所有较小的数都满足 P 时可推出 R(n)，而 R(n) 又能推出 P(n)。证明所有自然数都满足 P。'}
    }),
    lesson('halves','把步数对半分','build','⌊n / 2⌋',
      '每两步组成一组。走完 n 步时已有 r 个完整的组，再走一步，什么时候要把组数加一？可以从库中取出判偶器、布尔分支和递归。',
      make('halfN','定义折半函数。每两步分为一组，算出 n 步能分成多少个完整的组。落单的一步不计。',rec(z,n=>r=>A(['choose',succ(r),r],['evenB',n])),
        {hints:['写出 0、1、2、3、4 步的结果。','递归的步号是迈出下一步之前的位置，第一步收到 0。'],
          outro:'原步号为奇数时，新的一步刚好凑齐下一对。折半可以把大问题缩到更小的规模。'})),
    lesson('reduce','只递归到更小的位置','explore','n = 2q + r　　0 ≤ r < 2',
      '二进制的末位 r 只能是 0 或 1，记录着原数的奇偶。去掉这一位得到更短的前缀。对正整数，前缀一定严格变小，这保证反复去掉末位会终止。',
      task('正整数 n 的二进制末位是 r，去掉末位后的数是 q（空串表示零）。交出 q 和 r，使 n = 2q + r 且 q < n。',{n:N},
        {前缀:N,末位:N},[['halfN','n'],A(['choose',u,z],['evenB','n'])],
        all([model({k:N},{n:['+',2,['*',2,'k']]}),model({k:N},{n:['+',1,['*',2,'k']]})],
          same('n','前缀与末位还原不出原数。',['+',['*',2,'$0'],'$1']),
          claim(['<','$1',2],'末位必须能用一位二进制表示。'),claim(['<','$0','n'],'递归位置必须严格变小。')),
        {hints:['每两步分为一组。前缀表示的数与组数有什么关系？']})),
    lesson('table','只写下一格','build','T₀(0) = a　Tₙ₊₁(n+1) = b(n+1,Tₙ)',
      '一张表就是一个从编号到数值的函数。起初只有第零格写入 a，其他格为零。递归第 n 步拿到旧表，下一格的值由 b 根据新编号和旧表算出。',
      make('historyN','构造递归记录表。查询 j 时，若 j 是新格就读新值，其他格一律沿用旧表。',historyCircuit(),
        {hints:['外层递归的结果是一张表。内层函数的局部输入是要查询的编号 j。','用同一个新编号控制开关和计算新值。']})),
    lesson('earlier','写完就读','build','u(n) = Tₙ(n)',
      '要计算第五项，可以先写完第五格，再读取编号 5。把这个办法做成对所有 n 都可用的函数，封装后每步可以回看任意更小的位置。',
      make('earlier','给定初值 a 和递推规则 b。构造一个函数，对任意 n 交出刚写完第 n 格时的第 n 项。',
        n=>A(['historyN','a','b'],n,n),{hints:['第一次应用得到一整张表。第二次应用才能取出一个数。']})),
    lesson('digits','沿更小的位置计算','build','二进制位数',
      '「向前递归」从零开始。正数步依次收到当前位置 n 和查询函数 h。向 h 传入严格更小的 m，就能得到那里的计算结果。不同于普通递归，你必须自己决定要查询哪个位置。',
      make('bitLength','定义二进制位数函数。正数的写法不补前导零，零用空串表示，位数为零。',['earlier',z,n=>h=>succ(A(h,['halfN',n]))],
        {hints:['把删除末位解释成一个自然数运算。','函数应用的函数端接查询函数，实参端要放入严格变小的位置。'],
          outro:'二进制末位只记录奇偶。删去它以后，自然数变成原来的一半向下取整。严格变小让反复查询终能回到零。'})),
    lesson('overflow','恰好装不下','explore','二进制表示的边界',
      '一个五位计数器刚好用完空间，再走一步就必须增加一位。可以用自己做的位数函数检查附近的数。',
      task('构造自然数 a 和它的后继 b，使二进制位数恰好从五位增到六位。交出这两个数和各自的位数。',{}, {a:N,b:N,a的位数:N,b的位数:N},
        bitBoundary(),rule(same(['succ','$0'],'b 必须恰好比 a 大一。','$1'),
          same(5,'a 要用五位。',['bits','$0']),same(6,'b 要用六位。',['bits','$1']),
          same(['bits','$0'],'请核对 a 的二进制位数。','$2'),
          same(['bits','$1'],'请核对 b 的二进制位数。','$3')),
        {hints:['五位都是一时，再加一会有几个连续的进位？']})),
    lesson('bit-pair','同样长的二进制串','master','ℓ(a) = ℓ(b)　且　⌊a/2⌋ = ⌊b/2⌋',
      '同一段非空前缀后面接零或一，会得到两个相邻的数。删去一位后，得到的数相同，位数也正好少一。',
      task('找两个不同的四位二进制数 a < b，删去末位得到同一个数。交出两个数、共同的前缀和前缀的位数。',{},
        {较小数:N,较大数:N,前缀:N,前缀位数:N},bitPair(),
        rule(claim(['<','$0','$1'],'请检查先后顺序。'),
          same(4,'较小数要用四位。',['bits','$0']),same(4,'较大数要用四位。',['bits','$1']),
          same('$2','请核对较小数的前缀。',['half','$0']),same('$2','两个数的前缀不相同。',['half','$1']),
          same('$3','请检查前缀的位数。',['bits','$2'])),
        {intro:'把两个四位数都向右移一位，检查剩下的三位。这里不用前导零。'})),
    lesson('bit-depth','要写多少位','learn','P(0)　与　P(⌊n / 2⌋) → P(n)（n > 0）',
      '删去正整数的二进制末位，相当于除以二再向下取整。可以把 P(n) 理解为“位数函数在 n 处计算正确”。这里要证明的是适用于任意性质 P 的归纳原理。',
      prove('已知 P(0) 成立，且对每个正整数 n，由 P(⌊n / 2⌋) 能推出 P(n)。证明所有自然数都满足 P。',{
        half:constant('∀ n : Nat, 0 < n → n / 2 < n','q_lab_reduce_1_0_0_law1','折半递降'),
        base:'P 0',branch:constant('∀ n : Nat, n = 0 ∨ 0 < n','Nat.eq_zero_or_pos','自然数分支'),
        step:'∀ n : Nat, 0 < n → P (n / 2) → P n'},
        '∀ n : Nat, P n',
        ['strong',n=>ih=>A(['either',h=>['subst',rev(h),'base'],h=>A('step',n,h,A(ih,['halfN',n],A('half',n,h)))],A('branch',n))],
        {context:'(P : Nat → Prop)',start:[['strong',n=>()=>A(['either',h=>['subst',rev(h),'base'],()=>null],A('branch',n))]],hints:['用强归纳。自然数的零分支和正分支分别需要什么？','在正分支中，历史函数接受一个更小的数和严格不等式。']})),
    lesson('descent','没有最后一格','build','∀ n, P n → ∃ m, m < n ∧ P m',
      '如果从任何一个满足 P 的位置都能跳到更小的同类位置，就连起点也不可能存在。用强归纳建立这个工具。这里的 P 代表任意自然数性质。',
      law('falling','证明无穷递降原理。每个满足 P 的数都有更小的同类时，证明任意 n 都不满足 P。',{},
        p=>step=>['strong',n=>ih=>pn=>['unpack',A(step,n,pn),m=>h=>A(ih,m,left(h),right(h))]],
        {start:[()=>step=>['strong',n=>()=>()=>['unpack',A(step,n,null),()=>()=>null]]],hints:['先任取性质，再假设递降方法。把强归纳直接接到余下目标。','假设当前格满足性质。打开递降产生的见证，再把更小位置交给归纳假设。'],
          outro:'这条定理适用于自然数的任意性质。后面会用它证明 2 没有有理数平方根。'})),
    lesson('no-first','若没有最小元','practice','¬∃最小元 → 每个成员都有更小的成员',
      '固定一个成员 a。假设找不到比它更小的成员，能不能证明它就是最小元？把这个局部论证交给双重否定律。',
      prove('已知 p 没有最小元。对任意满足 p 的 a，证明存在一个更小的成员。',
        {none:'(∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False'},
        '∀ a : Nat, p a → ∃ j : Nat, j < a ∧ p j',
        a=>pa=>['dne',no=>A('none',['witness',a,both(pa,m=>lt=>pm=>A(no,['witness',m,both(lt,pm)]))])],
        {context:'(p : Nat → Prop)',start:[a=>pa=>['dne',()=>A('none',['witness',a,both(pa,null)])]],
          hints:['要证明 a 最小，任取一个比它小的 j，看看 p(j) 会让哪份假设失效。']})),
    lesson('least','抓住最小的一个','master','∃ k, p k ∧ (∀ j, j < k → ¬p j)',
      '如果某个数满足 p，却不是满足 p 的最小数，就能找到更小的同类。若能一直这样选下去，就会与无穷递降原理冲突。',
      prove('已知存在满足 p 的自然数。证明其中有最小的一个，即它满足 p，所有更小的自然数都不满足 p。',
        {p:'Nat → Prop',h:'∃ n : Nat, p n',
          smaller:constant('((∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False) → ∀ a : Nat, p a → ∃ j : Nat, j < a ∧ p j',
            'q_lab_no_first_1_0_0 p','没有最小元时的递降方法')},'∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)',
        ['dne',none=>['unpack','h',n=>pn=>A(['falling'],'p',A('smaller',none),n,pn)]],
        {hints:['反设没有最小元。用刚才得到的递降方法会推出什么？','还需要用到集合非空。']})),
    lesson('square-sign','平方藏不住的那一位','explore','n² mod 2',
      '自然数按奇偶分两类。先看奇数的平方，试着从展开式中把能被二整除的部分单独取出来。',
      task('对每个 k，构造 q 和 r，使 (2k+1)² = 2q + r 且 r < 2。',{k:N},{商:N,余数:N},
        [double(times('k',succ('k'))),u],rule(same(sq(['+',['*',2,'k'],1]),'平方展开不一致。',['+',['*',2,'$0'],'$1']),claim(['<','$1',2],'余数还可以再凑成一对。')),
        {hints:['把两份 2k+1 相乘，再提取所有带因子 2 的部分。']}),
      prove('证明任意自然数和它的平方除以二余数相同。',{
        expand:constant('∀ x : Nat, Q.mod2 (x * x) = Q.mod2 (x % 2 * (x % 2))','Q.factorRem','先取因子的余数'),
        cases:constant('∀ x : Nat, x % 2 = 0 ∨ x % 2 = 1','Q.parity','余数的两种可能'),
        low:constant('Q.mod2 (0 * 0) = 0','by decide','零的平方取余'),
        high:constant('Q.mod2 (1 * 1) = 1','by decide','一的平方取余')},ops.squareRem.out,
        x=>chain(A('expand',x),A(['either',e=>['subst',rev(e),'low'],e=>['subst',rev(e),'high']],A('cases',x))),
        {taskId:'parity',symbols:{'Q.mod2':'($1 % 2)'},start:[x=>chain(A('expand',x),A(['either',null,null],A('cases',x)))],
          intro:'余数只有零和一。把两个因子都换成各自的余数后，怎样把小数字的计算用回原来的式子？',
          hints:['假设 x 除以二余一。你手里有一的平方取余的结论，等式要朝哪个方向替换？']})),
    lesson('square-even','等式留下的余数','build','a² = 2b² → 2 ∣ a',
      '把模二看成一台只保留末位的机器。模二可以作用在任意自然数上。现在把它用在一个未知解满足的等式上。',
      law('squareEven','从 a² = 2b² 得到 a 除以二余零。',{
        rem:constant('Nat → Nat','Q.mod2','模二函数'),
        sq:constant('∀ x : Nat, Q.mod2 (x * x) = x % 2','q_lab_square_sign_parity_0_0','平方的余数'),
        dbl:constant('∀ x : Nat, Q.mod2 (2 * x) = 0','Q.doubleRem','两倍的余数')},
        a=>b=>h=>chain(rev(A('sq',a)),appl('rem',h),A('dbl',times(b,b))),
        {symbols:{'Q.mod2':'($1 % 2)'},start:[()=>()=>()=>null],hints:['两边送入同一个函数时，相等性仍保留。']})),
    lesson('split-even','从余数到分解','build','n % 2 = 0 → n = 2 × (n / 2)',
      '余数为零时可以恢复完整的两步对。把商与余数的通用等式变成以后能调用的工具。',
      law('splitEven','把偶数写成它的一半的两倍。',{split:constant('∀ n : Nat, 2 * (n / 2) + n % 2 = n','q_lab_reduce_1_0_0_law2','商余恒等式'),add0},
        n=>h=>chain(rev(['subst',h,A('split',n)]),A('add0',times(twoLiteral(),['halfN',n]))),
        {hints:['把余数改写成零。再用加法零步。']})),
    lesson('scale-down','约掉共同的一份','build','a = 2k，a² = 2b²',
      '如果把偶数 a 写成 2k，代入后是否出现一份同样形式的新方程？这次 b 将成为新的分子。',
      law('scaleDown','已知自然数 a、b、k 满足 a = 2k 且 a² = 2b²。证明 b² = 2k²。',{
        factor:constant('∀ x : Nat, 2 * x * (2 * x) = 2 * (2 * (x * x))','Q.scale','平方与两倍'),
        cancel:constant('∀ x : Nat, ∀ y : Nat, 2 * x = 2 * y → x = y','Q.cancel','消去两倍')},
        a=>b=>k=>e=>h=>A('cancel',times(b,b),times(twoLiteral(),times(k,k)),chain(rev(h),['mulEq',e,e],A('factor',k))),
        {start:[()=>b=>k=>()=>()=>A('cancel',times(b,b),times(twoLiteral(),times(k,k)),null)],hints:['要消去哪两个量外面的 2？先构造那两个量。']})),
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
        },{start:[x=>y=>()=>()=>both(A('root',y,null),A('strict',y,x,null))],hints:['y 可能为零吗？如果是零，等式右边会变成什么？','先单独证明 y² 是正数。能不能把这个中间结论用两次？']})),
    lesson('half-root','把一半代回去','build','a² = 2n² → n² = 2⌊a/2⌋²',
      '原来的等式能说明 a 是偶数。把前面证明过的拆半与约分连在一起，就能在不猜新分子的情况下写出下一个方程。',
      prove('整数方程 a² = 2n² 成立时，证明把 a 的一半放在新分母位置仍满足同样的方程。',{},ops.halfRoot.out,
        a=>n=>h=>A(['scaleDown'],a,n,['halfN',a],A(['splitEven'],a,A(['squareEven'],a,n,h)),h),
        {start:[()=>()=>()=>null]})),
    lesson('seed','交出下一个候选','practice','n > 0，a² = 2n² → ∃ m < n，D(m)',
      '先处理分子 a 已经给出的情况。D(m) 表示 m 是正的候选分母，即存在一个自然数使它的平方等于 2m²。',
      prove('已知 n 为正且 a² = 2n²。构造更小的正分母，并交出满足方程的证据。',{
        n:N,a:N,h:'0 < n ∧ a * a = 2 * (n * n)',
        pack:constant('∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n','Q.packRoot','折叠 D')},
        '∃ m : Nat, m < n ∧ Q.Root m',nextSeed(),
        {symbols:rootSymbols(),start:[['witness',['halfN','a'],both(null,null)]]})),
    lesson('drop','制造一个更小的解','master','D(n) ↔ ∃ a, 0 < n ∧ a² = 2n²',
      '从一个候选分母出发，原分子一定是偶数。把原分子的一半作为新分母、原分母作为新分子，就能得到严格更小的解。',
      prove('D(n) 表示 n > 0 且存在自然数 a 使 a² = 2n²。证明每个满足 D 的数都有严格更小的数也满足 D。',{
        open:constant('∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n))','Q.openRoot','展开 D'),
        pack:constant('∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n','Q.packRoot','折叠 D'),
        seed:constant('∀ n : Nat, ∀ a : Nat, 0 < n ∧ a * a = 2 * (n * n) → ∃ m : Nat, m < n ∧ Q.Root m',
          'q_lab_seed_1_0_0','已知分子时的递降步骤')},
        '∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m)',
        n=>h=>['unpack',A('open',n,h),a=>A('seed',n,a)],
        {symbols:rootSymbols(),intro:'这一次只知道 n 是候选分母，没有直接给出分子。请构造递降规则。',
          alternate:[n=>h=>['unpack',A('open',n,h),a=>e=>nextSeed(n,a,e)]]})),
    lesson('sqrt','对角线能写成分数吗','master','q² ≠ 2',
      '只有先断定分母是正自然数，才能把无穷递降用在它上面。清除分母后得到的整数平方等式与这一点共同排除了有理数解。',
      prove('证明不存在满足 D 的自然数 n。这里 D(n) 表示 n > 0 且存在自然数 a 使 a² = 2n²。',{
        D:constant('Nat → Prop','Q.Root','候选分母'),
        step:constant('∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m)','q_lab_drop_1_0_0','前一关的结果')},
        '∀ n : Nat, Q.Root n → False',A(['falling'],'D','step'),
        {symbols:rootSymbols(),intro:'从自己的数学库中选择一般原理，排除整个候选集合。'}),
      prove('若有理数 q 的平方等于二，证明分子的绝对值和分母满足对应的自然数方程。',{
        clear:constant('∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y)','Q.clear','乘积为自然数时清除分母'),
        cast:constant('2 = Q.cast 2','Q.two','把二看成有理数')},
        '∀ q : Rat, q * q = 2 → Int.natAbs (Rat.num q) * Int.natAbs (Rat.num q) = 2 * (Rat.den q * Rat.den q)',
        q=>h=>A('clear',q,q,twoLiteral(),chain(h,'cast')),
        {taskId:'clear',symbols:{'Rat.num':'分子($1)','Rat.den':'分母($1)','Int.natAbs':'|$1|','Q.cast':'↑$1'},
          intro:'先把有理数的等式转到自然数上。分子可能是负数，平方后符号消失。'}),
      prove('对任意有理数 q，证明 q 的平方不等于二。',{
        q:Q,den:constant('Rat → Nat','Rat.den','正分母'),num:constant('Rat → Int','Rat.num','带符号分子'),
        pos:constant('∀ x : Rat, 0 < Rat.den x','Rat.den_pos','标准分母'),
        clear:constant('∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y)','Q.clear','乘积为自然数时清除分母'),
        cast:constant('2 = Q.cast 2','Q.two','把二看成有理数'),
        pack:constant('∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n','Q.packRoot','折叠 D'),
        none:constant('∀ n : Nat, Q.Root n → False','q_s2_6_sqrt_1_0_0','不存在候选分母'),
        eq:constant('∀ q : Rat, q * q = 2 → Int.natAbs (Rat.num q) * Int.natAbs (Rat.num q) = 2 * (Rat.den q * Rat.den q)','q_s2_6_sqrt_clear_0_0','清除平方的分母')},
        'q * q = 2 → False',h=>closeRoot(A('eq','q',h)),
        {taskId:'2',alternate:[h=>closeRoot(A('clear','q','q',twoLiteral(),chain(h,'cast')))],symbols:{...rootSymbols(),'Rat.num':'分子($1)','Rat.den':'分母($1)','Int.natAbs':'|$1|','Q.cast':'↑$1'},intro:'前两步已经排除了所有候选分母，并给出了自然数方程。从一个假想的有理数解出发，导出矛盾。'}))
  ]
}
function balanceCircuit(){
  const unpaid=cut('b','a')
  return when(testZero(unpaid),pos(cut('a','b')),negative(['predNat',unpaid]))
}
function historyCircuit(){
  return rec(j=>when(testZero(j),'a',z),i=>old=>j=>{
    const next=succ(i)
    return when(['sameB',j,next],A('b',next,old),A(old,j))
  })
}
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
function nextSeed(n='n',a='a',h='h'){
  const m=['halfN',a],eq=['halfRoot',a,n,right(h)],range=['squareBound',n,m,left(h),eq]
  return ['witness',m,both(right(range),A('pack',m,n,left(range),eq))]
}

function negativePrice(){
  const x=div(negative(two),pos(two))
  return [x,['invQ',x],['denQ',x]]
}
function pricePair(){
  const x=div(pos(u),pos(two))
  return [x,['invQ',x],top(x),bottom(x)]
}

function parcel(){
  const xs=['pushL',plus(['sumL','xs'],times('d',['lengthL','xs'])),'xs']
  return [xs,['sumL',xs]]
}
function freight(){
  const end=['pushL',u,['emptyL']]
  const a=['pushL',u,end],b=['pushL',z,['pushL',z,end]]
  return [a,b,plus(['lengthL',a],['sumL',a])]
}
function bitPair(){
  const n=['powNat',two,succ(two)],prefix=['halfN',n]
  return [n,succ(n),prefix,['bitLength',prefix]]
}

function closeRoot(equation){
  const n=A('den','q'),a=['absI',A('num','q')]
  return A('none',n,A('pack',n,a,A('pos','q'),equation))
}
