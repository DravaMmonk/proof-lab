import {A,at,B,F,N,I,P,R,S,task,lesson,prove,make,same,over,rule,claim,constant} from './author.mjs'

const not=a=>['pNot',a],and=(a,b)=>['pAnd',a,b],or=(a,b)=>['pOr',a,b],imp=(a,b)=>['pIf',a,b]
const eq=(a,b)=>['eqBit',a,b],some=f=>['someBit',f],each=f=>['eachBit',f]
const tuple=(a,b)=>['pair',a,b],left=a=>['left',a],right=a=>['right',a]
const refl=a=>['refl',a],rev=a=>['symm',a],then=(a,b)=>['trans',a,b]
const trueB=['high'],falseB=['low']
const counter=(test,msg)=>claim(test,msg)
const boolean='Bool 只有假和真两种输入。观察表里的 0 和 1 分别表示假和真。函数 10 表示假变真、真变假，00 则总是返回假。'
const onlyClaim=(test,msg)=>claim(['iff',test,true],msg)

function complementary(){
  const value=['pIff','a','b']
  return [value,not(value)]
}

export const foundations={
  1:[
    '01-01','01-letters','01-02','01-03',
    lesson('ledger','退回的两件货','master','2 : Nat　　−2 : Int',
      '数量、带方向的变化和一个开关表达不同信息。同一类型里的两个值也可能记录完全不同的事实。',
      task('原有 5 件，退回 2 件。交出退回件数、库存变化和“库存增加”开关。',
        {stock:constant(N,'5'),back:constant(N,'2'),plus:constant(I,'2'),minus:constant(I,'-2'),on:constant(B,'true'),off:constant(B,'false')},
        {件数:N,变化:I,增加:B},['back','minus','off'],
        rule(same(2,'退回件数只计数量。'),same(-2,'请检查变化的方向。','$1'),same(false,'增加开关记录变化的方向。','$2')),
        {intro:'同一张退货单要填写三种信息。只能接线，可以有用不到的项。'}))
  ],
  2:[
    '01-04','01-05','02-06','02-01','02-nested','02-pass-id','02-05','02-03',
    lesson('watch','看见函数的行为','explore','f : Bool → Bool',
      boolean+' 把一个输出连到「观察」，再把观察的输出接下去。打开底部「观察」可以比较各行。观察不会改变值，也能查看没有接到目标的支路。',
      task('让任意开关 x 经过同一个函数 f 两次。比较第一次和第二次的结果。',{x:B,f:F},{两次:B},
        [A('f',['testWire',A('f','x')])],rule(same(at('f',at('f','x')),'要覆盖四种函数，包括取反。')),
        {unlock:['testWire','low','high'],start:[A('f',['testWire',null])],
          hints:['一个函数输出可以分叉，反复接到函数应用的函数端。','把第一次应用的结果接到观察的输入。'],
          outro:'取反两次回到原值。常值函数做两次，仍然只返回那个常值。试一试 00 和 11。'})),
    '02-two-modes',
    lesson('callbacks','夹在两次操作之间','master','(Bool → Bool) → (Bool → Bool)',
      '把函数当输入，可以改变一整套操作的执行顺序。不同顺序有时在某个输入上恰好相同，需要检查所有可能的行为。',
      task('交出一个函数。它先做 f，再做 g，最后再做一次 f。',{f:F,g:F},{变换:F},
        [x=>A('f',A('g',A('f',x)))],over({f:F,g:F,x:B},same(at('f',at('g',at('f','x'))),'请检查先后次序与最后一次操作。',at('$0','x'))),
        {kind:'definition',alternate:[['compose',['compose','f','g'],'f']],intro:boolean+' 这一次交付整台可重复使用的变换器。'}),
      task('把任意变换 h 改造成一个新变换。无论收到什么输入，都返回 h 在真值上的结果。',{},
        {改造器:'(Bool → Bool) → Bool → Bool'},[h=>x=>A(h,trueB)],
        over({h:F,x:B},same(at('h',true),'新变换必须保留 h，但忽略开关输入。',at('$0','h','x'))),
        {kind:'definition',intro:'目标有两层输入。外层接收一台机器，内层才接收开关。'}))
  ],
  3:[
    lesson('claims','先写一句话','explore','P : Prop　　h : P',
      '把 a、b 送进「写合取」「写析取」或「写蕴含」，输出的是一句可以讨论真假的话。接到观察，检查四行真值。下一步才会要求你拿出这句话的证明。',
      task('a 表示付款，b 表示发货。写出恰好排除“已付款却没有发货”的承诺。',{a:P,b:P},{承诺:P},
        [imp('a','b')],rule(same(['imp','a','b'],'承诺只在已付款却未发货时落空。')),
        {unlock:['pAnd','pOr','pIf','pFalse'],hints:['观察四种情况。没付款却发货也违背这个承诺吗？','写蕴含时，左边是前提，右边是它要求的结果。'],
          outro:'一个蕴含只有在前提真、结论假时才为假。没有人付款，不能据此断言从未发过货。'}),
      task('门可以刷卡 a 或用密码 b，但管理员 c 必须在场。写出开门条件。',{a:P,b:P,c:P},{开门:P},
        [and(or('a','b'),'c')],rule(same(['and',['or','a','b'],'c'],'管理员必须在两种开门方式下都在场。')),
        {intro:'把三件事分成两步组合。先想一个管理员没来、却有人刷卡的情形。'})),
    '03-01','03-elim','04-03-reverse','03-project','03-02','03-03','03-04','03-06','03-cases','03-false',
    lesson('denial','把相反的话写出来','build','¬P',
      '假命题在每一行都为假。怎样让 a 为真时整个陈述为假，而 a 为假时整个陈述为真？',
      make('pNot','只用命题构造器定义否定。让输出和任意命题 a 真假相反。',imp('a',['pFalse']),
        {hints:['把某个命题放在蕴含的结论端，试试观察两行真值。'],outro:'¬a 可以写成 a → ⊥。因此证明否定，就是把假设 a 推向矛盾。'})),
    '03-neg','03-contra','03-iff',
    lesson('equiv','两个条件说的是同一件事吗','build','a ↔ b',
      '如果 a 能推出 b，它们可能仍有区别。试着让同真和同假的两行都成立，另外两行都失败。',
      make('pIff','定义逻辑等价。两个命题恰好同真同假时成立。',and(imp('a','b'),imp('b','a')),
        {alternate:[or(and('a','b'),and(not('a'),not('b')))],outro:'可以检查两边是否同真同假，也可以检查两个方向的蕴含。'})),
    '03-mirror','03-morgan',
    lesson('fault','倒过来说还对吗','master','a → b　与　b → a',
      '只要找到一个前提都真、结论却假的情形，就可以推翻一条推理规则。反方向不一定成立。',
      task('构造命题 a、b，使 a 能推出 b，反过来却失败。',{},
        {a:P,b:P},[['pFalse'],not(['pFalse'])],
        rule(counter(['imp','$0','$1'],'正向承诺没有满足。'),counter(['not',['imp','$1','$0']],'反向也成立，尚未构成反例。')),
        {intro:'目标接收两个命题。请自己构造它们，不提供候选。'}),
      prove('已知 P 或 Q。两种情况下 R 都会导致矛盾，证明 R 不成立。',
        {h:'P ∨ Q',u:'P → R → False',v:'Q → R → False'},'R → False',
        A(['either','u','v'],'h'),{context:'(P Q R : Prop)',intro:'回到证明端口。构造一条在两种可能下都能工作的推理。'}))
  ],
  4:[
    lesson('ranges','一个条件能管多少对象','explore','S : Bool → Prop',
      '一个谓词接收对象，返回命题。这里对象只有两个。全称量化要求两个都满足，存在量化只需找到一个。观察表按假、真的顺序写出 S 的两行。',
      task('构造一个命题，刻画 S 至少命中一个布尔值，但没有全部命中。',{s:S},{命题:P},
        [and(some('s'),not(each('s')))],rule(same(['not',['iff',at('s',false),at('s',true)]],'空集和全集都不应命中。')),
        {unlock:['eqBit','someBit','eachBit'],hints:['先分别接出“至少一个”和“全部”，比较它们的真值。']})),
    '04-01','04-02','04-03','04-06','04-open','04-none','04-carry',
    lesson('depend','同一把钥匙','master','∀x ∃y　与　∃y ∀x',
      '前一个量词允许见证跟着对象变化，后一个量词要求提前交出一个共同的见证。交换次序可能改变真假。',
      task('构造关系 R。每把锁都有能打开它的钥匙，但没有万能钥匙。锁和钥匙都是布尔值。',{},
        {关系:R},[x=>y=>eq(x,y)],
        rule(...boolPairs()),{kind:'definition',intro:'R 接收锁和钥匙，返回能否打开的命题。请设计规则，系统会逐一检查四种配对。'}),
      prove('反过来，如果有一个 y 适合所有 x，证明每个 x 都有合适的 y。',
        {h:'∃ y : B, ∀ x : A, R x y'},'∀ x : A, ∃ y : B, R x y',
        x=>['unpack','h',y=>f=>['witness',y,A(f,x)]],
        {context:'(A B : Type) (R : A → B → Prop)',intro:'对象换成任意类型后，不再能列出所有配对。用给定的存在证明来完成一般推理。'}))
  ],
  5:[
    '05-refl','05-subst','05-symm','05-trans','04-04','05-congr','05-chain','05-def','05-places','05-counter',
    lesson('collapse','相同的读数','explore','x = y → f x = f y',
      '相等的输入有相等的输出。把箭头倒过来，就是说输出相等的两个输入一定相等。试着让这个反向命题失效。',
      task('接出一个布尔函数 f 和两个不同的输入，让 f 无法分辨它们。',{},
        {读数:F,甲:B,乙:B},[x=>falseB,falseB,trueB],
        rule(claim(['≠','$1','$2'],'两个输入必须不同。'),same(at('$0','$1'),'两个读数仍然不同。',at('$0','$2'))),
        {hints:['哪个函数完全不保留输入信息？'],outro:'函数保等不需要额外条件。想从输出倒推输入，需要单射性或其他依据。'})),
    lesson('retract','原路取回','master','g ∘ f = id',
      '左逆能把输出恢复成输入，因此有左逆的函数不可能把不同输入合在一起。',
      prove('f 把 x 和 y 送到同一点。已知 g 能撤销 f，证明 x 和 y 相等。',
        {f:'A → B',g:'B → A',x:'A',y:'A',r:'∀ z : A, g (f z) = z',h:'f x = f y'},'x = y',
        then(rev(A('r','x')),then(['congr','g','h'],A('r','y'))),
        {context:'(A B : Type)',intro:'不要假定函数可以直接消去。请用输入端给出的信息说明为什么能恢复原值。'}),
      prove('两个变换 f、g 各做两次都会复原，且彼此可交换。证明先 g 后 f 的组合做两次也会复原。',
        {f:'A → A',g:'A → A',ff:'∀ x : A, f (f x) = x',gg:'∀ x : A, g (g x) = x',swap:'∀ x : A, f (g x) = g (f x)'},
        '∀ y : A, f (g (f (g y))) = y',
        y=>{
          const gy=A('g',y)
          return then(['congr','f',rev(A('swap',gy))],then(A('ff',A('g',gy)),A('gg',y)))
        },{context:'(A : Type)',alternate:[y=>then(['congr','f',['congr','g',A('swap',y)]],
          then(['congr','f',A('gg',A('f',y))],A('ff',y)))],
          intro:'两次组合的顺序保持相同。给出对任意输入都成立的证明。'}))
  ],
  6:[
    '08-conflict','08-branch','08-em','08-dne','08-refute','08-deny','08-equivalence','08-morgan',
    lesson('logic-boundary','哪些分支真的可能','master','¬(P ∧ Q)　与　¬P ∧ ¬Q',
      '否定一组同时成立的条件，只需其中至少一个失败。要从一个双重否定得到原命题，可以使用经典推理。',
      task('让 P、Q 恰有一个成立。若 a 为真，P 要和 b 同真同假。若 a 为假，Q 要和 b 同真同假。',{a:P,b:P},
        {P:P,Q:P},complementary(),rule(
          claim(['not',['and','$0','$1']],'两个命题同时为真。'),claim(['or','$0','$1'],'两个命题同时为假。'),
          claim(['imp','a',['iff','$0','b']],'a 成立时，P 与 b 的真假应当一致。'),
          claim(['imp',['not','a'],['iff','$1','b']],'a 不成立时，Q 与 b 的真假应当一致。')),
        {intro:'要反驳“不能同时成立就表示两者都不成立”，构造一对随输入变化的命题，让每个输入都成为反例。'}),
      prove('只知道一条规则。只要能把 P 变成 Q，就会得到 P。证明 P。',{k:'(P → Q) → P'},'P',
        ['dne',np=>A(np,A('k',p=>['absurd',A(np,p)]))],
        {context:'(P Q : Prop)',intro:'可以使用已经掌握的经典原则。现在没有现成的 P 或 Q。'}))
  ],
  7:[
    '09-member','09-meet',
    lesson('outside','只保留一侧','build','A ∖ B',
      '集合用成员谓词表示。把一个元素接给集合，得到它属于该集合的命题。观察中 10 表示只含布尔假，01 表示只含布尔真。',
      make('setDiff','定义集合差，返回恰好属于 a 而不属于 b 的元素判定函数。',x=>and(A('a',x),not(A('b',x))),
        {hints:['先向目标接入抽象，拿到任意元素。','两份成员判断都要使用同一个元素。']})),
    lesson('included','包含检查器','build','A ⊆ B',
      '集合包含允许两边相等，空集包含在任何集合中。找出所有可能漏掉的成员，或者把同一个要求施加到每个元素上。',
      make('subsetB','定义集合包含。只有 a 中每个成员也在 b 中时才成立。',each(x=>imp(A('a',x),A('b',x))),
        {alternate:[not(some(['setDiff','a','b']))],outro:'A ⊆ B 等价于 A ∖ B 没有成员。不同定义可以给出同一个判断。'})),
    lesson('image','从终点看起点','explore','f(A) ⊆ B',
      '集合是一个能判断成员资格的函数。若要把一批人经 f 送到各个房间，需要检查每个人最终去了哪里。把同一条要求改写成关于起点的判断。',
      task('a 是出发者的集合，b 是开放的房间，f 分配房间。写出恰好判断所有出发者都能进入开放房间的命题。',
        {a:S,b:S,f:F},{可行:P},[['subsetB','a',x=>A('b',A('f',x))]],
        rule(same(['and',...[false,true].map(x=>['imp',at('a',x),at('b',at('f',x))])],'检查没有出发者，以及多个人去同一间房的情况。')),
        {hints:['先构造一个接收出发者、判断目的地是否开放的函数。'],outro:'从终点条件得到的出发者集合叫作逆像。原问题等价于 a 包含在 b 的逆像中。'}),
      task('现在给定 s 和 f。构造集合，收下恰好能由 s 中某个元素经 f 到达的目标。',{s:S,f:F},{像:S},
        [y=>some(x=>and(A('s',x),eq(A('f',x),y)))],
        over({s:S,f:F,y:B},same(['or',...[false,true].map(x=>['and',at('s',x),['=',at('f',x),'y']])],
          '只要有一个出发者去那里，就该收下这个目标。',at('$0','y'))),
        {kind:'definition',hints:['给定房间后，需要存在还是任意一位出发者？']})),
    '06-inj','09-relation','09-quot','09-distinguish','09-final',
    lesson('fibres','只看能区分的部分','master','x ∼ y　当且仅当　f x = f y',
      '逆像能把目标集合拉回到出发集合。按函数值分组时，一个判定能在组上定义，恰好要求它不区分同组代表。',
      task('给定 f 和两个集合 s、t。接出一个集合，收下所有经 f 后落在 s 或 t、但不同时属于两者的输入。',
        {f:F,s:S,t:S},{集合:S},[x=>{const y=A('f',x);return or(A(['setDiff','s','t'],y),A(['setDiff','t','s'],y))}],
        over({f:F,s:S,t:S,x:B},same(['not',['iff',at('s',at('f','x')),at('t',at('f','x'))]],'检查重叠部分及 f 对输入的影响。',at('$0','x'))),
        {kind:'definition',intro:boolean+' 两个集合也按相同顺序标记成员。'}),
      task('按 f 的输出分组。构造命题，恰好判断集合 s 能否在不区分同组代表时仍被准确识别。',{f:F,s:S},
        {可识别:P},[each(x=>each(y=>imp(eq(A('f',x),A('f',y)),['pIff',A('s',x),A('s',y)])))],
        rule(same(['imp',['=',at('f',false),at('f',true)],['iff',at('s',false),at('s',true)]],'检查两个被合并的元素。')),
        {intro:'如果两个元素被分到同一组，判定时只能看见组名。请交出对任意 f 和 s 都有效的判断。'}),
      task('f 把成员分到两个房间，s 表示获准者。接出允许开放的房间集合。房间里只要有人未获准就关闭，空房间保持开放。',{f:F,s:S},
        {开放:S},[y=>each(x=>imp(eq(A('f',x),y),A('s',x)))],
        over({f:F,s:S,y:B},same(['and',...[false,true].map(x=>['imp',['=',at('f',x),'y'],at('s',x)])],
          '检查空房间，也检查同一房间有两名成员的情况。',at('$0','y'))),
        {kind:'definition',alternate:[y=>not(some(x=>and(eq(A('f',x),y),not(A('s',x)))))],
          intro:'同组成员的资格未必相同。目标接收一个以房间为输入的判定函数。'}))
  ],
  8:[
    '07-option','07-fare','07-select','07-and','07-or',
    lesson('switch-proof','分类之前，先给出性质','build','P(false) 与 P(true)',
      '布尔分类接收任意一个性质 P。把布尔值送进自己做的运算，再用「布尔相等」写出一个命题。用函数抽象封装后，把整个性质交给分类规则，两个分支就由你的定义决定。',
      task('先构造一个性质。它恰好在布尔输入 b 和参数 a 不同时成立。',{a:B},{性质:S},
        [b=>not(eq(b,'a'))],over({a:B,b:B},same(['≠','a','b'],'请同时检查两种相同和两种不同的情况。',at('$0','b'))),
        {kind:'definition',hints:['交出一个函数。输入是布尔值，返回的是命题。']}),
      prove('证明任意布尔值取反两次后不变。请自己构造分类时要检查的性质。',{
        cases:constant('∀ P : Bool → Prop, P false → P true → ∀ b : Bool, P b','Q.byBool','按布尔值分类'),
        lo:constant('Bool.not false = true','q_07_select_1_0_0_law2','假值分支'),
        hi:constant('Bool.not true = false','q_07_select_1_0_0_law1','真值分支')},
        '∀ b : Bool, Bool.not (Bool.not b) = b',
        A('cases',b=>eq(['flip',['flip',b]],b),['subst',rev('lo'),'hi'],['subst',rev('hi'),'lo']),
        {creates:'flipTwice',hints:['先把分类规则接到函数应用。参数端要接入一条从开关到命题的函数。','两份证据来自先前定义的计算规律。留意每条等式的方向。'],
          outro:'两支的目标来自你自己定义的 P。假、真覆盖了所有布尔值，所以现在可以对任意开关使用这条定理。'})),
    '07-toggle',
    lesson('different','一边开，另一边关','build','Bool × Bool → Bool',
      '用已经做出的布尔工具组合一个新函数。真值表会穷举四种情况。注意分清命题和开关。',
      make('xor','定义异或。两个开关中恰好一个打开时，输出真。',['boolAnd',['boolOr','a','b'],['flip',['boolAnd','a','b']]],
        {alternate:[A(['choose','b',['flip','b']],'a')],hints:['先排除同时打开的情况。']})),
    lesson('carry','加一位，留一位','explore','0、1、2、3',
      '三盏灯代表三份只能是 0 或 1 的量。总量达到两份就换成一枚大筹码。把不同输出接到「观察」，同一个判断可以供两条线路共用。',
      task('把 a、b 和上一位的进位 c 相加。交出剩下的个位和进位。真表示一，假表示零。',{a:B,b:B,c:B},
        {个位:B,进位:B},fullAdder(),
        rule(same(['not',['iff','a',['not',['iff','b','c']]]],'个位要记录总数是奇数还是偶数。'),
          same(['or',['and','a','b'],['and','c',['or','a','b']]],'两盏或三盏灯亮时都要进位。','$1')),
        {hints:['尝试先合并前两盏灯。','取两份后，剩下的个位只取决于总数的奇偶。'],
          outro:'异或给出两位相加的个位。进位只要判断是不是至少有两位为一。把进位接去下一份相同的线路，就能继续加更多位。'})),
    '07-rec','07-induct','07-invariant',
    lesson('principle','把性质也当作输入','build','P : ℕ → Prop',
      '从前把归纳接到目标，目标替我们确定了性质。有时最终只想要某个位置的一份证据，这时要自己决定沿途保留什么。把归纳封装成先接收一个性质的工具。',
      prove('让 P、起点证据、推进方法都成为输入，输出对所有位置的证明。',{},
        '∀ P : Nat → Prop, P 0 → (∀ n : Nat, P n → P (Nat.succ n)) → ∀ n : Nat, P n',
        p=>z=>step=>['induction',z,step],
        {creates:'inductWith',hints:['先把任意性质、起点证明和推进规则逐层引入。最后一个全称目标让普通归纳来处理。'],
          outro:'「指定归纳性质」接收的是整条通用定理的参数。用函数应用依次传入性质、起点和推进规则，最后再选择位置。'})),
    lesson('memory','翻转的记忆','master','状态随每一步更新',
      '递归把上一步的结果交给下一步。归纳则要把上一步的证据推进到下一步。追踪不止一个性质，能让交替更新成为可能。',
      task('交出一台计数器。最初开，走一步就翻转一次。',{}, {计数器:'Nat → Bool'},
        [['iterate',trueB,x=>['flip',x]]],{recurrence:{type:B,base:true,step:['not','r']}},
        {creates:'evenB',kind:'definition',intro:'交出可递归执行的整台计数器。初始状态和每一步都要成立。',alternate:[['recur',trueB,i=>x=>['flip',x]]]}),
      prove('两条规律交替推进。要求在 m 处得到 p，在另一个任意位置 n 处得到 q。',
        {p:'Nat → Prop',q:'Nat → Prop',m:N,n:N,a:'p 0',b:'q 0',
          f:'∀ i : Nat, p i → q (Nat.succ i)',g:'∀ i : Nat, q i → p (Nat.succ i)'},
        'p m ∧ q n',twoTracks(),
        {intro:'计数器换成证据。两个位置彼此独立，这次目标没有告诉你归纳时要维持的性质。',
          alternate:[twoTracks(true)]}))
  ]
}
function twoTracks(automatic=false){
  const base=tuple('a','b'),step=i=>h=>tuple(A('g',i,right(h)),A('f',i,left(h)))
  const all=automatic?['induction',base,step]:A(['inductWith'],i=>and(A('p',i),A('q',i)),base,step)
  return tuple(left(A(all,'m')),right(A(all,'n')))
}
function fullAdder(){
  const diff=['xor','a','b']
  return [['xor',diff,'c'],['boolOr',['boolAnd','a','b'],['boolAnd',diff,'c']]]
}
function boolPairs(){
  const rel=(x,y)=>at('$0',x,y)
  return [false,true].flatMap(v=>[
    claim(['or',rel(v,false),rel(v,true)],'有一把锁没有钥匙。'),
    claim(['not',['and',rel(false,v),rel(true,v)]],'仍有一把钥匙能打开所有锁。')
  ])
}
