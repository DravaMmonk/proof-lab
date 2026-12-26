import {A,at,B,F,N,I,P,R,S,task,lesson,withText,prove,make,same,over,rule,claim,constant} from './author.mjs'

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

const carryRule='(∃ x, P x) → (∀ x, P x → Q x) → ∃ x, Q x'
const invariantStep='Q n → P n → P (n+1)'

export const foundations={
  1:[
    '01-01',
    withText('01-letters',{
      2:{intro:'观众向售票处退了 3 张票。退票张数记作 3，已售票数的变化记作 −3，票面上印的文字记作 "3"。负号和引号各改变了什么？',
        objective:'把退票张数、已售票数的变化量和票面文字分别连到对应的类型。'}
    }),
    '01-02','01-03',
    lesson('ledger','仓库向供应商退货','master','2 : Nat　　−2 : Int',
      '数量、带方向的变化和一个开关表达不同信息。同一类型里的两个值也可能记录完全不同的事实。',
      task('仓库原有 5 件货，现将其中 2 件退给供应商。请给出退货件数、库存变化量（退货后减退货前），并判断库存是否增加。',
        {stock:constant(N,'5'),back:constant(N,'2'),plus:constant(I,'2'),minus:constant(I,'-2'),on:constant(B,'true'),off:constant(B,'false')},
        {退货件数:N,库存变化:I,是否增加:B},['back','minus','off'],
        rule(same(2,'请核对退给供应商的件数。'),same(-2,'请用退货后的库存减去退货前的库存。','$1'),same(false,'请比较退货前后的库存，判断仓库里的货是否变多了。','$2')),
        {intro:'退货件数只记录数量，库存变化量还要表示方向。最后用真或假回答仓库里的货是否变多了。有些卡片可以不用。',
          outro:'仓库里原有 5 件，退给供应商 2 件后还剩 3 件。退货件数是 2，库存变化量是 3 − 5 = −2，“库存增加”为假。'}))
  ],
  2:[
    '01-04','01-05','02-06','02-01','02-nested','02-pass-id','02-05','02-03',
    lesson('watch','看见函数的行为','explore','f : Bool → Bool',
      boolean+' 可以把第一次的结果接到「观察」元件，再从它的输出继续接线。点底部「观察」就能比较两次结果。观察不会改变值。',
      task('从开关 x 出发，连续应用同一个函数 f 两次。把第二次的结果接到目标。',{x:B,f:F},{两次:B},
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
      task('构造一个接收布尔函数 h 的改造器。它返回的新函数无论输入是假还是真，都给出 h 作用于“真”的结果。',{},
        {改造器:'(Bool → Bool) → Bool → Bool'},[h=>x=>A(h,trueB)],
        over({h:F,x:B},same(at('h',true),'新变换必须保留 h，但忽略开关输入。',at('$0','h','x'))),
        {kind:'definition',intro:'你要交出整个改造器。它先接收函数 h，再接收一个开关值。'}))
  ],
  3:[
    lesson('claims','先写一句话','explore','P : Prop　　h : P',
      '把 a、b 送进「写合取」「写析取」或「写蕴含」，输出的是一句可以讨论真假的话。点「观察」检查四种情况。本题要写出承诺本身，无需证明它总是成立。',
      task('同一笔订单中，a 表示已付款，b 表示已发货。写出一条只在“已付款却未发货”时为假的承诺。',{a:P,b:P},{承诺:P},
        [imp('a','b')],rule(same(['imp','a','b'],'承诺只在已付款却未发货时落空。')),
        {unlock:['pAnd','pOr','pIf','pFalse'],hints:['观察四种情况。没付款却发货也违背这个承诺吗？','写蕴含时，左边是前提，右边是它要求的结果。'],
          outro:'一个蕴含只有在前提真、结论假时才为假。这笔订单没付款时，承诺并没有规定能否发货。'}),
      task('写出开门条件。管理员在场（c），且刷卡（a）和密码（b）至少有一项验证通过时开门，其他情况不开门。',{a:P,b:P,c:P},{开门:P},
        [and(or('a','b'),'c')],rule(same(['and',['or','a','b'],'c'],'请同时检查管理员是否在场，以及通过验证的方式有几种。')),
        {intro:'a、b 分别表示两种验证是否通过，c 表示管理员是否在场。两种验证可以同时通过。先想想管理员没来时会怎样。'})),
    '03-01','03-elim','04-03-reverse','03-project','03-02','03-03','03-04','03-06','03-cases',
    withText('03-false',{
      1:{objective:'已知 P 成立，证明 P 与恒真命题 ⊤ 同时成立。',outro:'已知的 P 和恒真命题的标准证明合在一起，证明了 P ∧ ⊤。接下来看看把恒假命题当作假设会怎样。'},
      2:{intro:'⊥ 没有构造器。从矛盾可以推出任意命题，这条规则叫作爆炸原理。',example:'⊥ → P',objective:'证明条件句“如果 ⊥ 成立，就能推出 P”。'}
    }),
    lesson('denial','把相反的话写出来','build','¬P',
      '假命题在每一行都为假。怎样让 a 为真时整个陈述为假，而 a 为假时整个陈述为真？',
      make('pNot','只用命题构造器定义否定。让输出和任意命题 a 真假相反。',imp('a',['pFalse']),
        {hints:['把某个命题放在蕴含的结论端，试试观察两行真值。'],outro:'¬a 可以写成 a → ⊥。因此证明否定，就是把假设 a 推向矛盾。'})),
    withText('03-neg',{1:{intro:'刚才构造的否定在证明里就是通向矛盾的函数。现在从同一个条件里找出互相冲突的信息。'}}),
    '03-contra','03-iff',
    lesson('equiv','两个条件说的是同一件事吗','build','a ↔ b',
      '如果 a 能推出 b，它们可能仍有区别。试着让同真和同假的两行都成立，另外两行都失败。',
      make('pIff','定义逻辑等价。两个命题恰好同真同假时成立。',and(imp('a','b'),imp('b','a')),
        {alternate:[or(and('a','b'),and(not('a'),not('b')))],outro:'可以检查两边是否同真同假，也可以检查两个方向的蕴含。'})),
    '03-mirror','03-morgan',
    lesson('fault','倒过来说还对吗','master','a → b　与　b → a',
      '只要找到一个前提都真、结论却假的情形，就可以推翻一条推理规则。反方向不一定成立。',
      task('构造命题 a、b，让“若 a 则 b”为真，而“若 b 则 a”为假。',{},
        {a:P,b:P},[['pFalse'],not(['pFalse'])],
        rule(counter(['imp','$0','$1'],'“若 a 则 b”没有成立。'),counter(['not',['imp','$1','$0']],'反向也成立，尚未构成反例。')),
        {intro:'目标接收两个命题。请自己构造它们，不提供候选。'}),
      prove('已知 P 或 Q。两种情况下 R 都会导致矛盾，证明 R 不成立。',
        {h:'P ∨ Q',u:'P → R → False',v:'Q → R → False'},'R → False',
        A(['either','u','v'],'h'),{context:'(P Q R : Prop)',intro:'回到证明端口。构造一条在两种可能下都能工作的推理。'}))
  ],
  4:[
    lesson('ranges','一个条件能管多少对象','explore','s : Bool → Prop',
      '一个谓词接收对象，返回命题。这里对象只有两个。全称量化要求两个都满足，存在量化只需找到一个。观察表中，s 的两位数字依次表示它对假、真的判断。',
      task('给定谓词 s，写出命题“假、真这两个布尔值中，恰好有一个满足 s”。',{s:S},{命题:P},
        [and(some('s'),not(each('s')))],rule(same(['not',['iff',at('s',false),at('s',true)]],'请分别检查没有值、只有一个值和两个值都满足 s 的情况。')),
        {unlock:['eqBit','someBit','eachBit'],hints:['先分别接出“至少一个”和“全部”，比较它们的真值。']})),
    '04-01','04-02','04-03','04-06','04-open','04-none',
    withText('04-carry',{
      1:{objective:'已知有对象满足 P，且所有满足 P 的对象都满足 Q。证明有对象满足 Q。',example:carryRule}
    },{formula:carryRule}),
    lesson('depend','同一把钥匙','master','∀x ∃y　与　∃y ∀x',
      '“每把锁都有钥匙”允许不同的锁用不同的钥匙。“有一把钥匙能开所有锁”要求用同一把钥匙。交换量词的顺序可能改变命题的真假。',
      task('两把锁和两把钥匙都用假、真编号。构造开锁关系 R，让每把锁都有钥匙能开，却没有一把钥匙能开两把锁。',{},
        {关系:R},[x=>y=>eq(x,y)],
        rule(...boolPairs()),{kind:'definition',intro:'R 先接收锁的编号，再接收钥匙的编号。输出的命题表示这把钥匙能打开这把锁。四种配对都会检查。'}),
      prove('已知存在同一个 y，使每个 x 都满足 R(x, y)。证明对每个 x，都能找到满足 R(x, y) 的 y。',
        {h:'∃ y : B, ∀ x : A, R x y'},'∀ x : A, ∃ y : B, R x y',
        x=>['unpack','h',y=>f=>['witness',y,A(f,x)]],
        {context:'(A B : Type) (R : A → B → Prop)',intro:'对象换成任意类型后，不再能列出所有配对。用给定的存在证明来完成一般推理。'}))
  ],
  5:[
    withText('05-refl',{2:{intro:'自反性可以证明任意项与自身相等。手里只有命题 P，还不知道它是真是假。要证明 P = P，需要先证明 P 吗？'}}),
    '05-subst','05-symm','05-trans','04-04','05-congr','05-chain','05-def','05-places','05-counter',
    lesson('collapse','相同的读数','explore','x = y → f x = f y',
      '相等的输入有相等的输出。把箭头倒过来，就是说输出相等的两个输入一定相等。试着让这个反向命题失效。',
      task('构造一个布尔函数 f 和两个不同的布尔输入，使它们经 f 得到相同的输出。',{},
        {读数:F,甲:B,乙:B},[x=>falseB,falseB,trueB],
        rule(claim(['≠','$1','$2'],'两个输入必须不同。'),same(at('$0','$1'),'两个读数仍然不同。',at('$0','$2'))),
        {hints:['哪个函数完全不保留输入信息？'],outro:'函数保等不需要额外条件。想从输出倒推输入，需要单射性或其他依据。'})),
    lesson('retract','原路取回','master','g ∘ f = id',
      '左逆能把输出恢复成输入，因此有左逆的函数不可能把不同输入合在一起。',
      prove('f 把 x 和 y 送到同一点。已知对任意输入，先做 f 再做 g 都能回到原值。证明 x 和 y 相等。',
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
    '08-conflict',
    withText('08-branch',{
      branches:{objective:'已知 P ∨ Q、¬¬P 和 Q → ¬P。证明 P。',intro:'P 和 Q 至少有一个成立。结合另外两个条件，哪一种可能会引出矛盾？'}
    },{definition:'由 P ∨ Q 可以分类讨论。Q 会推出 ¬P，与 ¬¬P 矛盾。两个分支都能得到 P。'}),
    '08-em','08-dne',
    withText('08-refute',{
      1:{objective:'已知 ¬P 能推出 Q，且 ¬Q 成立。用反证法证明 P。',outro:'在给定的前提下，假设 ¬P 会导致矛盾。于是得到 ¬¬P，再用经典逻辑推出 P。'}
    },{definition:'已知 ¬P → Q 和 ¬Q。假设 ¬P 会导出矛盾，所以 ¬¬P 成立。可以用排中律分情况，也可以用双重否定律推出 P。'}),
    '08-deny','08-equivalence','08-morgan',
    lesson('logic-boundary','哪些分支真的可能','master','¬(P ∧ Q)　与　¬P ∧ ¬Q',
      '否定一组同时成立的条件，只需其中至少一个失败。要从一个双重否定得到原命题，可以使用经典推理。',
      task('让 P、Q 恰有一个成立。若 a 为真，P 要和 b 同真同假。若 a 为假，Q 要和 b 同真同假。',{a:P,b:P},
        {P:P,Q:P},complementary(),rule(
          claim(['not',['and','$0','$1']],'两个命题同时为真。'),claim(['or','$0','$1'],'两个命题同时为假。'),
          claim(['imp','a',['iff','$0','b']],'a 成立时，P 与 b 的真假应当一致。'),
          claim(['imp',['not','a'],['iff','$1','b']],'a 不成立时，Q 与 b 的真假应当一致。')),
        {intro:'要反驳“不能同时成立就表示两者都不成立”，构造一对随输入变化的命题，让每个输入都成为反例。'}),
      prove('已知一条规则，只要能证明“若 P 则 Q”，就能得到 P 的证明。请证明 P。',{k:'(P → Q) → P'},'P',
        ['dne',np=>A(np,A('k',p=>['absurd',A(np,p)]))],
        {context:'(P Q : Prop)',intro:'可以使用已经掌握的经典原则。现在没有现成的 P 或 Q。'}))
  ],
  7:[
    '09-member',
    withText('09-meet',{
      warmup:{outro:'按并集的定义，x ∈ S ∪ T 表示 S x ∨ T x。接下来要判断两个交集取并集后，是否仍是 S 的子集。'},
      distribute:{objective:'证明 (S ∩ T) ∪ (U ∩ S) 是 S 的子集。'}
    }),
    lesson('outside','只保留一侧','build','A ∖ B',
      '集合用成员谓词表示。把一个元素接给集合，得到它属于该集合的命题。观察中 10 表示只含布尔假，01 表示只含布尔真。',
      make('setDiff','定义集合差，返回恰好属于 a 而不属于 b 的元素判定函数。',x=>and(A('a',x),not(A('b',x))),
        {hints:['先向目标接入抽象，拿到任意元素。','两份成员判断都要使用同一个元素。']})),
    lesson('included','包含检查器','build','A ⊆ B',
      '集合包含允许两边相等，空集包含在任何集合中。找出所有可能漏掉的成员，或者把同一个要求施加到每个元素上。',
      make('subsetB','判断 a 是否为 b 的子集。a 的每个成员都属于 b 时命题为真，否则为假。',each(x=>imp(A('a',x),A('b',x))),
        {alternate:[not(some(['setDiff','a','b']))],outro:'A ⊆ B 等价于 A ∖ B 没有成员。不同定义可以给出同一个判断。'})),
    lesson('image','从终点看起点','explore','f(A) ⊆ B',
      '集合是一个能判断成员资格的函数。一个人只能分到一间房，但多人可以分到同一间。检查时只考虑 a 中的出发者，名单也可能为空。',
      task('集合 a 记录出发者，集合 b 记录开放的房间，f 给每人分配房间。判断 a 中每个人分到的房间是否都开放。',
        {a:S,b:S,f:F},{可行:P},[['subsetB','a',x=>A('b',A('f',x))]],
        rule(same(['and',...[false,true].map(x=>['imp',at('a',x),at('b',at('f',x))])],'检查没有出发者，以及多个人去同一间房的情况。')),
        {hints:['先构造一个接收出发者、判断目的地是否开放的函数。'],outro:'从终点条件得到的出发者集合叫作逆像。原问题等价于 a 包含在 b 的逆像中。'}),
      task('f 给每位出发者分配房间。给定出发者集合 s，接出他们被分到的所有房间组成的集合。',{s:S,f:F},{像:S},
        [y=>some(x=>and(A('s',x),eq(A('f',x),y)))],
        over({s:S,f:F,y:B},same(['or',...[false,true].map(x=>['and',at('s',x),['=',at('f',x),'y']])],
          '只要有一个出发者去那里，就该收下这个目标。',at('$0','y'))),
        {kind:'definition',intro:'这次没有预先指定开放的房间。目标接收一个函数，给它任意房间，它就判断是否有人从 s 来到这里。',hints:['给定房间后，需要存在还是任意一位出发者？']})),
    withText('06-inj',{
      onto:{outro:'满射保证每个目标至少有一个原像，单射保证至多有一个。两者同时成立时，每个目标恰好有一个原像，这就叫双射。'},
      cancel:{objective:'先做 f，再做 g。若复合函数 g ∘ f 是单射，证明 f 也是单射。'}
    }),
    '09-relation','09-quot','09-distinguish','09-final',
    lesson('fibres','只看能区分的部分','master','x ∼ y　当且仅当　f x = f y',
      '逆像能把目标集合拉回到出发集合。按函数值分组时，一个判定能在组上定义，恰好要求它不区分同组代表。',
      task('构造一个输入集合。当且仅当 f(x) 属于 s、t 中恰好一个集合时，收下输入 x。',
        {f:F,s:S,t:S},{集合:S},[x=>{const y=A('f',x);return or(A(['setDiff','s','t'],y),A(['setDiff','t','s'],y))}],
        over({f:F,s:S,t:S,x:B},same(['not',['iff',at('s',at('f','x')),at('t',at('f','x'))]],'检查重叠部分及 f 对输入的影响。',at('$0','x'))),
        {kind:'definition',intro:boolean+' 两个集合也按相同顺序标记成员。'}),
      task('按 f 的输出给输入分组。构造命题，判断能否只看组名就准确判定每个输入是否属于 s。',{f:F,s:S},
        {可识别:P},[each(x=>each(y=>imp(eq(A('f',x),A('f',y)),['pIff',A('s',x),A('s',y)])))],
        rule(same(['imp',['=',at('f',false),at('f',true)],['iff',at('s',false),at('s',true)]],'检查两个被合并的元素。')),
        {intro:'如果两个元素被分到同一组，判定时只能看见组名。请交出对任意 f 和 s 都有效的判断。'}),
      task('f 给每人分配一间房，s 是获准者集合。接出房内所有人都获准的房间集合，空房也要算入。',{f:F,s:S},
        {开放:S},[y=>each(x=>imp(eq(A('f',x),y),A('s',x)))],
        over({f:F,s:S,y:B},same(['and',...[false,true].map(x=>['imp',['=',at('f',x),'y'],at('s',x)])],
          '检查空房间，也检查同一房间有两名成员的情况。',at('$0','y'))),
        {kind:'definition',alternate:[y=>not(some(x=>and(eq(A('f',x),y),not(A('s',x)))))],
          intro:'两人可能分到同一间房，也可能各占一间。f 的输入是人，输出是房间。你要交出的函数以房间为输入。'}))
  ],
  8:[
    '07-option','07-fare','07-select',
    withText('07-and',{1:{objective:'定义布尔与。两个输入都是 true 时返回 true，其他情况返回 false。'}}),
    withText('07-or',{1:{objective:'定义布尔或。至少一个输入为 true 时返回 true，两个输入都为 false 时返回 false。'}}),
    lesson('switch-proof','分类之前，先给出性质','build','P(false) 与 P(true)',
      '布尔分类接收任意一个性质 P。把布尔值送进自己做的运算，再用「布尔相等」写出一个命题。用函数抽象封装后，把整个性质交给分类规则，两个分支就由你的定义决定。',
      task('先构造一个性质。它恰好在布尔输入 b 和参数 a 不同时成立。',{a:B},{性质:S},
        [b=>not(eq(b,'a'))],over({a:B,b:B},same(['≠','a','b'],'请同时检查两种相同和两种不同的情况。',at('$0','b'))),
        {kind:'definition',intro:'a 是已给定的开关。请交出关于另一个开关 b 的性质，供两个可能的 b 共用。',hints:['交出一个函数。输入是布尔值，返回的是命题。']}),
      prove('证明任意布尔值取反两次后不变。请自己构造分类时要检查的性质。',{
        cases:constant('∀ P : Bool → Prop, P false → P true → ∀ b : Bool, P b','Q.byBool','按布尔值分类'),
        lo:constant('Bool.not false = true','q_07_select_1_0_0_law2','假值分支'),
        hi:constant('Bool.not true = false','q_07_select_1_0_0_law1','真值分支')},
        '∀ b : Bool, Bool.not (Bool.not b) = b',
        A('cases',b=>eq(['flip',['flip',b]],b),['subst',rev('lo'),'hi'],['subst',rev('hi'),'lo']),
        {creates:'flipTwice',hints:['先把分类规则接到函数应用。参数端要接入一条从开关到命题的函数。','两份证据来自先前定义的计算规律。留意每条等式的方向。'],
          outro:'两支的目标来自你自己定义的 P。假、真覆盖了所有布尔值，所以现在可以对任意开关使用这条定理。'})),
    withText('07-toggle',{1:{objective:'至少一方要求加急就收 7 元，双方都不加急就收 2 元。用同一条线路处理四种情况。'}}),
    lesson('different','一边开，另一边关','build','Bool × Bool → Bool',
      '用已经做出的布尔工具组合一个新函数。真值表会穷举四种情况。注意分清命题和开关。',
      make('xor','定义异或。两个开关中恰好一个打开时输出真，其余情况输出假。',['boolAnd',['boolOr','a','b'],['flip',['boolAnd','a','b']]],
        {alternate:[A(['choose','b',['flip','b']],'a')],hints:['先排除同时打开的情况。']})),
    lesson('carry','加一位，留一位','explore','0、1、2、3',
      '三盏灯分别代表 a、b、c。灯亮记 1，灯灭记 0。二进制逢二进一，本位和进位都只能是 0 或 1。把不同输出接到「观察」，同一个判断可以供两条线路共用。',
      task('做一位二进制加法。把 a、b 和低位传来的进位 c 相加，交出本位的结果和传给高位的进位。真表示 1，假表示 0。',{a:B,b:B,c:B},
        {本位:B,向高位进位:B},fullAdder(),
        rule(same(['not',['iff','a',['not',['iff','b','c']]]],'检查本位能留下多少。'),
          same(['or',['and','a','b'],['and','c',['or','a','b']]],'两盏或三盏灯亮时都要进位。','$1')),
        {hints:['尝试先合并前两盏灯。','每满两份向高位进一，本位只取决于总数的奇偶。'],
          outro:'两个输入做异或给出相加后留在本位的数。算上 c，三个输入中至少两个为 1 时才向高位进一。把进位送到高一位的同一套线路，就能继续相加。'})),
    '07-rec','07-induct',
    withText('07-invariant',{
      1:{objective:'已知 P 在零处成立，Q 在每一步都成立。利用推进规则，证明所有自然数都满足 P。',example:invariantStep,
        intro:'P 是要一直保持的性质，Q 是推进时需要的辅助条件。推进规则对每个 n 都适用，两个前提的顺序以规则上的箭头为准。'}
    },{formula:invariantStep}),
    lesson('principle','把性质也当作输入','build','P : ℕ → Prop',
      '从前把归纳接到目标，目标替我们确定了性质。有时最终只想要某个位置的一份证据，这时要自己决定沿途保留什么。把归纳封装成先接收一个性质的工具。',
      prove('让 P、起点证据、推进方法都成为输入，输出对所有位置的证明。',{},
        '∀ P : Nat → Prop, P 0 → (∀ n : Nat, P n → P (Nat.succ n)) → ∀ n : Nat, P n',
        p=>z=>step=>['induction',z,step],
        {creates:'inductWith',hints:['先把任意性质、起点证明和推进规则逐层引入。最后一个全称目标让普通归纳来处理。'],
          outro:'「指定归纳性质」接收的是整条通用定理的参数。用函数应用依次传入性质、起点和推进规则，最后再选择位置。'})),
    lesson('memory','翻转的记忆','master','状态随每一步更新',
      '递归把上一步的结果交给下一步。归纳则要把上一步的证据推进到下一步。追踪不止一个性质，能让交替更新成为可能。',
      task('构造一个接收自然数 n 的函数。开关起初为真，每走一步就翻转一次。返回走完 n 步后的开关状态。',{}, {计数器:'Nat → Bool'},
        [['iterate',trueB,x=>['flip',x]]],{recurrence:{type:B,base:true,step:['not','r']}},
        {creates:'evenB',kind:'definition',intro:'交出可递归执行的整台计数器。初始状态和每一步都要成立。',alternate:[['recur',trueB,i=>x=>['flip',x]]]}),
      prove('两条规律交替推进。对任意给定的 m、n，证明 p 在 m 处成立，且 q 在 n 处成立。',
        {p:'Nat → Prop',q:'Nat → Prop',m:N,n:N,a:'p 0',b:'q 0',
          f:'∀ i : Nat, p i → q (Nat.succ i)',g:'∀ i : Nat, q i → p (Nat.succ i)'},
        'p m ∧ q n',twoTracks(),
        {intro:'计数器换成证据。两个位置可以相同，也可以不同。请自己决定归纳时要维持的性质。',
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
