import {A,at,B,F,N,I,P,R,S,task,lesson,revisit,withText,prove,make,same,over,rule,claim,constant} from './author.mjs'

const not=a=>['pNot',a],and=(a,b)=>['pAnd',a,b],or=(a,b)=>['pOr',a,b],imp=(a,b)=>['pIf',a,b]
const iff=(a,b)=>'('+a+' → '+b+') ∧ ('+b+' → '+a+')'
const eq=(a,b)=>['eqBit',a,b],some=f=>['someBit',f],each=f=>['eachBit',f]
const tuple=(a,b)=>['pair',a,b],left=a=>['left',a],right=a=>['right',a]
const refl=a=>['refl',a],rev=a=>['symm',a],then=(a,b)=>['trans',a,b]
const trueB=['high'],falseB=['low'],bottom=['pFalse']
const counter=(test,msg)=>claim(test,msg)
const boolean='Bool 只有假和真两种输入。案例表里的 0 和 1 分别表示假和真。函数 10 表示假变真、真变假，00 则总是返回假。'
const onlyClaim=(test,msg)=>claim(['iff',test,true],msg)

function complementary(){
  const value=['pIff','a','b']
  return [value,not(value)]
}

function paymentProof(){
  const confirmed=A('f','h')
  return [confirmed,A('g',confirmed)]
}

const carryRule='(∃ x, P x) → (∀ x, P x → Q x) → ∃ x, Q x'
const invariantStep='Q n → P n → P (n+1)'

export const foundations={
  1:[
    withText('01-01',{1:{hints:[
      '依次点两个圆形端口，或从一个端口拖到另一个端口。',
      '已经接好的线读作“这个数是一个自然数”。试着把其他线也读成一句话。',
      '在 true 和 Bool 之间，哪一个表示一次判断的结果，哪一个是所有这类结果的类型？'
    ]}}),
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
    withText('01-04',{2:{intro:'P 和 Q 代表两句话。P → Q 读作“如果 P 成立，那么 Q 成立”，叫作蕴含。它的证明就像一个函数，接收 P 的证明，返回 Q 的证明。试试刚才的「函数应用」。'}}),
    '01-05','02-06','02-01',
    withText('02-nested',{1:{intro:'证明 P → Q 时，可以暂时假设 P 成立，再证明 Q。「函数抽象」给出的临时输入就是这份假设，只能在它的函数体里使用。如果结论仍是一个蕴含，就再引入一层假设。'}}),
    '02-pass-id','02-05','02-03',
    lesson('watch','看见函数的行为','explore','f : Bool → Bool',
      boolean+' 试着比较两次应用的结果。',
      task('从开关 x 出发，连续应用同一个函数 f 两次。把第二次的结果接到目标。',{x:B,f:F},{两次:B},
        [A('f',A('f','x'))],rule(same(at('f',at('f','x')),'要覆盖四种函数，包括取反。')),
        {unlock:['low','high'],start:[A('f',null)],
          hints:['一个函数输出可以分叉，反复接到函数应用的函数端。','第二次调用的输入应该来自哪里？'],
          outro:'取反两次回到原值。常值函数做两次，仍然只返回那个常值。试一试 00 和 11。'})),
    revisit('lab-watch','again-twice','只剩一次应用','f(f(x))',
      '还记得把同一个开关函数连续用两次吗？这次台面上只有一个应用元件，旁边多了你刚做好的复合元件。',
      task('保留两次操作的效果。只改接线，让四种函数在两个输入上都得到原来的读数。',{x:B,f:F},{两次:B},
        [A(['compose','f','f'],'x')],rule(same(at('f',at('f','x')),'试试取反，再试试常值函数。')),
        {start:[A(['compose',null,null],'x')],hints:['哪两个输入端都需要一个函数？','同一个输出可以接到两个端口。'],
          outro:'你把重复操作藏进了函数里。两种线路在八组输入上完全一致。'})),
    '02-two-modes',
    lesson('callbacks','夹在两次操作之间','master','(Bool → Bool) → (Bool → Bool)',
      '把函数当输入，可以改变一整套操作的执行顺序。不同顺序有时在某个输入上恰好相同，需要检查所有可能的行为。',
      task('交出一个函数。它先做 f，再做 g，最后再做一次 f。',{f:F,g:F},{变换:F},
        [['compose',['compose','f','g'],'f']],over({f:F,g:F,x:B},same(at('f',at('g',at('f','x'))),'请检查先后次序与最后一次操作。',at('$0','x'))),
        {kind:'definition',alternate:[x=>A('f',A('g',A('f',x)))],intro:boolean+' 这一次交付整台可重复使用的变换器。'}),
      task('构造一个接收布尔函数 h 的改造器。它返回的新函数无论输入是假还是真，都给出 h 作用于“真”的结果。',{},
        {改造器:'(Bool → Bool) → Bool → Bool'},[h=>['constant',A(h,trueB)]],
        over({h:F,x:B},same(at('h',true),'新变换必须保留 h，但忽略开关输入。',at('$0','h','x'))),
        {kind:'definition',intro:'你要交出整个改造器。它先接收函数 h，再接收一个开关值。'}))
  ],
  3:[
    lesson('claims','先写一句承诺','learn','a → b',
      '命题是一句可以判断真假的话。蕴含“若 a 则 b”只在 a 真、b 假时为假。在真值表里，a 为假时这条承诺没有被违反，不论 b 是真是假。',
      task('a 表示已付款，b 表示已发货。用给定的元件写出“如果已付款，就已发货”。这句话只在已付款却未发货时为假。',{a:P,b:P},{承诺:P},
        [imp('a','b')],rule(same(['imp','a','b'],'承诺管的是付款之后。没付款时，无论发不发货都没有违反这条承诺。')),
        {unlock:['pIf'],only:['pIf'],start:[imp(null,null)],
          introPages:[
            {icon:'prop',title:'一句话也能接线',formula:'a : Prop',caption:'a 代表“这笔订单已付款”',body:'能判断真假的陈述叫作命题。订单付了款，这句话就是真命题。没付款，它就是假命题。两种情况下，a 都是一个命题。把 a 接出去，传递的是这句话本身。'},
            {icon:'pIf',title:'把两句话连成一句',formula:'P → Q',caption:'若 P 成立，则 Q 成立',body:'“如果下雨，操场就关闭。”下雨却没关，承诺落空。没下雨时，操场开或关都不违约。这样的条件句叫作蕴含，前一句是前提，后一句是结论。'}
          ],
          intro:'卡片已放好，输出也已接到目标。第一个输入接前提，第二个接结论。每个案例代表一种订单状态。',
          hints:['想一想，没付款却发货，违反了哪一个方向的承诺？'],
          outro:'把前提和结论调换，承诺就变了。已付款却未发货使原句为假，未付款却发货会使反过来的句子为假。'})),
    lesson('apply-evidence','从函数应用到推理','learn','h : P　　f : P → Q　　f h : Q',
      '给函数一个输入，得到它的输出。同样，把 P 的证明交给 P → Q 的证明，就得到 Q 的证明。只写出 P → Q 这句话，还不能用它推理。',
      task('P 表示已付款，Q 表示已确认，R 表示可发货。已知 P、P → Q 和 Q → R。分别证明 Q 和 R。',
        {h:'P',f:'P → Q',g:'Q → R'},{确认:'Q',可发货:'R'},paymentProof(),null,
        {context:'(P Q R : Prop)',hideTerms:true,
          introPages:[{icon:'app',title:'从值换成证据',formula:'f : A → B　　x : A',caption:'函数应用给出 f x : B',body:'把类型 A、B 换成命题 P、Q。输入变成 P 的证据，输出变成 Q 的证据。这里的 f 是已经给出的推理规则，仍然可以用「函数应用」。'}],
          intro:'现在每根线传递一份证据。目标 Q 要求一份 Q 的证明。先看哪条规则能得到它，再想想这份证明还可以送到哪里。',
          hints:['同一个输出可以引出两根线。'],outro:'一份证据可以同时交给目标和另一条规则。这里用的是蕴含的证明，这一步叫作蕴含消去。'})),
    lesson('assume','从函数抽象到假设','learn','在假设 P 下证明 Q，就能证明 P → Q',
      '函数抽象让你用一个临时输入构造输出。证明蕴含时，这个临时输入就是对前提的假设。假设只能在函数体内使用，离开这里得到的是整条条件句。',
      prove('已知已付款 P。另有规则，只要有地址 Q 和付款证明 P 就能发货 R。证明有地址就能发货。',{h:'P',f:'Q → P → R'},'Q → R',
        q=>A('f',q,'h'),{context:'(P Q R : Prop)',start:[q=>null],
          introPages:[{icon:'bind',title:'假设从哪里来',formula:'P → Q',caption:'假设 P 成立，在这个前提下证明 Q',body:'定义函数时，「函数抽象」会给出一个临时输入。证明蕴含时，这个输入就是前提的证明。它只在函数体里有效。把结论的证明接回去，输出就是整条蕴含的证明。'}],
          intro:'这里 Q → P → R 读作先接收 Q，再接收 P，最后得到 R。画布上已经有一份临时假设。分清哪份证据是已知的，哪份只在假设内有效。',
          hints:['先看已知规则接收第一个参数后还需要什么。'],outro:'即使还没有地址，也能证明“有地址就能发货”。临时假设留在抽象内部，整条规则可以带出去。'})),
    lesson('fixed-truth','总是真和总是假','build','⊤　与　⊥',
      '“灯亮着”有时真、有时假。恒真命题 ⊤ 无论如何都成立，恒假命题 ⊥ 无论如何都不成立。不同写法可以有相同的真值。',
      task('b 表示灯亮着。用给定的元件构造一个无论灯亮不亮都成立的条件句，再构造一个永远不成立的命题。',{b:P},{恒真:P,恒假:P},
        [imp('b','b'),['pFalse']],rule(same(['imp','b','b'],'灯亮和灯灭时，第一句话都要成立。'),claim(['not','$1'],'第二句话在两种情况下都应为假。')),
        {unlock:['pFalse'],only:['pIf','pFalse'],alternate:[imp(['pFalse'],'b'),['pFalse']],
          introPages:[{icon:'pFalse',title:'这次为假，还是永远为假',formula:'⊤　　⊥',caption:'恒真命题与恒假命题',body:'灯灭时，“灯亮着”是假命题，但开灯后它就变成真命题。⊤ 表示无论如何都成立的命题，⊥ 表示永远不成立的命题。它们都是命题，和布尔开关的值类型不同。'}],
          intro:'从托盘取用命题卡。「假命题」没有输入口，直接给出 ⊥。想想怎样让一条蕴含绝不出现前提真、结论假的情况。',
          hints:['同一句话可不可以在一条承诺里出现两次？'],outro:'“灯亮就灯亮”在两种情况下都为真。接下来，把永远成立的命题做成一张不需要输入的卡。'}),
      make('pTrue','用给定的元件构造一个没有输入、永远成立的命题 ⊤。',imp(bottom,bottom),
        {only:['pFalse','pIf'],intro:'想象今天没有订单，连表示订单状态的命题也没有。只靠手里的常量，怎样造出一句绝不可能违背的承诺？同一输出可以分线。',
          hints:['条件句在什么情况下才会为假？'],outro:'⊥ → ⊥ 的前提永远不成立，所以整个条件句永远成立。今后「永真命题」直接给出 ⊤。它和布尔值 𝟙 属于不同类型。'})),
    lesson('denial','把假放在结论端','build','¬b　就是　b → ⊥',
      '若 b 为真，b → ⊥ 的前提真、结论假，整句为假。若 b 为假，整句为真。所以 b → ⊥ 恰好表达“非 b”，写作 ¬b。',
      make('pNot','用给定的元件定义否定。对任意命题 a，输出在 a 为真时为假，在 a 为假时为真。',imp('a',['pFalse']),
        {only:['pIf','pFalse'],
          introPages:[{icon:'pFalse',title:'“没有发货”怎么写',formula:'¬b　≡　b → ⊥',caption:'b 表示“已发货”',body:'假如发了货，就会推出不可能成立的事。发货时，这句话为假。没发货时，这句话为真。所以“b 蕴含假”就是“非 b”。'}],
          intro:'现在把这个规律做成一个能反复使用的元件。对照两个案例，看看把恒假放在前提和结论时，结果有什么区别。',
          hints:['哪一种放法会让整个条件句总为真？'],outro:'以后可以直接调用你做出的「否定」。在证明里，证明 ¬P 就是从假设 P 推出矛盾。'})),
    lesson('deny-proof','从假设走到矛盾','build','¬P ≡ P → ⊥',
      '写出否定时，⊥ 是命题。证明否定时，要在局部假设下实际推出 ⊥。假命题卡本身给不出这份证明。',
      prove('已知 Q 不成立，又知道 P 成立就能推出 Q。证明 P 不成立。',{nq:'Q → False',f:'P → Q'},'P → False',
        ['compose','f','nq'],{context:'(P Q : Prop)',alternate:[p=>A('nq',A('f',p))],
          hints:['把目标读成一条蕴含。假设 P 成立后，哪两份证据会冲突？','把 ¬Q 读成 Q → ⊥。哪两条规则可以复合？'],
          outro:'从 P 出发，经 Q 推出矛盾，就证明了 ¬P。现在把你用过的两个条件也变成输入。'}),
      prove('制作逆否推理。交出一条规则，依次接收 P → Q 和 ¬Q 的证明，返回 ¬P 的证明。',{},
        '(P → Q) → (Q → False) → P → False',f=>nq=>['compose',f,nq],
        {context:'(P Q : Prop)',creates:'contra',
          intro:'上一题的两个条件现在都要由使用规则的人提供。每个条件都是一条蕴含，先把它们各自看作一个完整的输入。',
          hints:['把第一个输入 P → Q 当作一个假设。目标还需要接收哪一份证明？','得到两个假设之后，回想上一题怎样从 P 走到矛盾。'],
          outro:'你把一次推导做成了通用规则。以后从 P → Q 和 ¬Q 推出 ¬P 时，可以直接用「逆否推理」。'})),
    lesson('broken-promise','承诺何时落空','master','¬(P → Q)　与　¬Q',
      '否定整句承诺和否定它的结论意义不同。如果结论成立，那么无论前提怎样，都能证明这条承诺。由此可知，承诺不成立时，结论一定不成立。',
      task('a 表示已预约，b 表示已留座。接出报警条件，恰好在“预约就会留座”这条承诺落空时成立。',{a:P,b:P},{报警:P},
        [not(imp('a','b'))],rule(same(['not',['imp','a','b']],'要区分没有预约和预约后没留座。')),
        {intro:'四种预约和留座情况共用同一条报警线路。'}),
      prove('已知“若 P 则 Q”这整句话不成立。证明 Q 不成立。',{bad:'(P → Q) → False'},'Q → False',
        q=>A('bad',['constant',q]),{context:'(P Q : Prop)',intro:'现在 P、Q 代表任意命题。手里没有 P 的证明，只有对整条条件句的否定。'}))
  ],
  4:[
    lesson('both','合取要同时满足','learn','a ∧ b',
      '合取读作“并且”。只有两句话都真，合取才为真。把两句话写成一句更强的要求，和为这项要求提供证据，是两件不同的事。',
      task('a 表示身份检查通过，b 表示资格检查通过。写出报名条件，两项检查都通过才允许报名，其他情况都不允许。',{a:P,b:P},{报名:P},
        [and('a','b')],rule(same(['and','a','b'],'只通过一项还不能报名。')),
        {unlock:['pAnd'],start:[and(null,null)],
          introPages:[{icon:'pAnd',title:'两项都要满足',formula:'a ∧ b',caption:'读作“a 并且 b”，叫作合取',body:'“有票并且带了证件”要求两项都成立。只有票或只有证件都不够。只要有一项为假，整句就为假。'}],
          intro:'「写合取」接收两个命题，输出它们的合取。对比只通过一项和两项都通过时的结果。',
          hints:['检查两项中是不是有一项没有影响输出。'],outro:'有一项为假，整句就为假。下面换成证明题，看看这两个要求各需要什么证据。'})),
    withText('03-01',{1:{intro:'现在要证明 P ∧ Q。给定的是 P 和 Q 的证明。用「合并条件」把两份证据放在一起，留意目标中左右两项的顺序。'}}),
    '03-elim','04-03-reverse','03-project','03-02','03-03',
    revisit('lab-claims','again-promise','不写箭头的承诺','a → b',
      '回到付款和发货的约定。原来的蕴含元件被取下了，真值表必须保持不变。',
      task('用给定的元件重写“如果已付款 a，就已发货 b”。',{a:P,b:P},{承诺:P},
        [or(not('a'),'b')],rule(same(['imp','a','b'],'只有付了款却没发货，才违反承诺。')),
        {only:['pNot','pOr'],hints:['没有付款时，哪一项要保证整个条件成立？'],
          outro:'在这张二值真值表里，未付款或已发货，与原来的承诺逐行相同。'})),
    lesson('either','析取允许同时成立','learn','a ∨ b　与　a ∧ b',
      '析取读作“或者”。至少一项成立，析取就成立，两项同时成立也算。只通过一项时，析取和合取的真假不同。',
      task('a、b 表示两盏灯各自亮着。写出两种条件，一种要求至少亮一盏，另一种要求两盏都亮。',{a:P,b:P},{至少一盏:P,两盏都亮:P},
        [or('a','b'),and('a','b')],rule(same(['or','a','b'],'两盏同时亮也符合“至少一盏”。'),same(['and','a','b'],'第二项要求两盏都亮。','$1')),
        {unlock:['pOr'],
          introPages:[{icon:'pOr',title:'两项都成立也算吗',formula:'a ∨ b',caption:'读作“a 或者 b”，叫作析取',body:'“有学生证或借书证就能进馆。”带了其中任意一张就够了，两张都带当然也能进。只有两张都没带时，这个条件才为假。'}],
          intro:'「写析取」表示至少有一项成立。每盏灯的状态都可以分线送给两张卡。哪些案例中两个结果不同？',
          hints:['当只有第一盏亮时，两个条件应该分别是什么结果？'],outro:'两盏都亮时两列都为真。只亮一盏时，析取为真，合取为假。两盏都灭时两列都为假。'})),
    withText('03-04',{1:{intro:'证明 P ∨ Q 时，能证明其中一边就够了。你要把手里这份证据放到正确的分支，另一边不需要证明。'}}),
    '03-06',
    withText('03-cases',{1:{intro:'只知道 P、Q 至少一个成立，却不知道是哪一个。「分类讨论」接收两条规则，一条处理 P，一条处理 Q。它们必须得到同一个结论，才能保证无论哪一边成立都能推出它。'}}),
    lesson('access','谁能开门','explore','复合条件',
      '把几个条件组合时，要想清楚每一条限制管的是哪一部分。可以把一张命题卡的输出继续接到另一张的输入。',
      task('写出开门条件。管理员在场（c），且刷卡（a）和密码（b）至少有一项验证通过时开门，其他情况不开门。',{a:P,b:P,c:P},{开门:P},
        [and(or('a','b'),'c')],rule(same(['and',['or','a','b'],'c'],'请同时检查管理员是否在场，以及通过验证的方式有几种。')),
        {intro:'两种验证可以同时通过。管理员不在时，两种验证即使都通过也不能开门。',hints:['如果只刷卡通过，管理员却不在，门应该打开吗？']}),
      task('规则改了。刷卡通过（a）就能开门。密码正确（b）时还须管理员在场（c）才能用密码开门。接出新的开门条件。',{a:P,b:P,c:P},{开门:P},
        [or('a',and('b','c'))],rule(same(['or','a',['and','b','c']],'管理员不在时，刷卡这条路仍然有效。')),
        {intro:'同样三个输入，管理员的限制范围变了。你能找出一组输入，让两条规则的结果不同吗？',outro:'刷卡通过而管理员不在时，旧规则不开门，新规则开门。组合的顺序改变了限制适用的范围。'})),
    withText('03-false',{
      1:{intro:'「永真命题」写出 ⊤，而目标 P ∧ ⊤ 要求两份证明。「恒真证明」给出 ⊤ 的标准证明，不需要任何前提。',objective:'已知 P 成立，证明 P 与恒真命题 ⊤ 同时成立。',outro:'已知的 P 和恒真命题的标准证明合在一起，证明了 P ∧ ⊤。接下来看看把恒假命题当作假设会怎样。',
        hints:['右边缺的是命题本身，还是它的证明？','从托盘取出「恒真证明」。用「合并条件」时注意两份证明的顺序。']},
      2:{intro:'⊥ 没有构造器。从矛盾可以推出任意命题，这条规则叫作爆炸原理。',example:'⊥ → P',objective:'证明条件句“如果 ⊥ 成立，就能推出 P”。'}
    }),
    withText('03-neg',{1:{objective:'已知 P 与它的否定同时成立，推出矛盾 ⊥。',intro:'上一章的否定在证明里就是通向矛盾的函数。现在从同一个合取里找出互相冲突的信息。'}}),
    lesson('negative-chain','逆向的否定','explore','(P → Q) → (¬Q → ¬P)',
      '逆否推理把结论的否定传回前提。判断能排除什么，先弄清楚哪些条件足以推出被否定的那句话。',
      prove('已知 P 推出 Q，Q 推出 R，而 R 不成立。证明 P 不成立。',
        {f:'P → Q',g:'Q → R',nr:'R → False'},'P → False',
        ['contra',['compose','f','g'],'nr'],{context:'(P Q R : Prop)',
          alternate:[['contra','f',['contra','g','nr']]],
          hints:['从 P 出发，两步以后能到哪里？','可以先复合正向的两条规则，也可以把否定逐步传回去。']}),
      prove('P 能分别推出 Q 和 R。已知 R 和 Q 不能同时成立，证明 P 不成立。',
        {f:'P → Q',g:'P → R',h:'R ∧ Q → False'},'P → False',
        ['contra',p=>tuple(A('g',p),A('f',p)),'h'],{context:'(P Q R : Prop)',
          alternate:[p=>A('h',tuple(A('g',p),A('f',p)))],
          intro:'“不能同时成立”并没有指明哪一个不成立。这一次，逆否推理里的结论本身是一个合取。',
          hints:['要利用 ¬(R ∧ Q)，先想想 P 能否推出整个 R ∧ Q。'],
          outro:'两条规则可以共享同一份假设。把两个结论合在一起，就能用逆否推理排除这个共同的前提。'})),
    lesson('iff-directions','看懂双向箭头','build','P ↔ Q ≡ (P → Q) ∧ (Q → P)',
      '两个命题等价，表示由其中任意一个都能推出另一个。等价本身不保证其中任何一个为真。',
      prove('已知 P ↔ Q，又知道 Q 成立。请证明 P。',{h:iff('P','Q'),q:'Q'},'P',A(right('h'),'q'),
        {context:'(P Q : Prop)',
          introPages:[{icon:'pIff',title:'两条蕴含，一个简写',formula:'P ↔ Q ≡ (P → Q) ∧ (Q → P)',caption:'读作“P 当且仅当 Q”',
            body:'例如，整数是偶数，当且仅当它能被 2 整除。和把 P → ⊥ 简写成 ¬P 一样，我们把两个方向的蕴含合在一起，简写成 P ↔ Q。'}],
          intro:'点按 P ↔ Q 的端口可以查看展开式。把它当作合取来用，「取左」得到 P → Q，「取右」得到 Q → P。看清手里的证据，再选方向。',
          hints:['哪条规则能接收 Q 的证明？'],outro:'一条单向规则只能顺着用。等价还提供了反过来的那一条。'}),
      prove('已知 P ↔ Q 和 Q ↔ R。请证明 P ↔ R。',{h:iff('P','Q'),k:iff('Q','R')},iff('P','R'),
        tuple(['compose',left('h'),left('k')],['compose',right('k'),right('h')]),
        {context:'(P Q R : Prop)',creates:'iffChain',
          alternate:[tuple(p=>A(left('k'),A(left('h'),p)),r=>A(right('h'),A(right('k'),r)))],
          intro:'目标也用上了简写。证明 P ↔ R，需要同时给出 P → R 和 R → P 的证明。想一想，回来的时候要先用哪一条规则？',
          hints:['正向和反向都要经过 Q。两次经过 Q 时，第一步分别从哪里出发？'],
          outro:'从两个方向分别复合，就得到了「等价传递」。之后可以整张使用这条规则。'})),
    withText('03-iff',{1:{intro:'上一步已经证明 P → P ∧ P。现在要证明 (P ∧ P) ↔ P，刚才的结论对应哪一个方向？',objective:'证明 (P ∧ P) ↔ P。也就是说，把同一项要求写两次，条件仍然等价。'}}),
    lesson('equiv','两个条件说的是同一件事吗','build','a ↔ b',
      'a ↔ b 读作“a 当且仅当 b”，是 (a → b) ∧ (b → a) 的简写。例如“是 4 的倍数”能推出“是偶数”，反过来却不行，所以这两个条件不等价。',
      make('pIff','定义逻辑等价。两个命题恰好同真同假时成立。',and(imp('a','b'),imp('b','a')),
        {intro:'这次要写出等价命题。两个输入都是命题，输出也应当是命题。',alternate:[or(and('a','b'),and(not('a'),not('b')))],outro:'可以检查两边是否同真同假，也可以检查两个方向的蕴含。'})),
    '03-mirror','03-morgan',
    lesson('fault','换一种说法','master','蕴含、否定与析取',
      '蕴含的两个方向可能有不同的真值。在真值表里，若 a 为假就必须有 b 成立，恰好要求 a、b 至少一个成立。这说明只用蕴含与恒假也能表达析取。',
      task('构造命题 a、b，让“若 a 则 b”为真，而“若 b 则 a”为假。',{},
        {a:P,b:P},[['pFalse'],['pTrue']],
        rule(counter(['imp','$0','$1'],'“若 a 则 b”没有成立。'),counter(['not',['imp','$1','$0']],'反向也成立，尚未构成反例。')),
        {intro:'目标接收两个命题。可以使用前面做出的常量，也可以自己组合。',alternate:[['pFalse'],not(['pFalse'])]}),
      prove('已知 P 或 Q。两种情况下 R 都会导致矛盾，证明 R 不成立。',
        {h:'P ∨ Q',u:'P → R → False',v:'Q → R → False'},'R → False',
        A(['either','u','v'],'h'),{context:'(P Q R : Prop)',intro:'回到证明端口。构造一条在两种可能下都能工作的推理。'}),
      task('用给定的元件构造“或”。对任意命题 a、b，输出要和 a ∨ b 在四种情况下都同真同假。',{a:P,b:P},{至少一个:P},
        [imp(imp('a',['pFalse']),'b')],rule(same(['or','a','b'],'检查哪些情况应该使整句为假。')),
        {only:['pIf','pFalse'],alternate:[imp(imp('a','b'),'b')],
          intro:'可重复使用元件，也可以分线。本题比较四种输入下的真假，无须提交等价性的证明。'}),
      prove('已知 P ↔ Q 和 R ↔ Q，证明 P ↔ R。',{h:iff('P','Q'),k:iff('R','Q')},iff('P','R'),
        ['iffChain','h',['andSwap','k']],{context:'(P Q R : Prop)',
          intro:'两条等价式的右侧相同。证明中可以重新组织两个方向，但不能把某个命题当作已经成立。'}))
  ],
  5:[
    lesson('ranges','一个条件能管多少对象','explore','s : Bool → Prop',
      '一个谓词接收对象，返回命题。这里对象只有两个。全称量化要求两个都满足，存在量化只需找到一个。案例表中，s 的两位数字依次表示它对假、真的判断。',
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
  6:[
    withText('05-refl',{2:{intro:'自反性可以证明任意项与自身相等。手里只有命题 P，还不知道它是真是假。要证明 P = P，需要先证明 P 吗？'}}),
    '05-subst','05-symm','05-trans','04-04','05-congr','05-chain','05-def','05-places',
    withText('05-counter',{1:{intro:'托盘里的「真假有别」表达 true 和 false 不相等。它接收一份 true = false 的证明，推出矛盾 ⊥。'}}),
    revisit('05-trans','again-reading','从两头到同一个读数','a = b，c = b',
      '两条等式都指向 b。现在每个输入都要送进同一个函数，可以先连等式，也可以先比较读数。',
      prove('用给定的元件证明 f a = f c。',{h:'a = b',k:'c = b',f:'A → B'},'f a = f c',
        ['congr','f',then('h',rev('k'))],{context:'(A B : Type) (a b c : A)',only:['congr','trans','symm'],
          alternate:[then(['congr','f','h'],rev(['congr','f','k']))],
          hints:['两条已知等式都结束在 b，哪一条要调转方向？'],
          outro:'先连接等式再送进函数，或先求出两段读数的等式，两条路都能到达。'})),
    lesson('collapse','相同的读数','explore','x = y → f x = f y',
      '相等的输入有相等的输出。把箭头倒过来，就是说输出相等的两个输入一定相等。试着让这个反向命题失效。',
      task('构造一个布尔函数 f 和两个不同的布尔输入，使它们经 f 得到相同的输出。',{},
        {读数:F,甲:B,乙:B},[['constant',falseB],falseB,trueB],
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
  7:[
    '08-conflict',
    withText('08-branch',{
      branches:{objective:'已知 P ∨ Q、¬¬P 和 Q → ¬P。证明 P。',intro:'P 和 Q 至少有一个成立。结合另外两个条件，哪一种可能会引出矛盾？'}
    },{definition:'由 P ∨ Q 可以分类讨论。Q 会推出 ¬P，与 ¬¬P 矛盾。两个分支都能得到 P。'}),
    '08-em','08-dne',
    withText('08-refute',{
      1:{objective:'已知 ¬P 能推出 Q，且 ¬Q 成立。用反证法证明 P。',outro:'在给定的前提下，假设 ¬P 会导致矛盾。于是得到 ¬¬P，再用经典逻辑推出 P。',
        hints:['把 ¬P 整体看成一个条件，条件推出的结论却不成立。由此能得到什么？','试一试「逆否推理」。得出的命题有几层否定？']}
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
  8:[
    '09-member',
    withText('09-meet',{
      warmup:{outro:'按并集的定义，x ∈ S ∪ T 表示 S x ∨ T x。接下来要判断两个交集取并集后，是否仍是 S 的子集。'},
      distribute:{objective:'证明 (S ∩ T) ∪ (U ∩ S) 是 S 的子集。'}
    }),
    lesson('outside','只保留一侧','build','A ∖ B',
      '集合用成员谓词表示。把一个元素接给集合，得到它属于该集合的命题。案例中 10 表示只含布尔假，01 表示只含布尔真。',
      make('setDiff','定义集合差，返回恰好属于 a 而不属于 b 的元素判定函数。',x=>and(A('a',x),not(A('b',x))),
        {hints:['先向目标接入抽象，拿到任意元素。','两份成员判断都要使用同一个元素。']})),
    lesson('included','包含检查器','build','A ⊆ B',
      '集合包含允许两边相等，空集包含在任何集合中。找出所有可能漏掉的成员，或者把同一个要求施加到每个元素上。',
      make('subsetB','判断 a 是否为 b 的子集。a 的每个成员都属于 b 时命题为真，否则为假。',not(some(['setDiff','a','b'])),
        {alternate:[each(x=>imp(A('a',x),A('b',x)))],outro:'A ⊆ B 等价于 A ∖ B 没有成员。不同定义可以给出同一个判断。'})),
    lesson('image','从终点看起点','explore','f(A) ⊆ B',
      '集合是一个能判断成员资格的函数。一个人只能分到一间房，但多人可以分到同一间。检查时只考虑 a 中的出发者，名单也可能为空。',
      task('集合 a 记录出发者，集合 b 记录开放的房间，f 给每人分配房间。判断 a 中每个人分到的房间是否都开放。',
        {a:S,b:S,f:F},{可行:P},[['subsetB','a',['compose','f','b']]],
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
    '09-relation','09-quot','09-distinguish',
    withText('09-final',{1:{outro:'从任取对象、临时假设到函数保等，你已经能证明一条规则适用于整类对象。接下来先按布尔值分类，再学习自然数归纳。'}}),
    lesson('fibres','只看能区分的部分','master','x ∼ y　当且仅当　f x = f y',
      '逆像能把目标集合拉回到出发集合。按函数值分组时，一个判定能在组上定义，恰好要求它不区分同组代表。',
      task('构造一个输入集合。当且仅当 f(x) 属于 s、t 中恰好一个集合时，收下输入 x。',
        {f:F,s:S,t:S},{集合:S},[['compose','f',y=>not(['pIff',A('s',y),A('t',y)])]],
        over({f:F,s:S,t:S,x:B},same(['not',['iff',at('s',at('f','x')),at('t',at('f','x'))]],'检查重叠部分及 f 对输入的影响。',at('$0','x'))),
        {kind:'definition',intro:boolean+' 两个集合也按相同顺序标记成员。',
          alternate:[x=>{const y=A('f',x);return or(A(['setDiff','s','t'],y),A(['setDiff','t','s'],y))}]}),
      task('按 f 的输出给输入分组。构造命题，判断能否只看组名就准确判定每个输入是否属于 s。',{f:F,s:S},
        {可识别:P},[each(x=>each(y=>imp(eq(A('f',x),A('f',y)),['pIff',A('s',x),A('s',y)])))],
        rule(same(['imp',['=',at('f',false),at('f',true)],['iff',at('s',false),at('s',true)]],'检查两个被合并的元素。')),
        {intro:'如果两个元素被分到同一组，判定时只能看见组名。请交出对任意 f 和 s 都有效的判断。'}),
      task('f 给每人分配一间房，s 是获准者集合。接出房内所有人都获准的房间集合，空房也要算入。',{f:F,s:S},
        {开放:S},[y=>['subsetB',x=>eq(A('f',x),y),'s']],
        over({f:F,s:S,y:B},same(['and',...[false,true].map(x=>['imp',['=',at('f',x),'y'],at('s',x)])],
          '检查空房间，也检查同一房间有两名成员的情况。',at('$0','y'))),
        {kind:'definition',alternate:[y=>not(some(x=>and(eq(A('f',x),y),not(A('s',x)))))],
          intro:'两人可能分到同一间房，也可能各占一间。f 的输入是人，输出是房间。你要交出的函数以房间为输入。'}))
  ],
  9:[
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
      '三盏灯分别代表 a、b、c。灯亮记 1，灯灭记 0。二进制逢二进一，本位和进位都只能是 0 或 1。同一个判断可以供两条线路共用。',
      task('做一位二进制加法。把 a、b 和低位传来的进位 c 相加，交出本位的结果和传给高位的进位。真表示 1，假表示 0。',{a:B,b:B,c:B},
        {本位:B,向高位进位:B},fullAdder(),
        rule(same(['not',['iff','a',['not',['iff','b','c']]]],'检查本位能留下多少。'),
          same(['or',['and','a','b'],['and','c',['or','a','b']]],'两盏或三盏灯亮时都要进位。','$1')),
        {hints:['尝试先合并前两盏灯。','每满两份向高位进一，本位只取决于总数的奇偶。'],
          outro:'两个输入做异或给出相加后留在本位的数。算上 c，三个输入中至少两个为 1 时才向高位进一。把进位送到高一位的同一套线路，就能继续相加。'})),
    withText('07-rec',{iterate:{hints:['递推步骤额外收到一个步数。','如果每一步都要同样的更新函数，能让哪种函数忽略步数，始终交出 f？']}}),'07-induct',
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
    lesson('memory','翻转的记忆','build','even(0) = true　　even(n+1) = !even(n)',
      '零是偶数。每前进一步，奇偶性恰好翻转一次。只要记住上一格的状态，就能逐格算出结果。',
      task('构造一个接收自然数 n 的函数。开关起初为真，每走一步就翻转一次。返回走完 n 步后的开关状态。',{}, {计数器:'Nat → Bool'},
        [['iterate',trueB,x=>['flip',x]]],{recurrence:{type:B,base:true,step:['not','r']}},
        {creates:'evenB',kind:'definition',intro:'交出可递归执行的整台计数器。初始状态和每一步都要成立。',alternate:[['recur',trueB,i=>x=>['flip',x]]]})),
    lesson('mutual','交替推进的两条规律','master','∀ i, p i ∧ q i',
      '把两条性质合为一个归纳命题，每一步就能利用上一格的两份证据。最后在各自需要的位置取出结论。',
      prove('两条规律交替推进。对任意给定的 m、n，证明 p 在 m 处成立，且 q 在 n 处成立。',
        {p:'Nat → Prop',q:'Nat → Prop',m:N,n:N,a:'p 0',b:'q 0',
          f:'∀ i : Nat, p i → q (Nat.succ i)',g:'∀ i : Nat, q i → p (Nat.succ i)'},
        'p m ∧ q n',twoTracks(),
        {formerLevel:'lab-memory@2',intro:'两个位置可以相同，也可以不同。请自己决定归纳时要维持的性质。',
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
