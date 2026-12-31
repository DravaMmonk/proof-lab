// Teaching order is independent of the source bank (and its historical unlocks).
// Each main lesson introduces one concept. A side names the main lessons it
// extends. A follow-up also names the previous puzzle on its practice branch.
const main=(id,topic,...requires)=>({id,topic,requires})
const finale=(...args)=>({...main(...args),phase:'finale'})
const side=(id,...applies)=>({id,applies})
const follow=(id,after,...applies)=>({id,after,applies})

const introductory=[
  // 数学基础
  {title:'类型与项',steps:[
    main('01-01','项的类型'),
    main('01-02','类型宇宙','01-01'),
    main('01-03','命题作为证明的类型','01-01'),
    side('01-letters','01-01'),
    follow('lab-ledger','01-letters','01-01','01-03')
  ]},
  {title:'函数 I',steps:[
    main('01-04','函数应用','01-03'),
    main('02-01','函数抽象与局部输入','01-04'),
    side('02-nested','02-01'),
    follow('02-05','02-nested','01-04','02-01'),
    follow('02-06','lab-ledger','01-04')
  ]},
  {title:'函数 II',steps:[
    main('lab-watch','函数的输入输出行为','01-04'),
    main('02-03','函数复合','02-01','lab-watch'),
    follow('02-pass-id','02-05','01-04','02-01'),
    side('01-05','01-04','02-03'),
    follow('02-two-modes','02-pass-id','01-04','02-01'),
    follow('lab-callbacks','01-05','02-03','lab-watch'),
    follow('lab-again-twice','lab-callbacks','02-03')
  ]},
  {title:'命题逻辑 I',steps:[
    main('lab-claims','蕴含的真值','01-03'),
    main('lab-fixed-truth','真值常量','lab-claims'),
    main('lab-denial','否定的定义','lab-fixed-truth'),
    side('lab-apply-evidence','01-04','lab-claims'),
    follow('lab-assume','lab-apply-evidence','02-01','lab-claims'),
    follow('lab-deny-proof','lab-assume','lab-denial','02-03'),
    side('lab-broken-promise','lab-claims','lab-denial')
  ]},
  {title:'命题逻辑 II',steps:[
    main('lab-both','合取的真值','lab-claims'),
    main('03-01','合取引入','lab-both','01-04'),
    main('03-elim','合取消去','03-01','02-01'),
    main('04-03-reverse','从目标反向推理','03-elim'),
    main('03-project','合取投影','04-03-reverse'),
    main('03-false','真值常量的证明规则','lab-denial','01-04'),
    side('03-02','03-project','03-01'),
    follow('03-neg','03-02','03-project','lab-denial'),
    follow('03-03','03-neg','03-project','03-01'),
    follow('03-06','03-03','03-project','lab-claims')
  ]},
  {title:'命题逻辑 III',steps:[
    main('lab-either','析取的真值','lab-claims'),
    follow('lab-access','lab-broken-promise','lab-both','lab-either'),
    main('03-04','析取引入','lab-either','01-04'),
    main('03-cases','析取消去','03-04','02-01'),
    follow('03-mirror','03-06','03-cases','03-04'),
    follow('lab-negative-chain','lab-deny-proof','lab-denial','02-03'),
    follow('03-morgan','03-mirror','03-cases','lab-denial'),
    follow('lab-again-promise','lab-access','lab-either','lab-denial')
  ]},
  {title:'命题逻辑 IV',steps:[
    main('lab-iff-directions','等价的两个方向','03-project'),
    side('lab-fault','lab-iff-directions','lab-denial','03-cases'),
    follow('lab-equiv','lab-fault','lab-iff-directions','lab-claims'),
    follow('03-iff','lab-equiv','lab-iff-directions','03-01')
  ]},
  {title:'谓词与量词',steps:[
    main('04-01','全称实例化','01-04','01-02'),
    main('04-02','存在量词与见证','04-01'),
    main('04-open','存在消去','04-02','02-01'),
    main('04-03','全称引入与作用域','04-01','02-01'),
    main('lab-ranges','有限论域上的量词计算','lab-both','lab-either','04-02'),
    side('04-none','04-open','04-03','lab-denial'),
    follow('04-06','04-none','04-02','04-03'),
    follow('lab-depend','04-06','04-03','04-open','lab-ranges'),
    follow('04-carry','lab-depend','04-open','04-02')
  ]},
  {title:'等式 I',steps:[
    main('05-subst','等量代换','04-03'),
    main('05-trans','等式的传递性','05-subst'),
    main('05-symm','等式的对称性','05-subst'),
    side('05-def','05-symm','02-01'),
    follow('05-refl','05-def','04-03','05-subst'),
    follow('05-places','05-refl','05-subst','03-01'),
    follow('04-04','05-places','05-symm','05-trans')
  ]},
  {title:'等式 II',steps:[
    main('05-congr','函数保等','05-subst'),
    side('lab-collapse','05-congr','lab-watch'),
    follow('05-chain','lab-collapse','05-congr','05-trans'),
    follow('05-counter','05-chain','04-open','05-trans'),
    follow('lab-retract','05-counter','05-congr','02-03'),
    follow('lab-again-reading','lab-retract','05-trans','05-symm','05-congr')
  ]},
  {title:'经典逻辑',steps:[
    main('08-em','排中律','lab-denial','03-cases'),
    side('08-conflict','08-em','lab-denial'),
    follow('08-deny','08-conflict','08-em','03-04'),
    follow('08-dne','08-deny','08-em','03-cases'),
    follow('08-refute','lab-negative-chain','08-em','lab-denial'),
    follow('08-equivalence','08-refute','08-em','lab-denial'),
    follow('lab-logic-boundary','03-iff','08-em','lab-iff-directions'),
    follow('08-branch','lab-logic-boundary','08-em','03-cases'),
    follow('08-morgan','08-branch','08-em','03-project')
  ]},
  {title:'集合与关系 I',steps:[
    main('09-member','集合的包含关系','04-03'),
    side('06-inj','09-member','05-congr'),
    follow('09-meet','06-inj','09-member','03-project'),
    follow('lab-outside','09-meet','09-member','lab-denial'),
    follow('lab-included','lab-outside','09-member','lab-ranges'),
    follow('lab-image','lab-included','09-member','04-02')
  ]},
  {title:'集合与关系 II',steps:[
    main('09-relation','等价关系','09-member','05-trans','05-symm'),
    side('09-quot','09-relation','05-symm'),
    follow('09-distinguish','09-quot','09-relation','lab-denial'),
    follow('09-final','09-distinguish','09-relation','05-congr'),
    follow('lab-fibres','lab-image','09-relation','09-member','lab-iff-directions')
  ]},
  {title:'归纳 I',steps:[
    main('07-fare','布尔值分类','lab-watch'),
    main('07-select','布尔选择函数','07-fare','02-01'),
    side('07-and','07-select','lab-both'),
    side('07-option','07-fare','05-trans'),
    follow('07-or','07-and','07-select','lab-either'),
    follow('lab-different','07-or','07-select','lab-either'),
    follow('lab-switch-proof','07-option','07-select','04-03'),
    follow('07-toggle','lab-switch-proof','07-fare','05-congr'),
    follow('lab-carry','lab-different','07-select','lab-both')
  ]},
  {title:'归纳 II',steps:[
    main('07-rec','自然数递归','02-01'),
    main('07-induct','数学归纳法','07-rec','04-03'),
    main('lab-memory','奇偶性的递推','07-select','07-rec'),
    side('lab-principle','07-induct','02-01'),
    follow('07-invariant','lab-principle','07-induct','04-03'),
    follow('lab-mutual','07-invariant','07-induct','03-project')
  ]},
  // 算术
  {title:'自然数',steps:[
    main('s2-1-step','自然数的后继','07-rec'),
    main('s2-1-unit','零与单位步长','s2-1-step'),
    main('s2-1-pred','自然数的前驱','s2-1-step'),
    side('lab-edge','s2-1-pred','s2-1-step'),
    follow('s2-1-stride','lab-edge','s2-1-pred','07-rec'),
    follow('lab-staircase','lab-carry','lab-memory','s2-1-unit'),
    follow('s2-1-all','lab-staircase','s2-1-step','07-induct'),
    follow('lab-successor','s2-1-stride','s2-1-pred','05-congr'),
    follow('s2-1-gap','s2-1-all','s2-1-step','07-induct')
  ]},
  {title:'算术运算 I',steps:[
    main('s2-2-count','加法的递归定义','s2-1-unit'),
    main('lab-join','二倍与等长分段','s2-2-count'),
    side('s2-2-addEq','s2-2-count','05-subst'),
    side('lab-left-zero','s2-2-count','07-induct'),
    follow('lab-shift','lab-left-zero','s2-2-count','s2-1-step','07-induct'),
    follow('lab-swap','lab-shift','s2-2-count','07-induct'),
    follow('lab-cancel','lab-swap','s2-2-count','s2-1-pred'),
    follow('lab-nest','s2-2-addEq','s2-2-count','05-congr','07-induct'),
    follow('lab-rewire','lab-nest','s2-2-count','05-trans'),
    follow('lab-repairs','lab-cancel','s2-2-count','05-trans')
  ]},
  {title:'算术运算 II',steps:[
    main('lab-cut','自然数的截断减法','s2-1-pred','s2-2-count'),
    main('s2-2-mul','乘法的递归定义','s2-2-count'),
    main('s2-2-power','乘方的递归定义','s2-2-mul'),
    side('lab-loss','lab-cut','s2-2-mul'),
    follow('lab-border','lab-loss','lab-join','s2-1-step','s2-2-mul'),
    follow('s2-2-mulEq','lab-border','s2-2-mul','05-subst'),
    side('s2-2-machine','s2-2-power','s2-2-count'),
    follow('lab-power-tiles','s2-2-machine','s2-2-power','lab-join'),
    follow('lab-again-double','lab-power-tiles','lab-join','s2-2-mul','s2-1-unit')
  ]},
  {title:'序关系',steps:[
    main('lab-order','自然数的非严格序','s2-2-count'),
    side('lab-pay','lab-cut','lab-order'),
    follow('lab-strict','lab-pay','lab-order','lab-denial'),
    main('lab-lower','二元最小值','lab-order'),
    main('lab-upper','二元最大值','lab-order'),
    follow('lab-clamp','lab-strict','lab-order','lab-lower','lab-upper'),
    main('lab-meet-order','由较小值导出反对称性与传递性','lab-lower','lab-order'),
    follow('lab-bounds','lab-clamp','lab-order','03-01'),
    follow('lab-strict-chain','lab-bounds','lab-order','lab-denial','05-subst')
  ]},
  {title:'整数',steps:[
    main('lab-overdraft','整数的差表示','s2-2-count'),
    main('lab-mirror','相反数','lab-overdraft'),
    main('lab-distance','绝对值','lab-overdraft','lab-order'),
    main('lab-merge','整数加法','lab-overdraft'),
    main('lab-cross','有符号乘法','lab-overdraft','s2-2-mul'),
    side('lab-separation','lab-mirror','lab-merge','lab-distance'),
    follow('lab-symmetry','lab-separation','lab-mirror','lab-distance')
  ]},
  {title:'有理数 I',steps:[
    main('lab-fraction','有理数的分数表示','lab-overdraft','s2-2-mul'),
    main('lab-reciprocal','有理数的倒数','lab-fraction'),
    main('lab-opposite','有理数的加法逆元','lab-fraction','lab-mirror'),
    main('lab-unit','有理数的乘法单位元','lab-fraction'),
    main('lab-product','分数乘法','lab-fraction','lab-cross'),
    side('lab-unit-sides','lab-product','lab-unit'),
    follow('lab-cancel-fraction','lab-unit-sides','lab-product','lab-cross'),
    follow('lab-left-inverse','lab-cancel-fraction','lab-reciprocal','lab-product'),
    follow('lab-unique','lab-left-inverse','lab-product','lab-unit','05-trans'),
    follow('lab-identify','lab-unique','lab-product','lab-reciprocal')
  ]},
  {title:'有理数 II',steps:[
    main('lab-common','通分加法','lab-product','lab-merge'),
    side('lab-divide','lab-reciprocal','lab-product'),
    follow('lab-inside','lab-divide','lab-common','lab-unit'),
    follow('lab-affine','lab-symmetry','lab-opposite','lab-reciprocal'),
    follow('lab-hole','lab-affine','lab-unit','lab-reciprocal'),
    follow('lab-refine','lab-inside','lab-common','lab-reciprocal')
  ]},
  {title:'归纳 III',steps:[
    main('lab-lists','列表的递归结构','07-rec'),
    side('lab-total','lab-lists','s2-2-count'),
    follow('lab-inventory','lab-total','lab-lists','s2-2-mul'),
    main('s2-6-prefix','强归纳法','07-induct','lab-order'),
    follow('s2-6-strong','lab-inventory','s2-6-prefix','02-03'),
    main('lab-halves','除二取整的递推','07-rec'),
    main('lab-reduce','二进制的商余分解','lab-halves','lab-order'),
    side('lab-descent','s2-6-prefix','04-open'),
    follow('lab-least','lab-descent','s2-6-prefix','08-em')
  ]},
  {title:'归纳 IV',steps:[
    main('lab-digits','沿严格变小的参数递归','s2-6-prefix','lab-reduce'),
    side('lab-square-sign','lab-memory','s2-2-mul','lab-halves'),
    follow('lab-overflow','lab-again-double','lab-digits','s2-2-power'),
    follow('lab-bit-depth','lab-overflow','s2-6-prefix','lab-digits'),
    follow('lab-square-even','lab-square-sign','lab-halves','05-congr'),
    follow('lab-split-even','lab-square-even','lab-halves','s2-2-count'),
    side('lab-smaller','lab-halves','s2-2-mul'),
    follow('lab-scale-down','lab-smaller','lab-halves','s2-2-mul'),
    follow('lab-drop','lab-scale-down','lab-halves','04-open','s2-2-mul'),
    follow('s2-6-sqrt','lab-least','s2-6-prefix','lab-fraction','lab-halves')
  ]}
]

// Later chapters keep their titles from the bank.
const advanced=[
  // 初等数论
  [
    main('s3-1-witness','整除的乘法见证','s2-2-mul','04-02'),
    side('s3-1-euclid','s3-1-witness','05-trans'),
    follow('s3-1-cancel','s3-1-euclid','s3-1-witness','lab-denial'),
    follow('s3-1-bounds','s3-1-cancel','s3-1-witness','03-project')
  ],[
    main('s3-2-factor','素因子','s3-1-witness'),
    side('s3-2-test','s3-2-factor','s3-1-witness'),
    follow('s3-2-factorial','s3-2-test','s3-2-factor','s3-1-witness'),
    follow('s3-2-infinitude','s3-2-factorial','s3-2-factor','04-02')
  ],[
    main('s3-3-multiset','素因子的重数','s3-2-factor'),
    side('s3-3-exist','s3-3-multiset','s3-2-factor'),
    follow('s3-3-unique','s3-3-exist','s3-3-multiset','05-trans')
  ],[
    main('s3-4-remainder','同余类上的乘法','s3-1-witness','09-relation'),
    main('s3-4-inverse','模逆元','s3-4-remainder'),
    side('s3-4-totient','s3-4-inverse','s2-2-power'),
    follow('s3-4-crt','s3-4-totient','s3-4-remainder','s3-4-inverse')
  ],[
    main('s3-5-linear','线性丢番图方程','s3-1-witness','lab-overdraft'),
    follow('s3-5-pyth','s3-3-unique','s3-5-linear','s2-2-power'),
    follow('s3-5-four','s3-5-pyth','s3-5-linear','s2-6-prefix')
  ],[
    main('s3-6-sieve','素数筛','s3-2-factor'),
    side('s3-6-gap','s3-6-sieve','s3-1-witness'),
    follow('s3-6-count','s3-6-gap','s3-6-sieve','lab-order'),
    follow('s3-6-bertrand','s3-6-count','s3-6-sieve','04-open')
  ],[
    main('s3-7-square','二次剩余','s3-4-remainder','s3-2-factor'),
    main('s3-7-symbol','Legendre 符号','s3-7-square'),
    follow('s3-7-reciprocity','s3-4-crt','s3-7-symbol','s3-7-square')
  ],
  // 抽象代数
  [
    main('s4-1-pigeon','抽屉原理','09-member'),
    follow('s4-1-quot','s4-1-pigeon','s3-4-remainder','05-symm','05-trans'),
    follow('s4-1-inverse','s4-1-quot','02-03','05-congr')
  ],[
    main('s4-2-order','群运算的交换性','05-trans','09-relation'),
    side('s4-2-cancel','s4-2-order','05-trans'),
    follow('s4-2-kernel','s4-2-cancel','s4-2-order','09-relation'),
    follow('s4-2-lagrange','s4-2-kernel','s4-2-order','s3-1-witness')
  ],[
    main('s4-3-zero','环中的零因子','s4-2-order'),
    main('s4-3-ideal','环同态的核','s4-3-zero'),
    side('s4-3-hom','s4-3-zero','s4-3-ideal')
  ],[
    main('s4-4-division','域中非零元的逆','s4-3-zero'),
    follow('s4-4-finite','s4-3-hom','s4-4-division','s4-2-order'),
    side('s4-4-ordered','s4-4-division','lab-order')
  ],[
    main('s4-5-eval','多项式求值同态','s4-3-zero'),
    side('s4-5-factor','s4-5-eval','s3-1-witness'),
    follow('s4-5-double','s4-5-factor','s4-5-eval','s4-3-zero')
  ],[
    main('s4-6-rank','秩与零度','s4-4-division'),
    follow('s4-6-eigen','s4-4-ordered','s4-6-rank','lab-denial'),
    follow('s4-6-det','s4-6-eigen','s4-6-rank','s4-4-division')
  ],[
    main('s4-7-character','群的乘法特征标','s4-2-order'),
    follow('s4-7-orthogonal','s4-1-inverse','s4-7-character','s3-4-remainder'),
    follow('s4-7-dual','s4-7-orthogonal','s4-7-character','s4-2-order')
  ],[
    main('s4-8-algebraic','代数元','s4-5-eval','s4-4-division'),
    main('s4-8-splitting','分裂域','s4-8-algebraic'),
    follow('s4-8-galois','s4-4-finite','s4-8-splitting','s4-2-order'),
    follow('s4-8-radicals','s4-8-galois','s4-8-algebraic','s4-8-splitting','s4-2-order')
  ],
  // 实分析
  [
    main('s5-1-completion','用柯西列构造实数','lab-common','lab-order'),
    main('s5-1-bounds','实数的确界性质','s5-1-completion'),
    follow('s5-1-root','lab-refine','s5-1-completion','lab-fraction')
  ],[
    main('s5-2-threshold','数列收敛的 ε–N 定义','s5-1-completion'),
    side('s5-2-uniform','s5-2-threshold','04-03'),
    follow('s5-2-limit','s5-2-uniform','s5-2-threshold','05-trans'),
    follow('s5-2-cauchy','s5-2-limit','s5-2-threshold','s5-1-completion')
  ],[
    main('s5-3-harmonic','级数收敛的必要条件','s5-2-threshold'),
    side('s5-3-alternate','s5-3-harmonic','s5-2-threshold'),
    follow('s5-3-product','s5-3-alternate','s5-3-harmonic','s5-1-bounds')
  ],[
    main('s5-4-open','度量空间中的开邻域','s5-1-completion','09-member'),
    main('s5-4-closed','闭集的极限判据','s5-4-open','s5-2-threshold'),
    side('s5-4-subsequence','s5-4-closed','s5-1-bounds'),
    follow('s5-4-cantor','02-two-modes','07-fare','04-open','02-03')
  ],[
    main('s5-5-delta','连续性的 ε–δ 定义','s5-2-threshold'),
    follow('s5-5-max','s5-4-subsequence','s5-5-delta','s5-1-bounds'),
    follow('s5-5-ivt','s5-5-max','s5-5-delta','04-open')
  ],[
    main('s5-6-slope','差商极限','s5-5-delta'),
    side('s5-6-chain','s5-6-slope','02-03'),
    follow('s5-6-taylor','s5-6-chain','s5-6-slope','04-open'),
    follow('s5-6-rolle','s5-6-taylor','s5-6-slope','s5-5-delta')
  ],[
    main('s5-7-riemann','Riemann 和的极限','s5-5-delta'),
    main('s5-7-measure','区间的限制测度','s5-7-riemann','s5-4-open'),
    side('s5-7-split','s5-7-riemann','05-trans'),
    follow('s5-7-improper','s5-7-split','s5-7-riemann','s5-2-threshold'),
    follow('s5-7-fundamental','s5-7-improper','s5-7-riemann','s5-6-slope')
  ],[
    main('s5-8-radius','幂级数的收敛半径','s5-3-harmonic'),
    follow('s5-8-parity','s5-3-product','s5-8-radius','lab-memory'),
    follow('s5-8-integrate','s5-8-parity','s5-8-radius','s5-7-riemann'),
    follow('s5-8-differentiate','s5-8-integrate','s5-8-radius','s5-6-slope')
  ],
  // 复分析
  [
    main('s6-1-axes','复数的实部和虚部','s5-1-completion'),
    side('s6-1-norm','s6-1-axes','lab-distance'),
    follow('s6-1-polar','s6-1-norm','s6-1-axes','s5-5-delta')
  ],[
    main('s6-2-euler','复指数的周期性','s6-1-axes'),
    follow('s6-2-log','s6-1-polar','s6-2-euler','s6-1-axes')
  ],[
    main('s6-3-cr','Cauchy–Riemann 方程','s6-1-axes','s5-6-slope'),
    side('s6-3-isolated','s6-3-cr','s5-4-open'),
    follow('s6-3-analytic','s6-3-isolated','s6-3-cr','s5-8-radius')
  ],[
    main('s6-4-path','沿圆周的路径积分','s6-1-axes','s5-7-riemann'),
    follow('s6-4-hole','s6-3-analytic','s6-4-path','s6-3-cr'),
    follow('s6-4-recover','s6-4-hole','s6-4-path','s6-3-cr')
  ],[
    main('s6-5-taylor','复解析函数的局部展开','s6-3-cr','s5-8-radius'),
    main('s6-5-identity','解析函数恒等定理','s6-5-taylor'),
    side('s6-5-bounded','s6-5-taylor','s6-2-euler'),
    follow('s6-5-fta','s4-5-double','s6-5-taylor','s4-5-eval'),
    follow('s6-5-maximum','s6-5-bounded','s6-5-taylor','s5-1-bounds')
  ],[
    main('s6-6-patch','可去奇点','s6-3-cr'),
    main('s6-6-mode','Laurent 展开的留数项','s6-5-taylor','s6-4-path'),
    follow('s6-6-singular','s6-5-maximum','s6-6-patch','s6-5-taylor'),
    side('s6-6-residues','s6-6-mode','s6-4-path')
  ],[
    main('s6-7-unique','解析延拓的唯一性','s6-5-identity'),
    follow('s6-7-argument','s6-6-residues','s6-6-mode','s6-4-path'),
    follow('s6-7-rouche','s6-7-argument','s6-6-mode','s6-4-path','s6-5-taylor')
  ],
  // 调和分析
  [
    main('s7-1-period','周期函数','s6-2-euler'),
    main('s7-1-ortho','频率的正交性','s7-1-period','s5-7-riemann'),
    side('s7-1-alias','s7-1-period','s6-2-euler')
  ],[
    main('s7-2-synthesis','Fourier 级数重建','s7-1-ortho','s5-3-harmonic'),
    side('s7-2-basel','s7-2-synthesis','s5-3-harmonic'),
    follow('s7-2-parseval','s7-1-alias','s7-2-synthesis','s7-1-ortho'),
    follow('s7-2-filter','s7-2-parseval','s7-2-synthesis','s7-1-ortho')
  ],[
    main('s7-3-zero','Fourier 变换的零频分量','s6-2-euler','s5-7-riemann'),
    side('s7-3-convolution','s7-3-zero','05-trans'),
    follow('s7-3-gaussian','s7-3-convolution','s7-3-zero','s6-2-euler'),
    follow('s7-3-inverse','s7-3-gaussian','s7-3-zero','s5-7-measure')
  ],[
    main('s7-4-poisson','Poisson 求和公式','s7-3-zero','s7-2-synthesis'),
    side('s7-4-theta','s7-4-poisson','s7-3-zero'),
    follow('s7-4-periodize','s7-4-theta','s7-4-poisson','s7-1-period')
  ],[
    main('s7-5-gamma','Gamma 函数的递推','s5-7-riemann','s6-1-axes'),
    follow('s7-5-jacobi','s7-4-periodize','s7-4-poisson','s6-2-euler'),
    follow('s7-5-mellin','s7-5-jacobi','s7-5-gamma','s5-7-riemann'),
    follow('s7-5-beta','s7-5-mellin','s7-5-gamma','s5-7-riemann')
  ],
  // 解析数论
  [
    main('s8-1-totient','算术函数的积性','s3-3-multiset'),
    side('s8-1-mobius','s8-1-totient','s3-3-multiset'),
    follow('s8-1-weight','s8-1-mobius','s8-1-totient','s3-3-multiset'),
    follow('s8-1-invert','s8-1-weight','s8-1-totient','s3-1-witness')
  ],[
    main('s8-2-term','Dirichlet 级数的通项','s5-3-harmonic','s6-2-euler'),
    side('s8-2-product','s8-2-term','s8-1-totient'),
    follow('s8-2-boundary','s8-2-product','s8-2-term','s5-8-radius')
  ],[
    main('s8-3-factors','积性函数的 Euler 乘积','s8-1-totient','s8-2-term'),
    follow('s8-3-primes','s8-2-boundary','s8-3-factors','s5-3-harmonic'),
    follow('s8-3-euler','s7-2-basel','s8-3-factors','s8-2-term')
  ],[
    main('s8-4-inverse','ζ 函数的非零区域','s8-3-factors'),
    main('s8-4-pole','ζ 函数在 s = 1 的极点','s8-2-term','s6-6-mode'),
    follow('s8-4-two','s8-3-euler','s8-4-inverse','s8-3-factors'),
    side('s8-4-continue','s8-4-pole','s6-7-unique')
  ],[
    main('s8-5-character','Dirichlet 特征标','s3-4-remainder','s4-7-character','s8-2-term'),
    side('s8-5-twist','s8-5-character','s8-3-factors'),
    follow('s8-5-progression','s8-5-twist','s8-5-character','s3-4-remainder')
  ],[
    main('s8-6-dual','Theta 核的自对偶性','s7-4-poisson'),
    main('s8-6-equation','完备 ζ 函数的函数方程','s8-6-dual','s7-5-gamma','s8-4-pole'),
    main('s8-6-reflect','零点的反射对称性','s8-6-equation'),
    follow('s8-6-xi','s8-4-continue','s8-6-equation','s8-4-pole')
  ],[
    main('s8-7-count','带权素数计数','s3-6-sieve','s5-2-threshold'),
    main('s8-7-regular','对数导数的边界延拓','s8-4-inverse','s8-4-pole'),
    follow('s8-7-ikehara','s8-5-progression','s8-7-regular','s8-7-count'),
    follow('s8-7-pnt','s8-7-ikehara','s8-7-count','s8-7-regular')
  ],[
    main('s8-8-zeros','对数导数的零点展开','s8-7-regular'),
    main('s8-8-perron','平滑 Perron 核','s8-2-term','s6-4-path'),
    side('s8-8-size','s8-8-zeros','s6-2-euler'),
    follow('s8-8-riesz','s8-8-size','s8-8-zeros','s8-8-perron'),
    follow('s8-8-explicit','s8-8-riesz','s8-8-zeros','s8-8-perron')
  ],[
    main('s8-9-trivial','平凡零点与非平凡零点的区分','s8-4-pole','s8-6-reflect'),
    main('s8-9-margin','有限高度的无零点区域','s8-4-inverse','s5-1-bounds'),
    side('s8-9-window','s8-9-trivial','s8-7-count'),
    follow('s8-9-hardy','s8-6-xi','s8-9-trivial','s8-6-reflect'),
    follow('s8-9-rvm','s8-9-window','s8-9-trivial','s8-9-margin')
  ],
  // 数学前沿
  [
    main('s9-1-quartet','零点的共轭与反射轨道','s8-6-reflect'),
    main('s9-1-strip','临界带的严格边界','s8-9-trivial','s8-4-inverse'),
    follow('s9-1-model','s8-9-rvm','s9-1-quartet','s9-1-strip')
  ],[
    main('s9-2-error','素数计数误差的尺度','s8-7-count'),
    side('s9-2-half','s9-2-error','s8-6-reflect'),
    follow('s9-2-li','s9-2-half','s9-1-quartet','s9-1-strip','lab-iff-directions'),
    follow('s9-2-weil','s9-2-li','lab-iff-directions','lab-order')
  ],[
    main('s9-3-test','显式公式中的测试函数','s8-8-zeros','s8-8-perron'),
    main('s9-3-spectrum','零点的谱解释','s4-6-rank','s8-9-trivial'),
    follow('s9-3-ideals','s8-8-explicit','s9-3-test','s8-4-pole'),
    follow('s9-3-gaps','s9-3-ideals','s9-3-spectrum','s9-1-quartet')
  ],[
    main('s9-4-circle','循环论证的识别','01-03','01-04'),
    follow('s9-4-audit','08-equivalence','s9-4-circle','01-03'),
    follow('s9-4-prefix','s9-2-weil','s9-4-circle','04-03')
  ],[
    main('s9-5-residue','单侧估计中的剩余类条件','s3-4-remainder','s8-5-character'),
    main('s9-5-weight','素数和的加权消去','s8-7-count','s8-5-character'),
    main('s9-5-epsilon','任意正误差的单侧判据','s9-2-error','s9-1-strip'),
    finale('s9-5-power','选择误差参数','s9-5-residue','s9-5-epsilon'),
    finale('s9-5-gap','从单侧估计到非消失区域','s9-5-residue','s9-5-epsilon'),
    finale('s9-5-transfer','把非消失区域传到 ζ','s9-5-weight','s9-1-strip'),
    finale('s9-5-line','非平凡零点的实部','s9-5-epsilon','s8-6-reflect','s9-1-strip')
  ]
]

export const curriculum=[...introductory,...advanced.map(steps=>({steps}))]
