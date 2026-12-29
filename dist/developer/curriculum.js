import {advanced,starred,levelTags} from '../course/advanced.js'
import {slotFormula} from '../ui/dom.js'
import {guidePages,guideKeys,projection,syncReview} from './design-guide.js'
// Series header, goal, milestones, then bilingual chapters and their topics.
export const series=`数学基础|Foundations
掌握形式化语言的基本规则，建立数学推理的基础。
德摩根定律（De Morgan’s Laws）|经典逻辑基本原理的等价性
类型与项|Types and Terms|类型、项与类型判断|自然数、整数与字符串|类型名与变量|类型宇宙 Type 与 Type 1|类型检查与类型推断|命题即类型，证明即项|同一命题的不同证明
函数与证明|Functions and Proofs|函数应用与条件推理|连续应用与分步传参|函数抽象、恒等函数与常值函数|嵌套抽象与外层假设的复用|证明无关性与数据的计算结果|函数作为参数|在假设下推理与函数复合
命题、蕴含与假设|Propositions, Implications and Assumptions|写出命题与给出证明|从函数应用到使用蕴含|从函数抽象到引入假设|主线 · 做出永真命题 ⊤|主线 · 否定的定义 ¬P ≡ P → ⊥|逆否推理 (P → Q) → (¬Q → ¬P)|挑战 · 反驳整条条件句
合取、析取与复合推理|Conjunction, Disjunction and Compound Reasoning|合取与析取的引入和消去|前向推理、后向推理与元变量|主线 · 析取消去与分类讨论|主线 · 证明真与从矛盾推出结论|主线 · P ↔ Q 是 (P → Q) ∧ (Q → P) 的简写|证明等价传递并定义逻辑等价|挑战 · 改变方向后再使用等价传递
谓词与量词|Predicates and Quantifiers|谓词与依赖函数类型|全称引入、全称消去与局部作用域|存在引入与见证构造|主线 · 存在消去与局部见证的使用范围|主线 · 嵌套全称量词与同类量词交换|支线 · ¬(∃ x, P x) ↔ ∀ x, ¬P x|挑战 · 量词顺序与反例，区分 ∀ x, ∃ y 和 ∃ y, ∀ x
等式与代换|Equality and Substitution|自反性与等式消去|等量代换与替换位置|证明对称性、传递性和函数保等（Congruence）|支线 · 区分定义等价（Definitional Equality）和命题等式（Propositional Equality）|比较按定义计算即可相同的表达式与需要提供等式证明的表达式
经典逻辑|Classical Logic|双重否定引入与构造性推理|排中律与双重否定消去|反证法与构造性否定证明|构造主义与经典逻辑的区别|公理依赖与证明审查|挑战 · 从 ¬(P ∧ Q) 推出 ¬P ∨ ¬Q，标明所用经典原理
集合与关系|Sets and Relations|集合、成员关系与集合运算|展开交集定义证明包含关系|映射、单射、满射与双射|二元关系、等价关系与等价类|商类型基础与代表元选择无关性|为有理数、剩余类和序关系准备工具
归纳类型与数学归纳法|Inductive Types and Mathematical Induction|类型构造器与数据构造器|消去规则与模式匹配|亲手定义取反、布尔与和布尔或|由两条计算规则证明两次取反|递归与迭代|归纳原理

算术|Arithmetic
从归纳类型出发，构建基本数字系统及其运算规则。
自然数算术基本性质|有理数运算与逆元唯一性|√2 的无理性
自然数|Natural Numbers|零与后继（Zero 与 Successor）|构造一，定义前驱，复用迭代|Peano 算术|自然数递归|数学归纳法
算术运算|Arithmetic Operations|用后继定义加法，用加法定义乘法，用乘法定义乘方|自然数截断减法|交换律、结合律、分配律|单位元与消去律
序关系|Order|严格比较与非严格比较|由最小值证明反对称性和传递性|区间投影|中位数
整数|Integers|收支与整数的表示|正部与负部|加法逆元|展开两项差的乘积|绝对值、距离与反射
有理数|Rational Numbers|等值分数|从分子与分母定义运算|逆元存在的条件与唯一性|平移和缩放|有理数的稠密性
高级归纳|Advanced Induction|列表递归|从普通归纳推出强归纳|二进制位数与递归终止|无穷递降与最小元|构造更小的候选分母

初等数论|Number Theory
研究整数、素数及其分布规律，为解析数论建立基础。
素数无穷定理（Euclid’s Theorem）|算术基本定理（Fundamental Theorem of Arithmetic）|中国剩余定理（Chinese Remainder Theorem）|Bertrand 猜想（Bertrand’s Postulate）|二次互反律（Quadratic Reciprocity）
整除|Divisibility|整除关系|最大公约数与最小公倍数|欧几里得算法（Euclidean Algorithm）|Bézout 恒等式|Euclid 引理
素数|Prime Numbers|素数与合数|素数判定|素因子存在性|素数无穷性
因子分解|Factorization|素因子分解|分解存在性|分解唯一性|算术基本定理
模运算|Modular Arithmetic|同余关系|剩余类|模逆元|Fermat 小定理|Euler 定理|中国剩余定理
丢番图方程|Diophantine Equations|整数解|线性丢番图方程|勾股数（Pythagorean Triples）|无穷递降法|费马大定理的特殊情形
初等素数分布|Elementary Prime Distribution|素数计数函数|Eratosthenes 筛法|素数间隔|素数数量的初等估计
二次互反律|Quadratic Reciprocity|二次剩余|Legendre 符号|Euler 判别准则|二次互反律

抽象代数|Algebra
将具体数学对象抽象为可复用的代数结构。
Lagrange 定理|群同态基本定理|Galois 理论基本定理|Abel–Ruffini 定理（五次方程挑战）
集合与映射的代数应用|Sets and Maps in Algebra|复用集合与关系|有限集合与基数|映射的复合与逆|等价关系与商集上的运算
群|Groups|半群与幺半群|群与阿贝尔群|子群|群同态|正规子群与商群
环|Rings|环与交换环|整环|理想|商环|环同态
域|Fields|域的基本性质|有限域|有序域|域同态
多项式|Polynomials|多项式构造与运算|多项式求值|根与因子|不可约多项式|形式导数
线性代数|Linear Algebra|向量空间|线性映射|基与维数|矩阵|行列式|特征值与特征向量
特征标|Characters|群特征标|有限阿贝尔群的对偶|特征标正交关系|Dirichlet 特征标
域扩张|Field Extensions|代数扩张|超越扩张|分裂域|Galois 群|Galois 对应

实分析|Real Analysis
建立描述连续性、无限过程和极限的严格数学语言。
调和级数发散|Bolzano–Weierstrass 定理|微积分基本定理|巴塞尔问题（第七系列的 Fourier 级数挑战）|Cantor 不可数性定理（扩展挑战）
实数|Real Numbers|实数的构造|有序域|完备性|上确界与下确界|Archimedean 性质
数列与极限|Sequences and Limits|数列|ε-N 定义|极限运算|单调收敛|Cauchy 数列
无穷级数|Infinite Series|部分和|收敛与发散|绝对收敛|条件收敛|收敛判别法|无穷乘积
拓扑与度量空间|Topology and Metric Spaces|距离与度量|开集与闭集|邻域|紧致性|完备度量空间
连续性|Continuity|ε-δ 定义|连续函数|一致连续性|介值定理|极值定理
微分|Differentiation|导数|微分运算|链式法则|中值定理|Taylor 定理
积分|Integration|Riemann 积分|积分性质|微积分基本定理|反常积分|测度与 Lebesgue 积分基础
幂级数|Power Series|收敛半径|逐项微分与积分|指数函数|对数函数|三角函数

复分析|Complex Analysis
将分析理论扩展至复平面，为研究 ζ 函数建立核心工具。
Euler 公式|Cauchy 积分定理|Liouville 定理|代数基本定理（Fundamental Theorem of Algebra）|留数定理（Residue Theorem）
复数|Complex Numbers|复数构造|实部与虚部|复共轭|模与辐角|极坐标表示
复函数|Complex Functions|复指数函数|复对数函数|复三角函数|多值函数与分支
全纯函数|Holomorphic Functions|复可微性|Cauchy–Riemann 方程|全纯性|解析性
路径积分|Contour Integration|复平面上的路径|路径积分|Cauchy 积分定理|Cauchy 积分公式
解析函数|Analytic Functions|Taylor 展开|恒等定理与断开区域的反例|最大模原理|Liouville 定理
奇点与留数|Singularities and Residues|Laurent 级数|可去奇点|极点|本性奇点|留数计算|留数定理
解析延拓|Analytic Continuation|解析延拓的唯一性|亚纯函数|函数零点|辐角原理|Rouché 定理

调和分析|Harmonic Analysis
通过频率分解和积分变换建立研究特殊函数的工具。
Parseval 恒等式|Fourier 反演定理|Poisson 求和公式|Jacobi Theta 变换公式
周期函数|Periodic Functions|周期性|正交函数|函数内积|三角函数系统
Fourier 级数|Fourier Series|Fourier 系数|正交展开|Fourier 级数收敛|Parseval 恒等式
Fourier 变换|Fourier Transform|积分变换|Fourier 逆变换|卷积|Gaussian 函数的 Fourier 变换
Poisson 求和|Poisson Summation|周期化|离散求和与连续积分|Poisson 求和公式|Theta 函数变换
特殊函数|Special Functions|Gamma 函数|Beta 函数|Mellin 变换|Jacobi Theta 函数

解析数论|Analytic Number Theory
汇合数论、代数与分析理论，建立研究素数分布的完整数学框架。
素数倒数之和发散|Euler 乘积公式|Dirichlet 算术级数素数定理|黎曼 ζ 函数的函数方程|素数定理（Prime Number Theorem）|von Mangoldt 显式公式|Hardy 定理
算术函数|Arithmetic Functions|Euler φ 函数|Möbius 函数|von Mangoldt 函数|乘法函数|Dirichlet 卷积|Möbius 反演
Dirichlet 级数|Dirichlet Series|Dirichlet 级数定义|收敛区域|绝对收敛|级数乘积
Euler 乘积|Euler Products|素因子分解与无穷乘积|乘法函数的 Euler 乘积|ζ 函数的 Euler 乘积
黎曼 ζ 函数|Riemann Zeta Function|ζ 函数定义|收敛半平面|解析延拓|极点|特殊值
Dirichlet L 函数|Dirichlet L-functions|Dirichlet 特征标|L 函数的构造|Euler 乘积|非消失性|算术级数中的素数
函数方程|Functional Equations|Theta 函数与 ζ 函数|完备 ζ 函数|黎曼 ξ 函数|函数方程|零点对称性
素数定理|Prime Number Theorem|素数计数函数|Chebyshev 函数|渐近等价|ζ 函数零点排除|素数定理的解析证明
显式公式|Explicit Formulae|Perron 公式|von Mangoldt 的平滑显式公式|非平滑公式所需的轮廓估计|素数分布与 ζ 函数零点|素数计数误差项
零点分布|Zero Distribution|平凡零点与非平凡零点|临界带与临界线|Riemann–von Mangoldt 零点计数公式与右连续性|Hardy 定理|零点密度估计|无零点区域

数学前沿|The Frontier
比较等价判据和研究路线，审查证明草稿的前提，最后从公开定理构造黎曼猜想的证明项。
黎曼猜想（Riemann Hypothesis） · 由公开单侧估计和无零点判据推导
临界带|The Critical Strip|非平凡零点的分布范围|临界带边界的零点排除|临界线上的零点|零点对称性
等价命题|Equivalent Formulations|黎曼猜想的标准陈述|素数分布误差界|Li 判别准则|其他等价命题
现代研究方法|Modern Approaches|现代解析数论|谱理论|代数数论|随机矩阵理论|不同证明路线的探索
AI 辅助数学发现|AI-assisted Discovery|AI 生成的数学证明|非形式化证明与形式化证明|证明依赖分析|核心引理重构|公理依赖审查|独立证明验证
黎曼猜想的形式化证明|A Formal Proof of the Riemann Hypothesis|误差界与单侧判据|剩余类和加权求和|为任意素数构造统一的估计规则|从无零点判据到 ζ 的右界|函数方程与非平凡零点|闭合证明项与独立复核`.split('\n\n').map((block,i)=>{
  const [header,goal,awards,...rows]=block.split('\n')
  const [title,en]=header.split('|')
  return {id:i+1,title,en,goal,awards:awards.split('|'),chapters:rows.map(row=>{
    const [title,en,...topics]=row.split('|')
    return {title,en,topics}
  })}
})

export const stages=[
  ['03-morgan','德摩根定律','分别构造否定析取的两个方向。'],
  ['s2-6-sqrt','√2 的无理性','从任意候选分母构造更小的候选分母，再用无穷递降排除有理根。'],
  ['s3-2-infinitude','素数无穷定理','给定上界，在阶乘加一的因子里找更大的素数。'],
  ['s3-3-unique','算术基本定理','从素因子清单恢复原数，证明分解只差一个排列。'],
  ['s3-6-bertrand','Bertrand 猜想','用含端点的版本排除恰好等于两倍的情形。'],
  ['s3-7-reciprocity','二次互反律','应用互反律，判断两个指定同余类的素数能否互为平方剩余。'],
  ['s4-8-galois','Galois 理论基本定理','应用 Galois 对应，证明包含关系反向并构造双向推理。'],
  ['s5-7-fundamental','微积分基本定理','把积分的导数与原函数在端点的差联系起来。'],
  ['s6-5-fta','代数基本定理','用 Liouville 定理反驳非常数复多项式没有根的假设。'],
  ['s6-6-residues','留数定理','处理圆盘内有限主部，比较两个极点的贡献。'],
  ['s7-2-basel','巴塞尔问题','用两个不同端点的 Fourier 展开计算平方倒数和。'],
  ['s7-4-poisson','Poisson 求和公式','把周期化和重建公式用在同一个时刻。'],
  ['s8-3-euler','Euler 乘积公式','把素数幂级数化为几何级数，得到 ζ 的乘积。'],
  ['s8-5-progression','Dirichlet 算术级数素数定理','利用给定的发散定理，反驳互素剩余类中只有有限个素数的假设。'],
  ['s8-6-equation','ζ 函数的函数方程','用 Theta 变换比较完备 ζ 在 s 和 1−s 的值。'],
  ['s8-7-pnt','素数定理','从加权求和过渡到素数计数的渐近式。'],
  ['s8-8-riesz','von Mangoldt 显式公式','用 Mellin 唯一性得到平滑公式。下一关在给定轮廓估计下处理非平滑公式。'],
  ['s8-9-hardy','Hardy 定理','用两种积分的差距证明临界线上有无穷多个零点。'],
  ['s9-5-line','黎曼猜想','把无零点区域、特征的提升和零点反射合成一个没有额外假设的证明项。']
]
const extensions=[
  ['集合论','Set Theory','Cantor 定理、连续统假设独立性'],
  ['组合数学','Combinatorics','Ramsey 定理、向日葵猜想'],
  ['图论','Graph Theory','四色定理'],
  ['可计算性理论','Computability Theory','停机问题'],
  ['数理逻辑','Mathematical Logic','Gödel 不完备性定理'],
  ['计算复杂性','Computational Complexity','P vs NP'],
  ['代数数论','Algebraic Number Theory','Chebotarev 密度定理'],
  ['代数几何','Algebraic Geometry','费马大定理、雅可比猜想'],
  ['拓扑学','Topology','庞加莱猜想'],
  ['概率论','Probability Theory','大数定律、中心极限定理'],
  ['微分方程','Differential Equations','Navier–Stokes 问题']
]
const pad=n=>String(n).padStart(2,'0')
const jump=(id,label)=>'<button type="button" data-page="'+id+'">'+label+'</button>'
const list=items=>'<ul>'+items.map(x=>'<li>'+x+'</li>').join('')+'</ul>'
const research='黎曼猜想断言，黎曼 ζ 函数的所有非平凡零点都在直线 Re(s) = ½ 上。终章引用 Alpöge 公开证明社区整理版的两条定理，分别给出加权余项的单侧估计和 L 函数的无零点判据。玩家要选择参数、构造判据的输入，再把两侧的界合成等式。通关页的「参考核验」可查看引用、前序步骤和独立复核记录。'
const row=(title,body)=>'<div class="plan-row"><strong>'+title+'</strong><div>'+body+'</div></div>'
const group=(title,body)=>'<article><h3>'+title+'</h3>'+body+'</article>'
const blocks=entries=>entries.map(([title,body])=>group(title,body)).join('')
const language=blocks([
  ['教学边界','先判断一项机制能否帮助玩家理解证明，再决定讲到哪一层。可以先通过接线使用，等玩家遇到需要解释的现象时再给出名称。'],
  ['核心数学语言','正式教授 Type、Type 1、Prop、项、函数、依赖类型和局部假设。玩家需要理解每个证明项为什么具有目标类型。'],
  ['为什么证明要写成项','第 1 章尝试把不同理由交给同一命题。第 2 章把一份证明当作函数，再把它整体交给另一条规则。到显式公式时，Mellin 唯一性要求玩家交出处理整条直线的函数，单点相等的证明不够用。'],
  ['同型的两份输入','在 P → P → P 中，两种投影都能完成目标。切换到 A → A → A 时，返回哪一项会影响计算。之后用实例检验见证与证据的配对，最后追查两份证明各自依赖的公理。'],
  ['辅助证明机制','元变量、双向类型推断、子目标和隐式参数随课程逐步显示。接线可以传递类型约束，但推断出需要什么证据并不等于已有证据。'],
  ['自动处理','复杂宇宙约束、合一算法、类型类搜索与证明项细化（elaboration）交给系统处理。玩家可以查看生成的表达式，无需手动操作这些过程。'],
  ['首次接触与正式讲解',[
    ['类型推断','第 1 章通过类型匹配引入并讲解。'],
    ['元变量','第 2 章用图形内标标出待定的项和类型。第 4 章用析取引入解释待定命题如何被接线约束。'],
    ['反向推理','第 2 章可以先接抽象的输出。第 3 章由蕴含的目标引入临时假设，第 4 章把合取目标拆成两个子目标。'],
    ['局部作用域','第 2 章使用函数参数，第 3 章引入临时假设。第 5 章借任取对象讲清变量的有效范围。'],
    ['依赖函数','第 5 章从全称量词出发，理解返回类型如何随输入变化。'],
    ['隐式参数','系统在后台推断。复用已证定理时讲解哪些参数可以省略。']
  ].map(x=>row(...x)).join('')],
  ['示例 · 待定命题','由 Q 的证据可以得到 ' + slotFormula('◇1') + ' ∨ Q。接到 R ∨ Q 后，' + slotFormula('◇1') + ' 被约束为 R。整个过程中不需要 R 的证明，也无需预先读取关卡目标。']
])
const origins=blocks([
  ['元件来源','除了基础规则，玩家能取用的每个元件都来自自己完成的任务。每件作品都有明确的输入和输出，都能追溯到原来的接线。'],
  ['01　基础规则','直接引入语言操作、构造器和消去规则。排中律标为经典原则，检验实例只核对指定对象。题目提供的假设、外部引理和数据仅供当前任务使用。'],
  ['02　构造','从零取一次后继，就得到可以独立取用的常量一。依赖某组输入的构造只保留为解法，换题时要重新接入输入。'],
  ['03　定义','给出参数与计算要求。布尔函数检查全部分支，递归函数检查起点和递推式。后面调用时，具体输入会经过档案中保存的线路。'],
  ['04　定理','完整证明可以封装为推理规则。取左、取右、等式对称性和强归纳都先有证明，再有元件。条件推导、归约与未完成的子目标保留原有范围。'],
  ['05　带到下一题','完整通关后，元件进入后续允许使用它的关卡。只在特定题面中引用的结果会作为「成果」卡片出现，同一关也可以逐步引用。点击「前置成果」能看到自己的原解法。'],
  ['公理单独标记','排中律、选择公理等需要显示实际来源。若某个结论由已有公理推导，展示推导链。证明详情同时列出直接和间接使用的公理。'],
  ['封装示例 · 交换合取','证明 (P ∧ Q) → (Q ∧ P) 后，将 P、Q 抽象为参数。后续可直接输入合取证据得到交换后的结论，也可展开原证明。'],
  ['定义示例 · 单射','对 f ∶ A → B，定义 Injective(f) ≔ ∀ x y ∶ A, f(x) = f(y) → x = y。证明恒等函数是单射时，展开定义后即可看出所需的条件句。']
])
const automation=group('自动化成长路线','自动化与数学知识同步积累。先封装重复证明，再让工具生成可检查的证明项。以下能力按系列规划。')+[
  '封装已证定理，复用重复出现的证明结构。',
  '自动计算、递归求值与简单等式化简。',
  '整除判定、最大公约数计算与素数判定。',
  '按结合律和交换律整理表达式，建立多项式规范化工具。',
  '组合不等式推导与极限规则，保留每一步所需条件。',
  '组合微分规则，化简复数与代数表达式。',
  '在满足收敛条件时复用积分变换和求和公式。',
  '检索和复用大规模引理，逐步建立证明搜索。',
  '由 AI 提出候选引理与证明，再进行独立核验。'
].map((text,i)=>group(pad(i+1)+'　'+series[i].title,text+jump(i+1,'查看系列 ›'))).join('')+
  group('验收条件','自动化必须生成可验证的证明项，或使用经过验证的计算规则。展示未解决的子目标和公理依赖。搜索结果、数值实验和 AI 输出本身不能作为通关凭据。')
const workshop=blocks([
  ['00　证明工坊 · Workshop','规划中的独立自由探索区，贯穿整个游戏，不计入九个数学系列，也不作为主线前置。'],
  ['自由拼装工作台','可使用当前档案拥有的全部知识，自行设置上下文、假设和目标，尝试不同的证明。教学关继续遵守各自的知识边界。'],
  ['自定义定义、定理与元件','声明函数或谓词，写出定义，提出猜想。证明核验通过后，将带参数的定理封装为元件并存入本档案数学库。'],
  ['数学库与证明依赖图','按对象、定义、定理或工具检索。沿依赖图检查前置结果和公理来源，修改定义时标出需要重新验证的证明。'],
  ['自动化工具编辑器','将反复出现的推理编排为规则，在不同目标上试运行，检查生成的证明和剩余子目标。'],
  ['Lean 代码查看与导出','参考答案及其前置声明可以整包导出，在指定版本的 Lean 中复核。个人接线提供代码预览与证明图，仍由游戏内类型检查器判定。'],
  ['自定义关卡与证明验证','设置多段任务、测试案例与元件限制。教学关需提供可验证的参考方案。研究问题可以保持开放，不能据此授予未经证明的定理。']
])
const progression=blocks([
  ['关卡角色与必做范围',[
    ['探索、学习与制作 · 主线','每一关聚焦一个新知识点。同关的任务从具体例子过渡到一般构造或证明。每个系列按任务数计算，主线占三至四成。'],
    ['★ 独立挑战 · 支线','数学基础与算术每章保留独立挑战。玩家从空白画布出发，自己决定定义、见证或证明的中间步骤。'],
    ['综合练习 · 支线','用已经学过的知识解决新问题。先在熟悉的条件下应用，再增加分支、改变假设或要求完整证明。'],
    ['★ 阶段挑战','用一关综合检验此前学过的知识，留给玩家选择证明策略、见证或中间结论。'],
    ['★ 元件拓展','让玩家把熟悉的元件用在新情境中。换一组数、重复接线或单纯增加步数都不加星。'],
    ['里程碑与研究','里程碑记录重要数学成果。选定一条证明路线后，可从地图找到所需成果的来源。']
  ].map(x=>row(...x)).join('')],
  ['按知识依赖解锁','章节顺序给出建议路线。只要求已学的基础教学和实际用到的成果。多任务关卡按顺序逐段验证，完成全部任务才算通关。'],
  ['支线与多解','所有支线都可以跳过。通关后可以直接继续主线，或选择本章已解锁的支线。跳过会保留接线和已完成的任务。其他支线可能需要这里的成果，主线始终有独立的通关路线。'],
  ['验收与参考答案','允许任何满足限制的正确证明。同一套接线要通过全部条件。观察只显示实例，提交还会检查所有有限输入、符号恒等式或一般递推步骤。证明任务验证题面上的推导，附加案例供参考答案核验。展开子目标的练习单独标明，不能当作完整定理。'],
  ['示例 · 两种合法证明','从 P ∧ Q 证明 Q ∨ R，可以直接取右再用「补充右支」，也可以先交换合取、取左再用「补充右支」。第二种解法使用支线奖励，第一种始终可用。'],
  ['教学文案','引言介绍知识背景，任务只说明当前题面的目标。解题步骤放在分级提示里，结语用于总结、拓展或指向百科，没有新增内容时可省略。']
])

const verification=
  group('当前阶段 · 参考答案离线核验','<p>玩家在画布上操作，游戏根据当前题面生成证明图。拖动、缩放和端口位置只影响阅读。改变一条连接才可能改变证明。新版使用独立的档案。每次载入都从玩家提交的接线重建成果。</p>'+
    row('已经实现','类型推断、作用域检查、函数行为检查和 Lean 代码预览共用同一份证明结构。开发者可在「导出本关配置」中下载当前任务所有案例的证明图。')+
    row('参考答案','全部系列的参考接线逐例送交 Lean。新增的接线任务使用 Lean 标准库。基础题库与前沿证明各自固定数学库版本。通关后可查看本题参考源码和公理依赖，开发者可在设置中查看全部章节。')+
    row('我的解法','按档案保存通过的接线，可以搜索、收藏和回看。放入整个元件时使用已验证的接口。取出内部接线会保留局部绑定，去掉原题输入、目标和代换位置，必须在新题中重新验证。')+
    row('高级关验收','「只换一处」练习选择代换位置。内分点可以取中点或三等分点。后续题实际执行玩家提交的函数。')+
    row('玩家接线','游戏实时推断并在本地判定。个人方案尚未送入 Lean，代码预览中的 Q 命名空间和前置声明可在完整源码中查阅。')+
    row('算术路线','从自然数递归建立运算，研究序、整数与有理数，再用强归纳和无穷递降证明 √2 不是有理数。')+
    row('教学边界','Rat 提供最简分子与正分母。玩家定义运算并证明约分的条件、左逆元律与逆元唯一性。清除分母提供通用公式，严格递降由玩家证明。'))+
  group('一条接线怎样成为证明','<p>在 P ∧ Q → Q ∧ P 中，假设 h 同时供左右投影使用。图里只有一个局部引用，两个投影指向同一来源。交换合取的两份证据后，函数抽象封闭 h 的作用域。</p>'+
    '<pre>fun (h : P ∧ Q) => And.intro (And.right h) (And.left h)</pre>'+
    row('图与类型','qed.proof v1 用编号关联输入、规则、局部绑定和目标。缺失输入记为 null，类型表保留共享的待定变量。仅追踪目标实际引用的规则，画布上闲置的元件不算证明依赖。')+
    row('案例与来源','qed.task v1 汇总同一接线的各个案例、关卡限制和衍生元件来源。用稳定关卡和任务编号定位，导出的判定字段仅供诊断。'))+
  group('三项判定分别记录',row('教学目标','检查当前题面的目标、允许的元件和前置知识。展开子目标的练习可以通过，仍须保留未完成的证明。构造题检查各组输入的结果，定义题检查函数的计算规则。')+
    row('数学正确性','完整证明才送交 Lean。由受信课程重建目标和上下文，精化后检查证明项。类型正确的恒等函数不能凭类型通过“应用两次”的任务。')+
    row('依赖与信任','检查实际传递依赖，拒绝占位证明、未许可公理及循环引用。证明对称性时排除直接引用待证定理。构造性关卡须检查间接使用的经典原则。'))+
  group('接入路线与验收',row('本地判定','接线即时检查类型、作用域和任务要求。可用同一张证明图重建推导，改变布局不会改变结论。')+
    row('离线核对','每段内置参考接线生成独立声明。函数定义另验计算规则，实例同时核对证据和反例。展开子目标的练习由后续答案补全。')+
    row('前沿证明','平滑显式公式、精细零点计数和最后一章在同一个前沿工程中核验。终章最终项另由 con-leche 独立复核，检查它所引用的声明。')+
    row('条件与归约','非平滑显式公式保留轮廓估计等前提。谱方法要额外给出能覆盖全部零点的算子。等价命题的双向转换只说明如何把一份证明变成另一份。')+
    row('后续工具','玩家自建数学库、自动化编辑和个人提交的独立 Lean 核验属于后续工具规划。'))+
  group('出现分歧时',list(['游戏通过、Lean 拒绝，先核对题意翻译和作用域，再检查本地规则。保留原始接线与最小反例。','Lean 通过、游戏拒绝，区分明确的教学限制与判定缺陷。符合规则的新解法应加入回归测试。','任何核验失败都应定位到案例和元件。玩家可以继续编辑，技术故障不计作数学错误。']))
const topics=[['语言与教学',language],['元件来源',origins],['自动化路线',automation],['00　证明工坊',workshop],['证明结构与 Lean 接入',verification]]
const guideStart=14+topics.length
const allChapters=guideStart+guideKeys.length
export function directory(){
  return [
    ['设计指南',guideKeys.map((_,i)=>guideStart+i)],
    ['课程规划',[0,allChapters,10,11,12,...topics.map((_,i)=>14+i),13]],
    ['数学系列',series.map(s=>s.id)]
  ]
}
export function pages(lessons){
  const count=series.reduce((n,s)=>n+s.chapters.length,0)
  const byId=new Map(lessons.map(l=>[l.id,l]))
  const tasks=optional=>lessons.reduce((n,l)=>n+(l.optional===optional?l.tasks.length:0),0)
  const ranks=lessons.map(advanced).filter(Boolean)
  const stagesCount=ranks.filter(r=>r.kind==='stage').length
  const masteryCount=ranks.filter(r=>r.kind==='master').length
  const live=new Set(lessons.map(l=>(l.config.series?.id??1)+'/'+l.chapter.id))
  const overview=group('从公理到发现',`<div class="plan-lead"><b>From Axioms to Discovery</b><p>从区分一个命题和它的证明开始，把小证明组成函数，用反例找出缺少的条件，最后审查并重建一条研究证明的关键步骤。</p>
    <div class="plan-stats">${jump('series',series.length+' 个系列')}${jump(allChapters,count+' 个章节')}${jump(10,stages.length+' 个里程碑')}</div></div>`)+
    group('首条主线 · 黎曼猜想',research)+
    group('课程范围',row('当前版本',live.size+' 章 · '+lessons.length+' 关 · '+tasks(false)+' 个主线任务 · '+tasks(true)+' 个支线任务。星标包括 '+masteryCount+' 个独立挑战、'+stagesCount+' 个阶段挑战和 '+(ranks.length-stagesCount-masteryCount)+' 个元件拓展。')+
      row('内容深度','有的关卡从定义开始构造，有的调用已核验的数学库定理，练习它的适用条件和推论。里程碑列出每一步实际要做的事。')+
      row('独立规划','证明工坊、自动化工具和扩展系列不计入这条主线。'))+
    group('复查重点',list(['两个同类型的项是否都能通过？若要求特定的计算，哪一组输入能看出差别？','去掉一个前提时，能否给出真正的反例？给定引理是否确实需要这些条件？','长证明中，已练过的部分可以预先接好。留给玩家的应是见证、方向、依赖关系或作用域的选择。']))+
    group('专题规划',topics.map(([title],i)=>jump(14+i,title+'　›')).join(''))+
    group('主线系列',series.map(s=>jump(s.id,pad(s.id)+'　'+s.title+'　·　'+s.chapters.length+' 章')).join(''))
  const milestones=group('课程里程碑','<p>按实际关卡顺序列出。点击关卡编号，查看它在系列中的位置和需要的知识。</p>')+
    stages.map(([key,title,goal],i)=>{
      const l=lessons.find(l=>l.id===key)
      return '<article class="plan-step"><b>'+pad(i+1)+'</b><div><strong>'+title+'</strong><small>'+
        (levelTags(l))+' · '+l.name+'</small><p>'+goal+'</p></div><button type="button" data-page="'+
        l.config.series.id+'" data-chapter="'+l.chapter.id+'">'+l.number+' ›</button></article>'
    }).join('')+group('终章的证明来源',research)
  const design=group('系列依赖','<p>系列和章节组织教学。实际解锁取决于用到的定义、定理和工具，允许不同领域交叉推进。</p>')+
    [ ['共同基础','数学基础支撑所有系列，算术建立在数学基础之上。'],['并行推进','初等数论、抽象代数和实分析可以交叉学习。'],['复分析','主要依赖抽象代数和实分析。'],['调和分析','主要依赖实分析，与复分析交叉。'],['解析数论','汇合初等数论、抽象代数、实分析、复分析和调和分析。'],['数学前沿','依赖解析数论及所选现代证明路线需要的高级理论。'] ].map(x=>group(...x)).join('')
  const rules=group('内容组织',[
    ['主线战役 · Campaign','围绕重大数学问题展开跨领域路线。'],['系列 · Series','一个相对独立的数学领域。'],['章节 · Chapter','领域中的具体理论专题。'],['关卡 · Level','定义、构造、证明或编程任务。'],['里程碑 · Milestone','具有数学史意义的重大定理或猜想。'],['数学库 · Library','全局共享的定义、定理、证明和自动化工具。']].map(x=>row(...x)).join(''))+
    group('章节教学循环','引入概念 → 构造定义 → 证明性质 → 应用定理 → 建立自动化工具 → 完成章节挑战<p>Introduce → Define → Prove → Apply → Automate → Challenge</p>')+
    group('关卡类型',[
    ['定义 · Definition','定义数学对象。'],['证明 · Proof','完成形式化证明。'],['构造 · Construction','构造满足指定性质的数学对象。'],['反例 · Counterexample','寻找反例并证伪命题。'],['编程 · Programming','编写算法并证明其性质。'],['自动化 · Automation','构建 tactic、证明生成器或自动求解器。'],['综合挑战 · Boss','综合运用此前知识解决重大数学问题。']].map(x=>row(...x)).join(''))+
    group('成长与复用','玩家的成长体现在数学知识、抽象能力与证明自动化能力的积累。已证明的定理、构造的对象和编写的工具将进入数学库，在后续系列和章节中复用。选做奖励可提供其他解法，主线始终保留无需这些奖励的通关路径。')
  return [['课程总览',overview],...series.map(s=>{
    const head=group(pad(s.id)+'　'+s.title+' <small>'+s.en+'</small>',s.goal+(s.id===9?'<p>'+research+'</p>':''))
    const chapters=s.chapters.map((c,i)=>{
      const levels=lessons.filter(l=>(l.config.series?.id??1)===s.id&&l.chapter.id===i+1)
      const stars=levels.filter(starred).length
      const badge=levels.length+' 关'+(stars?' · ★ '+stars:'')
      return '<article><details><summary><b>'+pad(levels[0]?.chapter.number??'—')+'</b><span>'+c.title+'<small>'+c.en+'</small></span><em class="live">'+badge+'</em></summary>'+
        '<ol class="plan-levels">'+levels.map(l=>{
          const rank=advanced(l),tags=levelTags(l)
          const focus=l.config.applies?'应用 '+l.config.applies.map(id=>{
            const source=byId.get(id)
            return source.number+' '+source.config.tutorial
          }).join('、'):l.config.tutorial
          const notes=[focus,rank?.focus].filter(Boolean).map(text=>'<small>'+text+'</small>').join('')
          return '<li>'+l.number+' '+l.name+(rank?' ★':'')+(tags?' · '+tags:'')+notes+'</li>'
        }).join('')+'</ol><strong class="plan-label">知识要点</strong>'+list(c.topics)+'</details></article>'
    }).join('')
    return [pad(s.id)+'　'+s.title,head+chapters+group('系列里程碑',list(s.awards))]
  }),['课程里程碑',milestones],['系列依赖',design],['关卡与课程结构',rules+progression],['扩展系列',group('后续扩展','以下专题独立于黎曼猜想主线，可用于后续战役。开放问题或尚未核验的证明声明只作为研究挑战。')+extensions.map(([cn,en,text])=>group(cn+' <small>'+en+'</small>',text)).join('')],...topics,...guidePages(lessons)]
}
export function mountPlan(d,lessons){
  const root=d.querySelector('section'),book=pages(lessons)
  book.push(['全部章节',book.slice(1,10).map(([,html])=>html).join('')])
  const groups=directory()
  const options=groups.map(([name,ids])=>'<optgroup label="'+name+'">'+ids.map(i=>'<option value="'+i+'">'+book[i][0]+'</option>').join('')+'</optgroup>').join('')
  const nav=groups.map(([name,ids])=>'<strong>'+name+'</strong>'+ids.map(i=>jump(i,book[i][0])).join('')).join('')
  root.innerHTML='<div class="plan-bar"><select aria-label="纲要目录"><option value="" disabled hidden>全局搜索结果</option>'+options+'</select><input type="search" placeholder="搜索设计指南、章节或定理" aria-label="搜索全部纲要"><button type="button" class="plan-toggle">全部展开</button></div><div class="plan-layout"><nav aria-label="纲要目录">'+nav+'</nav><main aria-label="纲要正文" tabindex="0"></main></div>'
  const main=root.querySelector('main'),search=root.querySelector('input'),select=root.querySelector('select'),toggle=root.querySelector('.plan-toggle')
  const marked=new Set()
  const scroll=new Map(),opened=new Map()
  let page=guideStart,filtering=false
  const normalize=s=>s.normalize('NFKD').replace(/[\s\p{M}]/gu,'').toLowerCase().replaceAll('zeta','ζ')
  function update(){
    const details=[...main.querySelectorAll('details')]
    toggle.hidden=!details.length
    toggle.textContent=details.every(x=>x.open)?'全部折叠':'全部展开'
  }
  function remember(){
    if(filtering)return
    scroll.set(page,main.scrollTop)
    opened.set(page,[...main.querySelectorAll('details')].map(x=>x.open))
  }
  function render(){
    const q=normalize(search.value)
    filtering=!!q
    select.value=q?'':page
    root.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-pressed',!q&&+b.dataset.page===page))
    main.replaceChildren()
    if(!q){
      main.innerHTML=book[page][1]
      main.querySelectorAll('details').forEach((x,i)=>x.open=!!opened.get(page)?.[i])
      if(page>=guideStart&&page<allChapters){
        const next=page+1<allChapters?page+1:0
        main.insertAdjacentHTML('beforeend','<footer class="gd-footer">'+jump(guideStart,'回到宣言')+jump(next,'下一篇　'+book[next][0]+' ›')+'</footer>')
      }
      const active=root.querySelector('nav [aria-pressed=true]')
      if(active?.offsetWidth)active.scrollIntoView({block:'nearest'})
    }else{
      let n=0
      for(const i of groups.flatMap(([,ids])=>ids)){
        if(i===allChapters)continue
        const [title,html]=book[i]
        const box=document.createElement('div')
        box.innerHTML=html
        const matches=[...box.children].filter(a=>normalize(title+' '+a.textContent).includes(q))
        if(!matches.length)continue
        n+=matches.length
        main.insertAdjacentHTML('beforeend','<div class="plan-result">'+jump(i,title+'　›')+'</div>')
        main.append(...matches)
      }
      main.querySelectorAll('details').forEach(x=>x.open=true)
      const status=document.createElement('p')
      status.setAttribute('role','status')
      status.textContent=n?'找到 '+n+' 条相关内容':'没有匹配内容，请尝试其他关键词。'
      main.prepend(status)
    }
    syncReview(main,marked)
    update()
    main.scrollTop=q?0:scroll.get(page)??0
  }
  function goto(i,fromStart=false){
    if(!book[i])return
    remember()
    if(page===i||filtering||fromStart)scroll.delete(i)
    page=i
    search.value=''
    render()
    main.focus({preventScroll:true})
  }
  root.addEventListener('click',e=>{
    const b=e.target.closest('button')
    if(!b)return
    if(b.dataset.page==='series'){
      if(search.value)goto(0)
      main.lastElementChild.scrollIntoView({block:'start'})
    }else if(b.dataset.page){
      goto(+b.dataset.page,!!b.closest('.gd-footer'))
      if(b.dataset.chapter){
        const chapter=main.querySelectorAll('details')[+b.dataset.chapter-1]
        chapter.open=true
        chapter.scrollIntoView({block:'start'})
      }
    }else if(b.dataset.guide)goto(guideStart+guideKeys.indexOf(b.dataset.guide),true)
    else if(b.dataset.result){
      const diagram=b.closest('.gd-figure')
      diagram.querySelectorAll('button').forEach(el=>el.setAttribute('aria-pressed',el===b))
      diagram.querySelector('.gd-preview').innerHTML=projection(b.dataset.result==='Q')
    }else if(b.hasAttribute('data-review-reset')){
      marked.clear()
      syncReview(main,marked)
    }
  })
  root.addEventListener('change',e=>{
    const key=e.target.dataset.check
    if(!key)return
    if(e.target.checked)marked.add(key)
    else marked.delete(key)
    syncReview(main,marked)
  })
  select.onchange=()=>goto(+select.value)
  search.oninput=()=>{remember();render()}
  toggle.onclick=()=>{
    const expand=!!main.querySelector('details:not([open])')
    main.querySelectorAll('details').forEach(x=>x.open=expand)
    update()
  }
  main.addEventListener('toggle',update,true)
  render()
}
