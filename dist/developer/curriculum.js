import {stages} from '../course/landmarks.js'
import {advanced,starred,levelTags} from '../course/advanced.js'
import {slotFormula} from '../ui/dom.js'
import {guidePages,guideKeys,projection,syncReview} from './design-guide.js'
// Series header, goal, milestones, then bilingual chapters and their topics.
export const series=`数学基础|Foundations
掌握形式化语言的基本规则，建立数学推理的基础。
德摩根定律|逻辑等价的传递与替换|双轨归纳
类型与项|Types and Terms|类型、项与类型判断|自然数、整数与字符串|类型名与变量|类型宇宙 Type 与 Type 1|类型检查与类型推断|命题即类型，证明即项|同一命题的不同证明
函数 I|Functions I|函数应用与条件推理|恒等函数与常值函数|函数抽象与嵌套假设|复用同一个前提
函数 II|Functions II|函数的输入与输出|复合函数|分步传参|把函数作为参数和返回值
命题逻辑 I|Propositional Logic I|命题与证明|蕴含与假设|真值常量|否定的定义 ¬P ≡ P → ⊥|逆否推理
命题逻辑 II|Propositional Logic II|合取的真值|合取的引入与消去|从目标反向推理|投影与交换|从一份前提构造两份结果|同时变换两条证据
命题逻辑 III|Propositional Logic III|析取的真值|析取引入|析取消去与分类讨论|德摩根定律
命题逻辑 IV|Propositional Logic IV|等价的两个方向|等价的传递性|从两条单向规则构造等价|合取中的等价替换
谓词与量词|Predicates and Quantifiers|谓词与依赖函数类型|全称引入、全称消去与局部作用域|存在引入与见证构造|主线 · 存在消去与局部见证的使用范围|主线 · 嵌套全称量词与同类量词交换|支线 · ¬(∃ x, P x) ↔ ∀ x, ¬P x|挑战 · 量词顺序与反例，区分 ∀ x, ∃ y 和 ∃ y, ∀ x
等式 I|Equality I|等量代换与替换位置|传递性与对称性|自反性|定义等价与命题等式
等式 II|Equality II|函数保等|跨类型的等式链|由输出恢复输入
经典逻辑|Classical Logic|双重否定引入与构造性推理|排中律与双重否定消去|反证法与构造性否定证明|构造主义与经典逻辑的区别|公理依赖与证明审查|挑战 · 从 ¬(P ∧ Q) 推出 ¬P ∨ ¬Q，标明所用经典原理
集合与关系 I|Sets and Relations I|成员与包含关系|单射、满射与双射|交集与差集|集合的像
集合与关系 II|Sets and Relations II|等价关系|等价类与代表元|映射与等价类
归纳 I|Induction I|布尔值分类|布尔选择函数|取反、合取、析取与半加器|可选值与分类讨论
归纳 II|Induction II|递归与迭代|数学归纳法|奇偶性的递推|不变量、交替归纳与同步归纳

算术|Arithmetic
用自己定义的运算比较、组合和还原数值，再把递归推广到列表和有界记录。
加法交换律与消去律|有理数逆元的唯一性|强归纳与最小元原理
自然数|Natural Numbers|零和后继|前驱与零点判定|循环倒计时|两步归纳
加减与等式|Addition, Subtraction and Equality|迭代加法与二倍|截断减法|零与后继的等式|加法交换律与结合律
相同的部分怎样消去|Cancellation|后继的单射性|加法消去|选择等式方向|从错误的消去中找出缺少的前提
乘法与幂|Products and Powers|乘法与乘方的递推|乘法保等|比较增长量|方格与分层计数
序关系|Ordering|相等判定与大小关系|严格和非严格比较|上下界与区间投影|传递性与反对称性
整数|Integers|自然数之差|正部与负部|相反数与绝对值|整数加法与反射
从整数到分数|From Integers to Fractions|乘积与符号|分子与分母|同一个数的不同表示|非零条件与倒数
乘法与逆元|Multiplication and Inverses|分数乘法|结合律与交换律|左右单位元|约分、逆元与唯一性
通分与仿射变换|Common Denominators and Affine Maps|通分加法与除法|有理数的稠密性|可逆的平移和缩放|常值映射的反例
列表与折叠|Lists and Folds|空表与首项|列表递归与左折叠|长度与总和|由两个统计量重构清单
强归纳与递降|Strong Induction and Descent|用前缀建立强归纳|对更小的下标递归|无穷递降|最小元原理
记录与递归|Tabulation and Recursion|单步读写|已知值与未写入位置|二进制位数|位数上界和溢出

初等数论|Number Theory
从整除见证出发，研究整数分解、同余和素数间隔。
素数无穷定理|算术基本定理|中国剩余定理|二次互反律|Bertrand 猜想
从整除到无穷多素数|From Divisibility to Infinitely Many Primes|整除见证与试除|欧几里得算法与互素消去|最大公约数与最小公倍数|构造超出上界的素数
分解与整数方程|Factorization and Integer Equations|素因子的重数|线性丢番图方程与勾股数|无穷递降|素因子分解的唯一性
同余与二次剩余|Congruences and Quadratic Residues|同余类与模逆元|Euler 判别准则|中国剩余定理|二次互反律
从筛法到素数间隔|Sieving and Prime Gaps|筛法的起点|连续合数|素数计数上界|区间内的素数

抽象代数|Algebra
从可逆操作过渡到代数结构，辨别引理依赖的条件。
Lagrange 定理|群同态基本定理|Galois 对应|根式解的障碍
从可逆映射到群|From Invertible Maps to Groups|有限集与可逆映射|置换和商集|群同态与核|子群的阶
从环到域|From Rings to Fields|零因子与整环|域中的逆元|有限域的乘法群|有序域与特征
多项式与线性变换|Polynomials and Linear Maps|求值与公共因子|重根与导数|核与维数|可逆矩阵和特征向量
对称性与方程的根|Symmetry and Roots|特征标与正交关系|分裂域|Galois 对应|根式可解性

实分析|Real Analysis
把误差、邻域和极限写成可逐个检验的条件，再讨论实数中的运算和逼近。
√2 的无理性|Bolzano–Weierstrass 定理|微积分基本定理|调和级数发散
实数与极限|Real Numbers and Limits|完备性与上下确界|误差和起点的量词顺序|极限唯一性|Cauchy 列
平方根与无穷递降|Square Roots and Descent|平方的奇偶性|缩小候选分母|最小反例|有理数嵌入与实平方根
开集、闭集与对角线|Open Sets, Closed Sets and Diagonalization|开球与闭集|聚点与收敛子列|对角线构造|不可数性
连续与微分|Continuity and Differentiation|误差与邻域|导数与链式法则|介值定理与 Rolle 定理|Taylor 余项
积分与原函数|Integration and Antiderivatives|面积与区间|积分的可加性|反常积分|微积分基本定理
从收敛到逐项运算|Convergence and Termwise Operations|调和级数与交错级数|收敛半径与边界|一致收敛|逐项积分与求导

复分析|Complex Analysis
比较一点复可微与邻域全纯，用解析性、积分与奇点研究零点。
恒等定理|代数基本定理|留数定理|Rouché 定理
复平面与复指数|The Complex Plane and Exponential|实部、虚部与共轭|模与辐角|指数的周期性|对数主值
从复可微到路径积分|From Differentiability to Contour Integration|方向导数与复线性|在一点复可微与邻域全纯|路径积分与区域中的洞|Cauchy 积分公式
恒等定理与多项式的根|The Identity Theorem and Polynomial Roots|局部展开与连通性|Liouville 定理|代数基本定理|最大模原理
从奇点到零点计数|From Singularities to Counting Zeros|可去奇点|Laurent 展开与留数|重数和零点计数|边界扰动

调和分析|Harmonic Analysis
将信号分解为不同频率，比较采样信息和连续变换。
Fourier 反演|Poisson 求和公式|Theta 变换
频率与重建|Frequencies and Reconstruction|周期与平移|正交性与系数|重建与采样混叠|能量与相位
傅里叶变换与反演|Fourier Transform and Inversion|积分变换|卷积与滤波|高斯函数|反演的可积性条件
格点和与特殊函数|Lattice Sums and Special Functions|Poisson 求和公式|高斯格点和与 Jacobi 函数|Mellin 变换|Gamma 函数

解析数论|Analytic Number Theory
把算术函数编码成级数，研究乘积、极点和零点如何影响素数计数。
Euler 乘积公式|巴塞尔问题|ζ 函数的函数方程|Dirichlet 算术级数素数定理|素数定理
算术函数与反演|Arithmetic Functions and Inversion|积性与完全积性|Möbius 函数|素数幂权重|约数和与反演
从级数到素数乘积|From Series to Prime Products|Dirichlet 级数|绝对收敛及边界|Euler 乘积|平方倒数和与 ζ(2)
极点、特征标与函数方程|Poles, Characters and Functional Equations|解析延拓与极点|特征标和 L 函数|函数方程与零点反射|极点消去
从素数计数到显式公式|From Prime Counting to Explicit Formulae|带权计数|Ikehara 定理与分部求和|Perron 反演|平滑和与零点贡献
零点分布|Distribution of Zeros|平凡零点与非平凡零点|位置与重数|统一的计数上界|Riemann–von Mangoldt 公式

数学前沿|The Frontier
辨别有限证据、条件归约和完整证明的范围，追踪终章用到的每条结论。
Hardy 定理|Weil 判据|黎曼猜想的形式化证明
临界线与对称反例|Critical Line and Symmetry|零点反射与实部界|Hardy 定理|对称性不足以推出全部零点的位置
判据与有限检验|Criteria and Finite Checks|等价判据与循环推理|误差项|公理依赖审查|有限样本的局限
零点的谱解释|Spectral Interpretations|谱模型的覆盖条件|理想与零点|平移不变的间距|条件推导的范围
黎曼猜想的形式化证明|A Formal Proof of the Riemann Hypothesis|误差界与单侧判据|剩余类和加权求和|为任意素数构造统一的估计规则|从无零点判据到 ζ 的右界|函数方程与非平凡零点|闭合证明项与独立复核`.split('\n\n').map((block,i)=>{
  const [header,goal,awards,...rows]=block.split('\n')
  const [title,en]=header.split('|')
  return {id:i+1,title,en,goal,awards:awards.split('|'),chapters:rows.map(row=>{
    const [title,en,...topics]=row.split('|')
    return {title,en,topics}
  })}
})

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
  ['01　基础规则','直接引入语言操作、标准构造器、投影和消去规则。排中律标为经典原则，检验实例只核对指定对象。题目提供的假设、外部引理和数据仅供当前任务使用。'],
  ['02　构造','从零取一次后继，就得到可以独立取用的常量一。依赖某组输入的构造只保留为解法，换题时要重新接入输入。'],
  ['03　定义','给出参数与计算要求。布尔函数检查全部分支，递归函数检查起点和递推式。后面调用时，具体输入会经过档案中保存的线路。'],
  ['04　定理','完整证明可以封装为推理规则。取左、取右、等式对称性和强归纳都先有证明，再有元件。条件推导、归约与未完成的子目标保留原有范围。'],
  ['05　带到下一题','完整通关后，元件进入后续允许使用它的关卡。只在特定题面中引用的结果会作为「成果」卡片出现，同一关也可以逐步引用。展开「元件源头索引」可从当前解法查到实际用过的元件、题设和基础规则。'],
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
    ['探索、学习与制作 · 主线','每一关聚焦一个新知识点。同关的任务从具体例子过渡到一般构造或证明。最后几段主线把各处的成果汇入中心。'],
    ['综合练习 · 支线','用已经学过的知识解决新问题。有些关卡从空白画布开始，由玩家自己决定定义、见证或证明的中间步骤。'],
    ['★ 阶段挑战','用一关综合检验此前学过的知识，留给玩家选择证明策略、见证或中间结论。'],
    ['★ 元件拓展','让玩家把熟悉的元件用在新情境中。换一组数、重复接线或单纯增加步数都不加星。'],
    ['里程碑与研究','里程碑记录重要数学成果。选定一条证明路线后，可从地图找到所需成果的来源。']
  ].map(x=>row(...x)).join('')],
  ['沿相邻关卡前进','同关的任务逐一完成，最后一题通过才算通关。边界上的结点指向下一关。一个出口继续主线，另一个出口可通往运用这组知识的支线。'],
  ['支线与多解','走主线时，所有支线都可以跳过。支线依次推进，随时可以回到主线。用选做元件解决别处的题目时，解法会记下所用的元件和来源。'],
  ['验收与参考答案','允许任何满足限制的正确证明。同一套接线要通过全部条件。观察只显示实例，提交还会检查所有有限输入、符号恒等式或一般递推步骤。证明任务验证题面上的推导，附加案例供参考答案核验。展开子目标的练习单独标明，不能当作完整定理。'],
  ['示例 · 复用与分工','先从 P ∧ Q 取出 P 和 Q，再把同一个前提交给两条规则。做出同时处理合取两侧的元件后，在支线上用它把两份结果变成一张回执。'],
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
  const ranks=lessons.filter(starred)
  const stagesCount=ranks.filter(l=>advanced(l)?.kind!=='extension').length
  const stops=stages.filter(([id])=>byId.has(id))
  const live=new Set(lessons.map(l=>(l.config.series?.id??1)+'/'+l.chapter.id))
  const overview=group('从公理到发现',`<div class="plan-lead"><b>From Axioms to Discovery</b><p>从区分一个命题和它的证明开始，把小证明组成函数，用反例找出缺少的条件，最后审查并重建一条研究证明的关键步骤。</p>
    <div class="plan-stats">${jump('series',series.length+' 个系列')}${jump(allChapters,count+' 个章节')}${jump(10,stops.length+' 个里程碑')}</div></div>`)+
    group('首条主线 · 黎曼猜想',research)+
    group('课程范围',row('当前版本',live.size+' 章 · '+lessons.length+' 关 · '+tasks(false)+' 个主线任务 · '+tasks(true)+' 个支线任务。星标包括 '+stagesCount+' 个阶段挑战和 '+(ranks.length-stagesCount)+' 个元件拓展。')+
      row('内容深度','有的关卡从定义开始构造，有的调用已核验的数学库定理，练习它的适用条件和推论。里程碑列出每一步实际要做的事。')+
      row('独立规划','证明工坊、自动化工具和扩展系列不计入这条主线。'))+
    group('复查重点',list(['两个同类型的项是否都能通过？若要求特定的计算，哪一组输入能看出差别？','去掉一个前提时，能否给出真正的反例？给定引理是否确实需要这些条件？','长证明中，已练过的部分可以预先接好。留给玩家的应是见证、方向、依赖关系或作用域的选择。']))+
    group('专题规划',topics.map(([title],i)=>jump(14+i,title+'　›')).join(''))+
    group('主线系列',series.map(s=>jump(s.id,pad(s.id)+'　'+s.title+'　·　'+s.chapters.length+' 章')).join(''))
  const milestones=group('课程里程碑','<p>按实际关卡顺序列出。点击关卡编号，查看它在系列中的位置和需要的知识。</p>')+
    stops.map(([key,title,goal],i)=>{
      const l=lessons.find(l=>l.id===key)
      return '<article class="plan-step"><b>'+pad(i+1)+'</b><div><strong>'+title+'</strong><small>'+
        (levelTags(l))+' · '+l.name+'</small><p>'+goal+'</p></div><button type="button" data-page="'+
        l.config.series.id+'" data-chapter="'+l.chapter.id+'">'+l.number+' ›</button></article>'
    }).join('')+group('终章的证明来源',research)
  const design=group('系列路径','<p>主线逐步走向地图中心的黎曼猜想。沿途可以转入支线。远处关卡用到的结论可从解法里的元件源头索引查阅。</p>')+
    [ ['数学基础','先做出函数与逻辑元件，再处理量词、等式和归纳。'],['算术','从递归做出运算，沿比较、分数与列表练习定义和证明。'],['初等数论与抽象代数','把整除、等价关系和可逆性用于素数、群与多项式。'],['实分析与复分析','从实数的完备性出发，回访平方根，再研究极限、可微性和零点。'],['调和分析与解析数论','把频率与重建、级数和乘积一起用于素数计数。'],['数学前沿','先检验判据和反例，再将单侧估计与反射对称性合成两侧界。'] ].map(x=>group(...x)).join('')
  const rules=group('内容组织',[
    ['主线战役 · Campaign','围绕重大数学问题展开跨领域路线。'],['系列 · Series','一个相对独立的数学领域。'],['章节 · Chapter','领域中的具体理论专题。'],['关卡 · Level','定义、构造、证明或编程任务。'],['里程碑 · Milestone','具有数学史意义的重大定理或猜想。'],['数学库 · Library','全局共享的定义、定理、证明和自动化工具。']].map(x=>row(...x)).join(''))+
    group('章节教学循环','引入概念 → 构造定义 → 证明性质 → 应用定理 → 建立自动化工具 → 完成章节挑战<p>Introduce → Define → Prove → Apply → Automate → Challenge</p>')+
    group('关卡类型',[
    ['定义 · Definition','定义数学对象。'],['证明 · Proof','完成形式化证明。'],['构造 · Construction','构造满足指定性质的数学对象。'],['反例 · Counterexample','寻找反例并证伪命题。'],['编程 · Programming','编写算法并证明其性质。'],['自动化 · Automation','构建 tactic、证明生成器或自动求解器。'],['综合挑战 · Boss','综合运用此前知识解决重大数学问题。']].map(x=>row(...x)).join(''))+
    group('成长与复用','玩家的成长体现在数学知识、抽象能力与证明自动化能力的积累。已证明的定理、构造的对象和编写的工具将进入数学库，在后续系列和章节中复用。选做奖励可提供其他解法，主线始终保留无需这些奖励的通关路径。')
  return [['课程总览',overview],...series.map(s=>{
    const head=group(pad(s.id)+'　'+s.title+' <small>'+s.en+'</small>',s.goal+(s.id===9?'<p>'+research+'</p>':''))
    const groups=new Map()
    for(const l of lessons)if((l.config.series?.id??1)===s.id){
      if(!groups.has(l.chapter.id))groups.set(l.chapter.id,[])
      groups.get(l.chapter.id).push(l)
    }
    const chapters=[...groups.values()].map(levels=>{
      const {title}=levels[0].chapter
      const c=s.chapters.find(item=>item.title===title)??{title,en:'',topics:levels.map(l=>l.name)}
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
          return '<li>'+l.number+' '+l.name+(starred(l)?' ★':'')+(tags?' · '+tags:'')+notes+'</li>'
        }).join('')+'</ol><strong class="plan-label">知识要点</strong>'+list(c.topics)+'</details></article>'
    }).join('')
    return [pad(s.id)+'　'+s.title,head+chapters+group('系列里程碑',list(s.awards))]
  }),['课程里程碑',milestones],['系列路径',design],['关卡与课程结构',rules+progression],['扩展系列',group('后续扩展','以下专题独立于黎曼猜想主线，可用于后续战役。开放问题或尚未核验的证明声明只作为研究挑战。')+extensions.map(([cn,en,text])=>group(cn+' <small>'+en+'</small>',text)).join('')],...topics,...guidePages(lessons)]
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
