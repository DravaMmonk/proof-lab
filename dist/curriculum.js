// Series header, goal, milestones, then bilingual chapters and their topics.
export const series=`数学基础|Foundations
掌握形式化语言的基本规则，建立数学推理的基础。
德摩根定律（De Morgan’s Laws）|经典逻辑基本原理的等价性
类型与项|Types and Terms|类型、项与类型判断|类型宇宙|类型检查|命题即类型
函数|Functions|函数类型|Lambda 抽象|函数应用与复合|依赖函数类型|柯里化
命题逻辑|Propositional Logic|真与假|合取、析取、蕴含、否定|逻辑等价|引入规则与消去规则|前向推理与后向推理
谓词逻辑|Predicate Logic|谓词|全称量词与存在量词|见证构造|量词之间的转换
等式|Equality|自反性、对称性、传递性|等式替换|函数保等（Congruence）|定义等价（Definitional Equality）|命题等式（Propositional Equality）
归纳类型|Inductive Types|类型构造器|数据构造器|模式匹配|递归原理|归纳原理
经典逻辑|Classical Logic|排中律|双重否定消去|反证法|构造主义与经典逻辑的区别|公理依赖

算术|Arithmetic
从归纳类型出发，构建基本数字系统及其运算规则。
自然数算术基本性质|有理数域的构造|√2 的无理性
自然数|Natural Numbers|零与后继（Zero 与 Successor）|Peano 算术|自然数递归|数学归纳法
算术运算|Arithmetic Operations|加法与乘法|自然数截断减法|乘方|交换律、结合律、分配律|单位元与消去律
序关系|Order|大于、小于与相等|偏序与全序|单调性|良序原理
整数|Integers|整数的构造|正数与负数|加法逆元|整数运算|绝对值
有理数|Rational Numbers|分数的构造|等价关系|有理数运算|乘法逆元|有理数的稠密性
高级归纳|Advanced Induction|强归纳法|结构归纳法|良基递归|终止性证明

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
Lagrange 定理|群同态基本定理|Galois 理论基本定理|Abel–Ruffini 定理（扩展挑战）
集合与关系|Sets and Relations|集合运算|等价关系|商集|单射、满射与双射|有限集合与基数
群|Groups|半群与幺半群|群与阿贝尔群|子群|群同态|正规子群与商群
环|Rings|环与交换环|整环|理想|商环|环同态
域|Fields|域的基本性质|有限域|有序域|域同态
多项式|Polynomials|多项式构造与运算|多项式求值|根与因子|不可约多项式|形式导数
线性代数|Linear Algebra|向量空间|线性映射|基与维数|矩阵|行列式|特征值与特征向量
特征标|Characters|群特征标|有限阿贝尔群的对偶|特征标正交关系|Dirichlet 特征标
域扩张|Field Extensions|代数扩张|超越扩张|分裂域|Galois 群|Galois 对应

实分析|Real Analysis
建立描述连续性、无限过程和极限的严格数学语言。
调和级数发散|Bolzano–Weierstrass 定理|微积分基本定理|巴塞尔问题（Basel Problem）|Cantor 不可数性定理（扩展挑战）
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
解析函数|Analytic Functions|Taylor 展开|恒等定理|最大模原理|Liouville 定理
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
显式公式|Explicit Formulae|Perron 公式|von Mangoldt 显式公式|素数分布与 ζ 函数零点|素数计数误差项
零点分布|Zero Distribution|平凡零点与非平凡零点|临界带与临界线|Riemann–von Mangoldt 零点计数公式|Hardy 定理|零点密度估计|无零点区域

数学前沿|The Frontier
从经典数学理论进入现代研究，探索并最终尝试完成黎曼猜想的形式化证明。
黎曼猜想（Riemann Hypothesis） · 开放研究目标
临界带|The Critical Strip|非平凡零点的分布范围|临界带边界的零点排除|临界线上的零点|零点对称性
等价命题|Equivalent Formulations|黎曼猜想的标准陈述|素数分布误差界|Li 判别准则|其他等价命题
现代研究方法|Modern Approaches|现代解析数论|谱理论|代数数论|随机矩阵理论|不同证明路线的探索
AI 辅助数学发现|AI-assisted Discovery|AI 生成的数学证明|非形式化证明与形式化证明|证明依赖分析|核心引理重构|公理依赖审查|独立证明验证
最终猜想|The Final Hypothesis|整合此前解锁的数学理论|完成核心证明模块|构造最终证明项|由可信证明内核验证最终结果`.split('\n\n').map((block,i)=>{
  const [header,goal,awards,...rows]=block.split('\n')
  const [title,en]=header.split('|')
  return {id:i+1,title,en,goal,awards:awards.split('|'),chapters:rows.map(row=>{
    const [title,en,...topics]=row.split('|')
    return {title,en,topics}
  })}
})

const stages=[[1,'德摩根定律'],[2,'√2 的无理性'],[3,'素数无穷定理'],[3,'算术基本定理'],[3,'Bertrand 猜想'],[3,'二次互反律'],[4,'Galois 理论基本定理'],[5,'微积分基本定理'],[5,'巴塞尔问题',7],[6,'代数基本定理'],[6,'留数定理'],[7,'Poisson 求和公式'],[8,'Euler 乘积公式'],[8,'Dirichlet 算术级数素数定理'],[8,'ζ 函数的函数方程'],[8,'素数定理'],[8,'von Mangoldt 显式公式'],[8,'Hardy 定理'],[9,'黎曼猜想 · 开放研究目标']]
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
const research='黎曼猜想断言，黎曼 ζ 函数的所有非平凡零点都位于临界线 Re(s) = ½ 上。最终章节将依据可靠核验的研究证明调整。在此之前，它作为开放研究目标，不设预定答案，也不阻挡通关。'
const row=(title,body)=>'<div class="plan-row"><strong>'+title+'</strong><div>'+body+'</div></div>'
const group=(title,body)=>'<article><h3>'+title+'</h3>'+body+'</article>'
export function pages(lessons){
  const count=series.reduce((n,s)=>n+s.chapters.length,0)
  const optional=lessons.filter(l=>l.optional).length
  const live=new Set(lessons.map(l=>(l.config.series?.id??1)+'/'+l.chapter.id))
  const overview=group('从公理到发现',`<div class="plan-lead"><b>From Axioms to Discovery</b><p>玩家从类型、逻辑规则和公理出发，用 Lean 风格的形式化语言定义数学对象、证明定理、构建自动化工具，最终进入开放研究。</p>
    <div class="plan-stats">${jump('series',series.length+' 个系列')}${jump(14,count+' 个章节')}${jump(10,stages.length+' 个里程碑')}</div></div>`)+
    group('首条主线 · 黎曼猜想',research)+
    group('开发范围',row('当前版本',live.size+' 章 · '+(lessons.length-optional)+' 个主线关 · '+optional+' 个挑战关。上线关卡按当前配置统计，章节中的知识点为规划范围。')+
      row('建议 MVP','数学基础、算术与初等数论的基础章节。首个大型 Boss 为素数无穷定理。')+
      row('规划状态','初稿汇总为 65 章，逐项列出 '+count+' 章。目录按明细计数。后续根据证明内核的表达能力、数学库规模、学习成本和真实证明依赖调整。'))+
    group('主线系列',series.map(s=>jump(s.id,pad(s.id)+'　'+s.title+'　·　'+s.chapters.length+' 章')).join(''))
  const milestones=group('主线里程碑','<p>按规划阶段排列。选择系列名称可跳转查看章节。</p>')+
    stages.map(([id,title,other],i)=>'<article class="plan-step"><b>'+pad(i+1)+'</b><strong>'+title+'</strong><div>'+[id,other].filter(Boolean).map(n=>jump(n,series[n-1].title)).join('')+'</div></article>').join('')+group('开放研究',research)
  const design=group('系列依赖','<p>系列和章节组织教学。实际解锁取决于用到的定义、定理和工具，允许不同领域交叉推进。</p>')+
    [ ['共同基础','数学基础支撑所有系列，算术建立在数学基础之上。'],['并行推进','初等数论、抽象代数和实分析可以交叉学习。'],['复分析','主要依赖抽象代数和实分析。'],['调和分析','主要依赖实分析，与复分析交叉。'],['解析数论','汇合初等数论、抽象代数、实分析、复分析和调和分析。'],['数学前沿','依赖解析数论及所选现代证明路线需要的高级理论。'] ].map(x=>group(...x)).join('')
  const rules=group('内容组织',[
    ['主线战役 · Campaign','围绕重大数学问题展开跨领域路线。'],['系列 · Series','一个相对独立的数学领域。'],['章节 · Chapter','领域中的具体理论专题。'],['关卡 · Level','定义、构造、证明或编程任务。'],['里程碑 · Milestone','具有数学史意义的重大定理或猜想。'],['数学库 · Library','全局共享的定义、定理、证明和自动化工具。']].map(x=>row(...x)).join(''))+
    group('章节教学循环','引入概念 → 构造定义 → 证明性质 → 应用定理 → 建立自动化工具 → 完成章节挑战<p>Introduce → Define → Prove → Apply → Automate → Challenge</p>')+
    group('关卡类型',[
    ['定义 · Definition','定义数学对象。'],['证明 · Proof','完成形式化证明。'],['构造 · Construction','构造满足指定性质的数学对象。'],['反例 · Counterexample','寻找反例并证伪命题。'],['编程 · Programming','编写算法并证明其性质。'],['自动化 · Automation','构建 tactic、证明生成器或自动求解器。'],['综合挑战 · Boss','综合运用此前知识解决重大数学问题。']].map(x=>row(...x)).join(''))+
    group('成长与复用','玩家的成长体现在数学知识、抽象能力与证明自动化能力的积累。已证明的定理、构造的对象和编写的工具将进入数学库，在后续系列和章节中复用。挑战奖励可提供其他解法，主线始终保留无需这些奖励的通关路径。')
  return [['总览',overview],...series.map(s=>{
    const head=group(pad(s.id)+'　'+s.title+' <small>'+s.en+'</small>',s.goal+(s.id===9?'<p>'+research+'</p>':''))
    const chapters=s.chapters.map((c,i)=>{
      const levels=lessons.filter(l=>(l.config.series?.id??1)===s.id&&l.chapter.id===i+1)
      const badge=levels.length?'已上线 '+levels.length+' 关':'规划中'
      return '<article><details><summary><b>'+pad(i+1)+'</b><span>'+c.title+'<small>'+c.en+'</small></span><em class="'+(levels.length?'live':'')+'">'+badge+'</em></summary>'+
        (levels.length?'<p>现有关卡 · '+levels.map(l=>l.number+' '+l.name+(l.optional?' ★':'')).join('、')+'</p>':'')+list(c.topics)+'</details></article>'
    }).join('')
    return [pad(s.id)+'　'+s.title,head+chapters+group('系列里程碑',list(s.awards))]
  }),['主线里程碑',milestones],['系列依赖',design],['设计原则',rules],['扩展系列',group('后续扩展','以下专题独立于黎曼猜想主线，可用于后续战役。开放问题或尚未核验的证明声明只作为研究挑战。')+extensions.map(([cn,en,text])=>group(cn+' <small>'+en+'</small>',text)).join('')]]
}
export function mountPlan(d,lessons){
  const root=d.querySelector('section'),book=pages(lessons)
  book.push(['全部章节',book.slice(1,10).map(([,html])=>html).join('')])
  const order=[0,14,10,11,12,13,...series.map(s=>s.id)]
  root.innerHTML='<div class="plan-bar"><select aria-label="纲要目录"><option value="" disabled hidden>全局搜索结果</option>'+order.map(i=>'<option value="'+i+'">'+book[i][0]+'</option>').join('')+'</select><input type="search" placeholder="搜索全部纲要、定理或知识点" aria-label="搜索全部纲要"><button type="button" class="plan-toggle">全部展开</button></div><div class="plan-layout"><nav aria-label="纲要目录">'+order.map(i=>(i===1?'<strong>系列目录</strong>':'')+jump(i,book[i][0])).join('')+'</nav><main tabindex="0"></main></div>'
  const main=root.querySelector('main'),search=root.querySelector('input'),select=root.querySelector('select'),toggle=root.querySelector('.plan-toggle')
  let page=0
  const normalize=s=>s.normalize('NFKD').replace(/[\s\p{M}]/gu,'').toLowerCase().replaceAll('zeta','ζ')
  function update(){
    const details=[...main.querySelectorAll('details')]
    toggle.hidden=!details.length
    toggle.textContent=details.every(x=>x.open)?'全部折叠':'全部展开'
  }
  function render(){
    const q=normalize(search.value)
    select.value=q?'':page
    root.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-pressed',!q&&+b.dataset.page===page))
    main.replaceChildren()
    if(!q)main.innerHTML=book[page][1]
    else{
      let n=0
      for(const [i,[title,html]] of book.slice(0,14).entries()){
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
    main.scrollTop=0
    update()
  }
  function goto(i){
    page=i
    search.value=''
    render()
  }
  root.addEventListener('click',e=>{
    const b=e.target.closest('[data-page]')
    if(b?.dataset.page==='series'){
      if(search.value)goto(0)
      main.lastElementChild.scrollIntoView({block:'start'})
    }else if(b)goto(+b.dataset.page)
  })
  select.onchange=()=>goto(+select.value)
  search.oninput=render
  toggle.onclick=()=>{
    const expand=!!main.querySelector('details:not([open])')
    main.querySelectorAll('details').forEach(x=>x.open=expand)
    update()
  }
  main.addEventListener('toggle',update,true)
  render()
}
