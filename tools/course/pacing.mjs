import {wire} from './author.mjs'

// These are task IDs, never array offsets. Keep journal keys and the names of
// checked declarations intact when switching from an example to a general case.
// An example is more useful in the question than as a second bill for
// the same solution. The archived Lean proofs and personal boards keep
// their original IDs. No goal depending on one of these may be removed.
const examples={
  '01-letters':['1','2','退票张数是 3，已售票数的变化是 −3，票面文字是 "3"。负号和引号各改变了什么？'],
  '05-def':['2','1','id(a) 按定义就会算成 a。若把左边换成 id(b)，还需要 a 和 b 的关系。先判断这次能否只靠计算。'],
  '05-refl':['2','3','即使不知道命题 P 是否为真，也能证明 P = P。现在等号两边都写着 f(a)，自反性需要的是哪个项？'],
  '05-places':['1','2','已知 x = y 和 R(x,x)。等式替换可以只改一个位置。把第一次出现的 x 和第二次出现的 x 分开考虑。'],
  '08-conflict':['1','intro','¬¬P 的意思是“拿到 ¬P 就能推出矛盾”。现在手里有一份 P 的证据，怎样交出一条这样的规则？'],
  '07-option':['1','wrap','盒子可以为空，也可以装一件东西。要做一台永远装入原值的机器，需要在收到输入之前交出整个函数。'],
  's3-4-crt':['1','2','8 和 23 除以 3 都余 2，除以 5 都余 3。两数相差 15。对任意互素模数 m、n，怎样说明解恰好在模 mn 意义下唯一？'],
  's4-2-order':['1','agreement','三角形顶点是 0、1、2，中心是 3。旋转依次把 0、1、2 送到 1、2、0，反射固定 0 并交换 1、2。两者都固定中心。找出一个顺序无关的点，再用另一个点排除处处相同。'],
  's4-3-zero':['1','2','在模 6 的环里，2 和 3 都非零，乘积却是零。换到整环，零积只能来自某个零因子。怎样排除其中一种情况？'],
  's4-6-eigen':['1','independent','映射 (x,y) ↦ (2x,3y) 把 (1,0) 变成自身的两倍。判定特征值 2 的特征向量时，方程和非零条件缺一不可。分别删掉一条，会多接受哪些向量？'],
  's5-1-bounds':['1','2','开区间 (0,1) 不含端点，却有上确界 1 和下确界 0。对任意非空且上下有界的实数集，怎样分开使用两份界，并把非空条件交给两边？'],
  's5-5-delta':['1','2','f(x) = 2x 把距离放大一倍。要让输出相距小于 4，输入相距小于 2 就够了。现在误差 e 可以任取，还要保证选出的 δ 严格为正。'],
  's5-8-parity':['1','2','先认出幂级数的和，再用和的唯一性换成函数值。正弦从 x 开始，余弦从 1 开始。把 x 换成 −x，哪一列变号？'],
  's6-1-axes':['1','2','复数由一对实数坐标决定。i 和 −i 的平方都是 −1，但虚部相反。现在只给出 z 的两个坐标，怎样用坐标直接认出 i？'],
  's8-5-character':['1','even','模 4 特征标只看余数，例如 5 和 1 处的值都是 1。相反，2 在模 4 下不可逆。怎样用这一个读数和乘法性推断所有偶数处的值？']
}
function foldExample(level){
  const edit=examples[level.id]
  if(!edit)return
  const [remove,keep,intro]=edit
  const old=level.tasks.find(t=>t.taskId===remove),next=level.tasks.find(t=>t.taskId===keep)
  if(!old||!next||old.creates||old.components.unlock?.length)throw Error('Review example '+level.id)
  level.tasks=level.tasks.filter(t=>t!==old)
  next.intro=intro
  if(old.outro&&!next.outro&&level.tasks.at(-1)===next)next.outro=old.outro
}

const order={
  '03-morgan':['2','1'],
  '04-none':['2','1'],
  '09-quot':['2','warmup','1'],
  'lab-fibres':['3','1','2'],
  'lab-edge':['2','1'],
  'lab-overdraft':['2','1'],
  'lab-fraction':['2','3','1'],
  'lab-inventory':['2','1'],
  's3-1-cancel':['2','1'],
  's3-2-test':['2','1'],
  's4-1-inverse':['2','1'],
  's4-2-kernel':['2','1'],
  's6-5-identity':['1','islands'],
  's8-2-boundary':['2','1'],
  's8-5-twist':['2','1']
}

const transitions={
  '02-pass-id@1':{intro:'规则 k 需要的参数本身是一个函数。怎样把原样返回输入的操作交给它？'},
  '03-morgan@2':{intro:'已知 P 和 Q 都不成立。如果 P ∨ Q 成立，两个分支分别会怎样？'},
  '03-morgan@1':{intro:'反过来，只有一份 ¬(P ∨ Q) 的证明。怎样分别证明 ¬P 和 ¬Q？'},
  '04-none@2':{intro:'假如对任意对象，都能排除它满足条件的可能，还会存在一个例外吗？',
    outro:'一个例外就会同时给出同一对象满足条件和不满足条件的证据。'},
  '04-none@1':{intro:'反过来，如果没有任何例外，能否对每个对象分别证明它不满足条件？',
    outro:'这两个方向都不需要假设对象类型非空，也不需要排中律。'},
  '08-dne@1':{intro:'要从 ¬¬P 推出 P，考虑排中律给出的两种可能。如果拿到 ¬P，能从什么地方得到矛盾？'},
  '09-quot@2':{intro:'商类型把相关的对象视为同一类。已知换代表不会改变 f 的值，怎样把 f 提升为等价类上的函数？'},
  '09-quot@warmup':{intro:'现在检查提升需要的条件。已知两位代表 x 和 y 相关，用 R x y 表示。'},
  '09-quot@1':{intro:'把对一对代表的判断推广到任意一对相关的代表，为提升函数提供完整的相容性证明。'},
  'lab-edge@2':{intro:'自然数退到零就停下。哪一个起点能让先退后进无法回到原位？'},
  'lab-overdraft@2':{intro:'收支的净变化可以小于零。收入与支出各用一个自然数表示，试着把正数、零和负数都拆成这样的一对数。'},
  'lab-fraction@2':{intro:'把两个整数送入「分数」，就得到有理数。自然数中，零和一之间没有别的数。换成有理数会怎样？'},
  'lab-inventory@2':{intro:'只比较两张清单的项数和总和。原清单为空时，新清单应该满足什么条件？'},
  'lab-square-sign@1':{intro:'用等式解释奇数平方的末位。展开平方，把其中能被二整除的部分单独取出。'},
  's3-1-cancel@2':{intro:'互素意味着最大公约数等于 1。Bézout 恒等式可以把 1 表成 d 和 a 的整数组合。把两边乘 b，会得到哪条整除规则？'},
  's3-1-cancel@1':{intro:'去掉互素要求后，从 6 ∣ 4 × n 直接划掉 4 会怎样？找出一个前提成立、结论失败的实例。'},
  's4-2-kernel@2':{intro:'核由映到单位元的元素组成。群同态基本定理给出 G/ker(f) 与 im(f) 的同构。它把哪两个集合的大小联系起来？',
    outro:'每个像点恰好对应一个核的陪集。接下来考察映射不能区分的两个输入。'},
  's5-1-root@1':{intro:'用递降法，我们证明了没有有理数的平方是 2。换成实数，还要交出一个数和它的平方等于 2 的证据。'},
  's5-1-root@2':{intro:'记 ι(q) 为有理数到实数的标准嵌入。若 ι(q) = √2，怎样把实数里的平方等式带回有理数，得到与递降法矛盾的结论？',
    hints:['根号出现两次，两个位置都要换回有理数的像。','先在有理数里得到 q² = 2，再用递降法得到的结论。']},
  's5-3-alternate@1':{hints:['左边用交错级数判别。右边保留否定。','把调和级数发散证明里的 u 换成 v 的绝对值列。']},
  's6-5-identity@1':{intro:'在连通的解析区域内，两个函数只要在一个小邻域上相等，就能推出处处相等。这个小邻域的中心在哪里？',
    outro:'恒等定理用到了区域的连通性。如果把区域分成互不相连的两片，结论还能成立吗？'},
  's6-6-mode@1':{intro:'Laurent 展开允许负整数次幂。在去掉 w 的区域内，只要 n ≠ −1，(z−w)ⁿ 就有单值原函数 (z−w)ⁿ⁺¹/(n+1)，沿闭合路径的积分为零。哪个指数需要单独检查？'},
  's7-4-poisson@1':{intro:'把 f 的所有整数平移相加，得到周期波 F(x) = P(f,x) = ∑ₙ f(x+n)。它的第 n 个 Fourier 系数恰好是 ℱf(n)。画布上已取出 F，哪份证据能保证它的展开收敛？'},
  's7-5-jacobi@1':{intro:'Jacobi 函数 θ(τ) 对 exp(πin²τ) 求和。取 τ = ib 时，两个 i 相乘变成 −1，就得到高斯格点和 Θ(b)。'},
  's8-2-boundary@2':{intro:'系数全为 1 时，绝对值级数就是实指数的 p 级数。检验边界点 s = 1 是否满足收敛的必要条件。'},
  's8-3-euler@1':{objective:'把积性函数的乘积公式两侧分别改写，得到 ζ(s) 的 Euler 乘积。'},
  's8-5-twist@2':{intro:'用 χ(n) 给级数加权就得到 L 级数。非消失定理排除了主特征标与 s = 1 同时出现的情形。在 s = 1 处，该检查哪一个条件？'},
  's8-6-dual@1':{intro:'把高斯函数在整数格点上的值相加，得到 Theta 函数。平移量为零时，变换另一端的余弦权重全为 1。比较这两个格点和，交换两边的核会改变结果吗？'},
  's9-5-epsilon@1':{intro:'比较 √x log²x 和 x 的增长。对每个 ε > 0，要把对数因子吸收到 x^ε 里。“最终”表示存在一道门槛，过了门槛，所有 x 都满足不等式。常数和门槛都可以随 ε 改变。'},
  's9-5-epsilon@2':{outro:'这条归约仍然需要精细的 ψ 误差界。另一条路线从加权余项出发，使用公开证明已经给出的单侧估计。'}
}

export function pace(level){
  foldExample(level)
  const {id,tasks}=level
  const ids=order[id]
  if(ids){
    const next=ids.map(k=>tasks.find(t=>t.taskId===k))
    if(next.includes(undefined)||next.length!==tasks.length||new Set(next).size!==tasks.length)
      throw Error('Invalid task sequence '+id)
    if(id==='lab-overdraft'||id==='lab-fraction'){
      next[0].components.unlock=tasks[0].components.unlock
      tasks[0].components.unlock=[]
    }
    if((level.phase==='master'||id==='03-morgan')&&next.at(-1)!==tasks.at(-1)){
      const last=tasks.at(-1)
      next.at(-1).outro=last.outro
      last.outro=''
    }
    level.tasks=next
  }
  const labels={
    's5-1-root':['算术终关','有理数的递降证明'],
    's5-3-alternate':['上关发散','调和级数发散'],
    's8-3-euler':['上一关的乘积','积性函数的乘积公式'],
    's8-7-ikehara':['上一关的延拓','对数导数的边界延拓']
  }[id]
  if(labels)tasks.flatMap(t=>t.inputs).find(g=>g.label===labels[0]).label=labels[1]
  for(const task of tasks){
    const edit=transitions[id+'@'+task.taskId]
    if(!edit)continue
    const entry=level.encyclopedia
    if(task===level.tasks[0]&&edit.intro&&task.intro&&entry.definition.startsWith(task.intro))
      entry.definition=edit.intro+entry.definition.slice(task.intro.length)
    Object.assign(task,edit)
  }
}

// Leave the new choice to the player. In particular, pre-wire repeated input
// projections, routine outer binders and bookkeeping shared by several goals.
// Nothing here grants a producer's result or completes a target by itself.
const bind=()=>null
const combine=()=>['trans',null,null]
const extract=(a,b)=>[[a,'s0'],[b,'s0'],[a,'s1'],[b,'s1']]
const starters={
  // Leave the witness, rewrite direction and counterexample to choose.
  's3-1-cancel@1':[h=>['app',null,['app',['app',h,null],null]]],
  's3-6-bertrand@1':[['unpack',null,x=>()=>['witness',x,null]]],
  's4-6-eigen@independent':[()=>['app',null,null],()=>['app',null,null],['probe',null],['probe',null]],
  's5-5-ivt@common':[['unpack',null,x=>()=>['witness',x,['pair',null,['pair',null,null]]]]],
  's5-6-rolle@1':[['unpack',null,()=>bind]],
  's5-8-parity@2':[combine(),['subst',null,null]],
  's5-8-differentiate@1':[['unpack','s2',()=>bind]],
  's6-4-path@2':[combine()],
  's6-3-analytic@1':[['unpack',null,()=>bind]],
  's7-1-alias@2':[()=>['unpack',null,null]],
  's7-2-basel@2':[['unpack','s0',()=>()=>['subst',null,['subst',null,null]]],['left','l2'],['right','l2']],
  's8-1-mobius@2':[()=>['unpack','s0',()=>bind]],
  's8-1-invert@unique':[combine(),combine()],
  's8-3-euler@1':[['subst',null,null]],
  's8-8-size@equal':[combine(),combine()],
  's8-9-margin@2':[()=>['unpack',null,x=>()=>['witness',x,['pair',null,null]]],['app',['app',null,null],null]],
  's8-9-window@2':[['unpack',null,x=>p=>['witness',x,['pair',['left',p],()=>()=>()=>null]]],['right','l2']],
  's8-9-rvm@3':[['unpack','s0',x=>()=>['witness',x,()=>()=>null]]],
  's8-9-rvm@4':[['unpack','s2',()=>bind]],

  '03-02@share':[['pair',null,null],['pair',null,null]],
  '03-project@1':[['split','s0',null]],
  'lab-again-twice@1':[['app',null,null],['compose',null,null]],
  'lab-iff-directions@2':[['pair',['compose',null,null],['compose',null,null]]],
  '09-member@subset':[()=>['compose',null,null]],
  '09-relation@1':[['refl',null],null,null,['app','s0','s1']],
  '06-inj@cancel':[()=>()=>bind],
  'lab-switch-proof@2':[['app',['app',['app',null,null],['subst',['symm',null],null]],['subst',['symm',null],null]]],
  's2-1-gap@induct':[()=>['left',['app',['induction',null,()=>()=>null],null]]],
  'lab-shift@1':[m=>['induction',['trans',['zeroRight',['succ',m]],['symm',['congr','s0',['zeroRight',m]]]],
    ()=>()=>['trans',combine(),null]]],
  'lab-swap@1':[m=>['induction',['trans',['zeroRight',m],['symm',['zeroLeft',m]]],
    ()=>()=>['trans',combine(),null]]],
  'lab-merge@1':[['balance',null,null],...extract('credit','debt')],
  'lab-balance@1':[['app',['choose',null,null],null],['subN','s0','s1'],['subN','s1','s0']],
  'lab-cross@1':[['balance',['addNat',null,null],['addNat',null,null]],...extract('credit','debt')],
  'lab-fraction@2':[['ratio',null,null]],
  'lab-fraction@1':[['balance',null,null],['balance',null,null],['balance',null,null]],
  'lab-unit@1':[['ratio',null,null]],
  'lab-product@1':[['ratio',null,null],...extract('topQ','bottomQ')],
  'lab-common@1':[['ratio',null,null],...extract('topQ','bottomQ')],
  'lab-halves@1':[['recur',null,()=>bind]],
  'lab-table@1':[['recur',j=>['app',['choose',['zero'],'s0'],['isZeroB',j]],
    ()=>()=>()=>['app',['choose',null,null],null]]],
  'lab-digits@1':[['earlier',null,()=>bind]],
  's3-2-factor@distinct':[bind,['probe',null],['probe',null]],
  's4-2-order@agreement':[['witness',null,null],bind,['probe',null],['probe',null]],
  's4-3-zero@2':[['app',['either',null,null],null]],
  's4-5-eval@both':[combine(),combine(),['subst',null,null],['subst',null,null]],
  's5-2-threshold@2':[()=>['unpack',null,null]],
  's5-4-cantor@1':[()=>['unpack',null,()=>bind]],
  's5-5-delta@2':[bind],
  's5-8-radius@1':[['witness',null,['subst',null,null]],()=>['app',['probe','s0'],null]],
  's6-5-bounded@1':[bind,['subst',null,['subst',null,null]]],
  's7-3-zero@1':[()=>['app','s0',combine()],['left','s1'],['right','s1']],
  's8-5-twist@1':[['pair',['subst',null,null],['subst',null,null]]],
  's8-6-equation@1':[()=>combine()],
  's8-7-ikehara@1':[['unpack',null,()=>bind],
    ['app',['app',['app',['app',['app',null,'l1'],null],null],null],null],['left','l2'],['right','l2']],
  's9-4-circle@1':[bind],
  's9-5-epsilon@1':[()=>()=>()=>['app',null,null]],
  's9-5-power@2':[['unpack',null,()=>()=>['witness',null,null]]]
}

export function prepareBoard(id,task){
  // Reuse the existing open binders without copying any solution data.
  const loose={
    's4-8-radicals@4':[['left','l8'],['right','l8'],['left','l2']],
    's7-3-inverse@1':[['left','s1'],['right','s1']],
    's7-4-periodize@1':[['left','l6'],['right','l6']]
  }[id+'@'+task.taskId]
  if(loose)for(const [kind,input] of loose){
    const b=task.initialBoard,id='p'+b.uid++
    b.nodes.push({id,kind})
    b.links[id+'.0']=input
  }
  // The nested witnesses are already open on the bank's board. Separate
  // the bound and strict inequality so the remaining work is matching t.
  if(id==='s8-9-hardy'&&task.taskId==='2'){
    const b=task.initialBoard
    for(const kind of ['left','right']){
      const id='p'+b.uid++
      b.nodes.push({id,kind})
      b.links[id+'.0']='l8'
    }
  }
  const template=starters[id+'@'+task.taskId]
  if(!template)return
  const board=wire(task.inputs.map(g=>g.id),template)
  // Extra roots are loose cards to the side of the actual goals.
  for(let i=task.outputs.length;i<template.length;i++)delete board.links['t'+i+'.0']
  task.initialBoard=board
}
