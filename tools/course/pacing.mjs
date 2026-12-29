import {wire} from './author.mjs'

// These are task IDs, never array offsets. Keep journal keys and the names of
// checked declarations intact when switching from an example to a general case.
const order={
  '03-morgan':['2','1'],
  '04-none':['2','1'],
  '09-quot':['2','warmup','1'],
  'lab-fibres':['3','1','2'],
  'lab-edge':['2','1'],
  's2-1-stride':['back','1'],
  'lab-overdraft':['2','1'],
  'lab-fraction':['2','1'],
  'lab-inventory':['2','1'],
  'lab-square-sign':['2','1'],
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
  'lab-square-sign@2':{intro:'自然数按奇偶分两类。平方以后，奇偶性会改变吗？这里分别检验 2k 和 2k+1，k 为任意自然数。'},
  'lab-square-sign@1':{intro:'用等式解释奇数平方的末位。展开平方，把其中能被二整除的部分单独取出。'},
  's3-1-cancel@2':{intro:'互素意味着最大公约数等于 1。Bézout 恒等式可以把 1 表成 d 和 a 的整数组合。把两边乘 b，会得到哪条整除规则？'},
  's3-1-cancel@1':{intro:'去掉互素要求后，从 6 ∣ 4 × n 直接划掉 4 会怎样？找出一个前提成立、结论失败的实例。'},
  's4-2-kernel@2':{intro:'核由映到单位元的元素组成。群同态基本定理给出 G/ker(f) 与 im(f) 的同构。它把哪两个集合的大小联系起来？',
    outro:'每个像点恰好对应一个核的陪集。接下来考察映射不能区分的两个输入。'},
  's6-5-identity@1':{intro:'在连通的解析区域内，两个函数只要在一个小邻域上相等，就能推出处处相等。这个小邻域的中心在哪里？',
    outro:'恒等定理用到了区域的连通性。如果把区域分成互不相连的两片，结论还能成立吗？'},
  's6-6-mode@1':{intro:'Laurent 展开允许负整数次幂。在去掉 w 的区域内，只要 n ≠ −1，(z−w)ⁿ 就有单值原函数 (z−w)ⁿ⁺¹/(n+1)，沿闭合路径的积分为零。哪个指数需要单独检查？'},
  's7-4-poisson@1':{intro:'把 f 的所有整数平移相加，得到周期波 F(x) = P(f,x) = ∑ₙ f(x+n)。它的第 n 个 Fourier 系数恰好是 ℱf(n)。画布上已取出 F，哪份证据能保证它的展开收敛？'},
  's8-2-boundary@2':{intro:'系数全为 1 时，绝对值级数就是实指数的 p 级数。检验边界点 s = 1 是否满足收敛的必要条件。'},
  's8-3-euler@1':{objective:'把积性函数的乘积公式两侧分别改写，得到 ζ(s) 的 Euler 乘积。'},
  's8-5-twist@2':{intro:'用 χ(n) 给级数加权就得到 L 级数。非消失定理排除了主特征标与 s = 1 同时出现的情形。在 s = 1 处，该检查哪一个条件？'},
  's8-6-dual@1':{intro:'把高斯函数在整数格点上的值相加，得到 Theta 函数。平移量为零时，变换另一端的余弦权重全为 1。比较这两个格点和，交换两边的核会改变结果吗？'},
  's8-9-hardy@2':{intro:'若正零点有限，越过最后一个零点，连续函数 Z 就不能再变号了。从某个 b 起，每个区间都满足 S(t) = A(t)。怎样保证严格不等式与这个等式说的是同一个 t？'},
  's9-5-epsilon@1':{intro:'比较 √x log²x 和 x 的增长。对每个 ε > 0，要把对数因子吸收到 x^ε 里。“最终”表示存在一道门槛，过了门槛，所有 x 都满足不等式。常数和门槛都可以随 ε 改变。'},
  's9-5-epsilon@2':{outro:'这条归约仍然需要精细的 ψ 误差界。另一条路线从加权余项出发，使用公开证明已经给出的单侧估计。'}
}

export function pace(level){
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
  if(id==='s8-3-euler')tasks[0].inputs.find(g=>g.label==='上一关的乘积').label='积性函数的乘积公式'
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
  '03-02@share':[['pair',null,null],['pair',null,null]],
  'lab-iff-directions@2':[['pair',['compose',null,null],['compose',null,null]]],
  '09-member@subset':[()=>['compose',null,null]],
  '09-relation@1':[['refl',null],null,null,['app','s0','s1']],
  '06-inj@cancel':[()=>()=>bind],
  'lab-switch-proof@2':[['app',['app',['app',null,null],['subst',['symm',null],null]],['subst',['symm',null],null]]],
  'lab-shift@1':[()=>['induction',combine(),()=>()=>['trans',combine(),null]]],
  'lab-swap@1':[m=>['induction',['trans',['zeroRight',m],['symm',['zeroLeft',m]]],
    ()=>()=>['trans',combine(),null]]],
  'lab-merge@1':[['balance',null,null],...extract('credit','debt')],
  'lab-cross@1':[['balance',['addNat',null,null],['addNat',null,null]],...extract('credit','debt')],
  'lab-fraction@2':[['ratio',null,null]],
  'lab-fraction@1':[['balance',null,null],['balance',null,null],['balance',null,null]],
  'lab-unit@1':[['ratio',null,null]],
  'lab-product@1':[['ratio',null,null],...extract('topQ','bottomQ')],
  'lab-common@1':[['ratio',null,null],...extract('topQ','bottomQ')],
  'lab-halves@1':[['recur',null,()=>bind]],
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
