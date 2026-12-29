// The first two series reserve stars for independent mastery checks.
// Use stable level IDs. Record the decision left to the player, not the
// length of a reference circuit or the importance of a named theorem.
import {parts} from '../core/components.js'

const stage=focus=>({kind:'stage',label:'阶段挑战',focus})
const extension=(part,focus)=>({kind:'extension',label:'元件拓展',part,focus})
export const advancedLevels=new Map(Object.entries({
  '02-06':extension('app','让同一份前提在两次应用中承担不同的角色。'),
  '02-two-modes':stage('分别构造保留输入和忽略输入的函数，再把两者作为参数交给同一条规则。'),
  '03-morgan':stage('把否定、分支引入与分类讨论组合起来，证明德摩根律的两个方向。'),
  '03-mirror':extension('either','让不同分支各自构造同一个新析取，交换两种可能的位置。'),
  '04-06':extension('witness','让存在见证随外层任取对象变化，同时满足等式与谓词。'),
  '04-carry':stage('在局部作用域中使用匿名见证，把证据转交给新的存在命题。'),
  '05-counter':stage('针对同一见证两次使用全称条件，再用等式链导出矛盾。'),
  '05-places':extension('subst','在同一对象的多个出现位置中分别选择代换目标。'),
  '08-dne':stage('结合排中律、分类讨论和矛盾消去，从双重否定中取回结论。'),
  '08-equivalence':stage('在构造性规则下组织两层否定与两个析取分支，证明排中律不可否定。'),
  '08-morgan':stage('自己选择分类的命题，把对合取的否定转成两种可能。'),
  '06-embed':extension('congr','把恢复原输入的函数作用到输出等式上，从输出反推输入。'),
  '09-final':stage('在任取代表的作用域内，把与代表选择无关的性质传给复合映射。'),
  '07-or':stage('将取反和合取组合成析取，再把两层输入封装成函数。'),
  '07-invariant':extension('induction','在归纳步中另取一份依赖当前下标的辅助证据。'),

  's2-1-gap':stage('从两个起点和跨两格的规则出发，自己构造逐格推进的归纳命题，再取出任意一格的证明。'),
  's2-2-frame':stage('在嵌套算式中协调两条等式的方向与代换位置，保留原式的一侧。'),
  's2-3-strict':stage('从合取中取出比较关系，用传递性和否定排除严格回路。'),
  's2-5-unique':stage('选择能同时使用左逆和右逆的中间式，把两端接成等式链。'),
  's2-6-prefix':extension('induction','把归纳对象改为整段前缀的性质，从普通归纳得到强归纳。'),
  's2-6-sqrt':stage('从有理数等式中提取候选分母，把存在见证交给最小反例论证。'),
  's3-1-cancel':extension('probe','用一个检验过的具体实例推翻全称消去规则，再辨认缺少的前提。'),
  's3-2-factor':extension('probe','把两个不同的检验结果放进同一个唯一性假设，证明素因子可以不止一个。'),
  's3-2-infinitude':stage('从任意上界出发，提取素因子并证明它足够大，重新封装成存在结论。'),
  's3-4-crt':stage('给出满足两个余数条件的解，再对任意两组解证明模乘积的唯一性。'),
  's3-6-bertrand':stage('在同一素数见证上合并大小与素性条件，排除区间右端点。'),
  's4-4-ordered':stage('将有限域中的加法等式沿同态转移，与有序域中的正性冲突。'),
  's4-5-double':stage('将两个根条件分别用于乘积求导公式，证明导数也在该点为零。'),
  's4-6-eigen':stage('为两个方向的错误推论分别选择反例，说明特征方程与向量非零缺一不可。'),
  's4-8-radicals':stage('从不可约性和群的不可解性出发，构造一个不能用根式表示的代数数。'),

  's5-2-threshold':extension('witness','把固定误差下的具体起点推广为随任意正误差变化的尾段见证。'),
  's5-4-cantor':stage('提取假设中的行号，在对角处导出矛盾，再借助复合映射转移结论。'),
  's5-5-ivt':stage('从介值定理取得一个零点，再用它所在的区间转移证据，为两个函数交出同一个零点。'),
  's5-6-rolle':stage('保留中值定理给出的内点，结合端点等式证明该点的导数为零。'),
  's5-6-taylor':stage('在余项给出的未知内点上使用全称条件，再将局部等式代回近似公式。'),
  's5-8-differentiate':extension('unpack','在多个条件之间共享同一个匿名上界列，保证它们指向同一对象。'),
  's6-2-log':stage('结合主值带、周期性和边界见证，区分复对数能否撤销指数。'),
  's6-4-recover':stage('用边界相等转移积分值，再由两份积分公式恢复内部函数值。'),
  's6-7-rouche':stage('从边界估计推出零点计数不变，再选出满足严格条件的具体扰动。'),
  's7-2-basel':stage('选择合适的取值点，把傅里叶展开与平方倒数级数的和联系起来。'),
  's7-3-inverse':stage('在两个信号间转移可积性，让两次反演共用同一份证据。'),
  's7-4-poisson':stage('将周期化、频率采样与重建的结论合并为格点求和公式。'),

  's8-1-mobius':stage('先找出重复素因子的反例，再用同一个见证否定完全积性。'),
  's8-1-invert':stage('用莫比乌斯反演恢复函数，再把两条反演路径接起来，说明具有相同约数和的函数相等。'),
  's8-5-character':extension('probe','用一次对固定因子的检验，结合乘法性证明所有偶数项都消失。'),
  's8-6-xi':stage('把函数对称性传过极点消去步骤，并在特殊点检验错误推论。'),
  's8-9-rvm':stage('把局部误差界推广到所有高度，用同一个常数控制两类计数。'),
  's8-9-hardy':stage('组合积分上下界与反证法，再把实零点结论转到临界线上。'),
  's9-2-weil':stage('对齐两套判据的参数和代换方向，构造来回两条推导。'),
  's9-3-spectrum':stage('在谱模型覆盖的前提下，把特征值的实性转移到任意非平凡零点。'),
  's9-5-power':stage('选择误差参数，调整幂次，并为每个合格素数分别交出常数。'),
  's9-5-line':stage('在反射点使用已有右界，再把两侧估计合成任意非平凡零点的位置等式。')
}))

export const phaseTitle={learn:'学习',explore:'探索',build:'制作',master:'独立挑战',practice:'练习'}
export const mastery=level=>level.config?.phase==='master'
export const advanced=level=>level.config?.phase
  ?mastery(level)?{kind:'master',label:phaseTitle.master,focus:level.config.encyclopedia.definition}:undefined
  :advancedLevels.get(level.id)
export const starred=level=>!!advanced(level)
export function levelTags(level){
  const path=level.optional?(level.config?.applies?'支线':'选做'):'主线'
  if(level.config?.phase)return phaseTitle[level.config.phase]+' · '+path
  const rank=advanced(level)
  return [rank?.label,rank?.part&&parts[rank.part][0],path].filter(Boolean).join(' · ')
}
