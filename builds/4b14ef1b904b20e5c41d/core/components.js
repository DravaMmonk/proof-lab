import {ops} from './workshop/operators.js'
import {signature} from './signatures.js'
// Only primitives may enter through unlock. Every other part needs a producing task.
export const primitives={
  app:'语言规则',bind:'语言规则',pair:'构造器',inl:'构造器',inr:'构造器',refl:'构造器',witness:'构造器',succ:'构造器',
  split:'消去规则',subst:'消去规则',either:'消去规则',unpack:'消去规则',absurd:'消去规则',
  choose:'消去规则',recur:'消去规则',induction:'消去规则',em:'经典原则',probe:'实例核验工具'
}
const catalog = {
  identity:['恒等函数','sky','identity','返回输入本身。把它传给需要同一类型进出的函数参数。','fun x => x'],
  constant:['常值函数','mint','constant','接入一个值，得到一个始终返回它的函数。输入的类型由下游决定。','fun _ => b'],
  compose:['函数复合','lilac','compose','先执行第一条函数，再把结果传给第二条。中间的类型必须一致。','fun x => g (f x)'],
  flip:['布尔取反','mint','flip','开变关，关变开。接入一个布尔值，得到相反的布尔值。','Bool.not b'],
  boolAnd:['布尔与','sky','boolAnd','仅当两个输入都为 true 时返回 true。','a && b'],
  boolOr:['布尔或','gold','boolOr','至少一个输入为 true 时返回 true。','a || b'],
  flipTwice:['两次取反','lilac','flipTwice','对任意布尔值，连续取反两次就会回到原值。','Bool.not (Bool.not b) = b'],
  iterate:['迭代','gold','iterate','从初值出发，反复应用同一个函数。输出的函数接收迭代次数。','iterate a f'],
  one:['自然数一','mint','one','从零出发取一次后继。这个值不再需要输入。','1 : Nat'],
  addNat:['自然数加法','mint','addNat','从第一个数出发，按第二个数指定的次数取后继。','a + b'],
  mulNat:['自然数乘法','gold','mulNat','从零出发，按第二个数指定的次数累加第一个数。','a * b'],
  powNat:['自然数乘方','berry','powNat','从一出发，按指数指定的次数乘以底数。','a ^ n'],
  addComm:['加法交换律','sky','addComm','交换两个自然数的位置，和保持不变。','a + b = b + a'],
  probe:['检验实例','mint','probe','接入标有“可检验”的项，得到关于这个实例的证据。反例也能派上用场。每个实例的结论都经过 Lean 核验。','a ⊢ P a 或 ¬P a'],
  addEq:['加法保等','mint','addEq','由 a = b 和 c = d 得到 a + c = b + d。加数的位置保持不变。','a = b → c = d → a + c = b + d'],
  mulEq:['乘法保等','gold','mulEq','由 a = b 和 c = d 得到 a * c = b * d。两端各有一个因子来自第一条等式。','a = b → c = d → a * c = b * d'],
  succ:['后继','mint','succ','自然数 n 的下一个数是 Nat.succ n。','Nat.succ n'],
  predNat:['前驱','gold','predNat','零的前驱仍取零。对后继取前驱就会回到原数。','Nat.pred n'],
  leChain:['不等式传递','sky','leChain','把 a ≤ b 和 b ≤ c 接成 a ≤ c。三项要在同一有序数系中。','le_trans h k'],
  leAnti:['反对称性','berry','leAnti','两个数互不大于对方时，两者相等。','le_antisymm h k'],
  strong:['强归纳','lilac','strong','要证明每个自然数都有性质 P，可在任意 n 处使用所有严格小于 n 的情形。','fun n => Nat.strongRecOn n step'],
  either:['分类讨论','lilac','either','两种情况都能得到同一结论时，输出一条接收析取证据的规则。再用函数应用传入证据。','fun h => Or.elim h f g'],
  absurd:['爆炸定理','berry','absurd','从矛盾 ⊥ 可以推出任意命题。先接入矛盾的证明，再用目标指定结论。','False.elim h'],
  contra:['逆否推理','mint','contra','已知 P → Q 和 ¬Q，得到 ¬P。','fun p => nq (f p)'],
  unpack:['使用见证','sky','unpack','处理规则对任意见证及其证据都要成立，结论不能依赖该局部见证。','Exists.elim h f'],
  choose:['布尔分支','mint','choose','按 false 和 true 的顺序给出两个结果，构造布尔函数。','Bool.rec f t'],
  recur:['自然数递归','gold','recur','由初值和接收前驱、前一结果的规则构造函数。','Nat.rec z step'],
  induction:['自然数归纳','lilac','induction','证明关于 0 的命题，并从任意前驱的证据推出后继情形。也可用「且」同时推进几份证据。','Nat.rec base step'],
  em:['排中律','berry','em','经典原则。给定命题的类型约束后，提供该命题或其否定的证明。','Classical.em _'],
  dne:['双重否定律','berry','dne','在经典逻辑中，由 ¬¬P 推出 P。这一步依赖排中律。','Classical.byContradiction h'],
  split: ['合取消去','lilac','split','把 P ∧ Q 中的两份证据依次交给规则 P → Q → R，得到 R。','And.rec k h'],
  andSwap: ['交换合取','mint','andSwap','将 P ∧ Q 的证明转换成 Q ∧ P 的证明。','And.intro h.right h.left'],
  subst: ['等量代换','gold','subst','由 x = y 和 P x 得到 P y。输入和输出共用同一个谓词 P。同一项出现多次时，可选择替换位置。','x = y → P x → P y'],
  congr: ['函数保等','berry','congr','把同一个函数作用到等式两端。函数不必可逆。','congrArg f h'],
  app: ['函数应用','sand','app','把 f : A → B 和 a : A 接进来，输出 f a : B。函数本身也是一个项。','f a'],
  bind: ['函数抽象','sky','bind','用指定的局部变量构造函数。把结果接入函数体，输出的函数就不再依赖这个局部变量。','fun x => t'],
  pair: ['合并条件','mint','pair','把两个已经证明的命题合成一条“并且”的陈述。左右两份证据各有自己的位置。','And.intro hp hq'],
  left: ['取左','sky','left','从 P ∧ Q 的证明里取出 P 的证明。','And.left h'],
  right: ['取右','lilac','right','从 P ∧ Q 的证明里取出 Q 的证明。','And.right h'],
  inl: ['补充右支','gold','inl','接入 P 的证明，得到 P ∨ ◇2。接到 P ∨ Q 时，右支确定为 Q，无需证明 Q。','Or.inl hp'],
  inr: ['补充左支','berry','inr','接入 Q 的证明，得到 ◇1 ∨ Q。接到 P ∨ Q 时，左支确定为 P，无需证明 P。','Or.inr hq'],
  refl: ['自反性','lilac','refl','圆框可以放入任意项。给出一个项，就能证明它等于自身。','Eq.refl x'],
  symm: ['对称性','sky','symm','把 x = y 的证明反转为 y = x 的证明。','Eq.symm h'],
  trans: ['传递性','mint','trans','第一式的右端要与第二式的左端一致。由 x = y 和 y = z 得到 x = z。','Eq.trans h₁ h₂'],
  witness: ['给出见证','gold','witness','给出具体的 x : A 和 P x 的证明，得到 ∃ x : A, P x 的证明。','Exists.intro x hx']
}
for(const spec of Object.values(ops)){
  const {key,title,tone,description,expression,primitive}=spec
  catalog[key]=[title,tone,key,description,expression]
  if(primitive)primitives[key]=primitive
}
export const derived=Object.keys(catalog).filter(k=>!Object.hasOwn(primitives,k))
export const parts=Object.fromEntries(Object.entries(catalog).map(([kind,[label,tone,art,...info]])=>
  [kind,[label,tone,art,signature(kind).inputs.map(p=>p.label),...info]]))
export function component(kind,task) {
  const law=task?.laws?.[kind]
  if(law){
    const inputs=signature(kind,task).inputs.map(p=>p.label)
    const prior=!!law.origins
    const use=inputs.length?'按端口接入所需的对象或证明。':'这是完整的结论，可以直接接到需要它的端口。'
    return [law.label,prior?'mint':'sky',prior?'earnedLaw':'localLaw',inputs,use,law.type]
  }
  if(kind==='bind'&&task.features?.abstraction&&!task.features.scope)return ['函数抽象','sky','bind',parts.bind[3],'紫色卡片表示函数的输入。证明条件句时，它表示暂时接受的假设。','fun x => …']
  if(kind==='bind'&&task.features?.scope)return ['函数抽象','sky','bind',parts.bind[3],'函数需要一个输入，蕴含需要一条临时假设，全称证明需要任取一个对象。三种情形共用同一个抽象元件。','fun x => …']
  if(kind==='bind'||!kind.startsWith('bind'))return parts[kind]
  const [label,tone,art,ports,info]=parts.bind
  const {term,type}=task.given[+kind.slice(4)]
  return ['抽象 '+term,tone,art,ports,info,'fun ('+term+' : '+type+') => …']
}
