// A derived part can enter the catalog only through a predecessor's proof.
export const derived=['addEq','mulEq','twice','contra','dne','left','right','andSwap','symm','trans','congr']
export const parts = {
  addEq:['加法保等','mint','addEq',['左等式','右等式'],'由 a = b 和 c = d 得到 a + c = b + d。加数的位置保持不变。','a = b → c = d → a + c = b + d'],
  mulEq:['乘法保等','gold','mulEq',['左等式','右等式'],'由 a = b 和 c = d 得到 a * c = b * d。两端各有一个因子来自第一条等式。','a = b → c = d → a * c = b * d'],
  succ:['后继','mint','succ',['自然数'],'自然数 n 的下一个数是 Nat.succ n。','Nat.succ n'],
  predNat:['前驱','gold','predNat',['自然数'],'零的前驱仍取零。对后继取前驱就会回到原数。','Nat.pred n'],
  leChain:['不等式传递','sky','leChain',['前段','后段'],'把 a ≤ b 和 b ≤ c 接成 a ≤ c。用于自然数。','Nat.le_trans h k'],
  leAnti:['反对称性','berry','leAnti',['正向','反向'],'自然数互不大于对方时，两者相等。','Nat.le_antisymm h k'],
  strong:['强归纳','lilac','strong',['递降步骤'],'要证明每个自然数都有性质 P，可在任意 n 处使用所有严格小于 n 的情形。','fun n => Nat.strongRecOn n step'],
  either:['分类讨论','lilac','either',['左分支','右分支'],'两种情况都能得到同一结论时，输出一条接收析取证据的规则。再用函数应用传入证据。','fun h => Or.elim h f g'],
  absurd:['爆炸定理','berry','absurd',['矛盾'],'从矛盾 ⊥ 可以推出任意命题。先接入矛盾的证明，再用目标指定结论。','False.elim h'],
  contra:['逆否推理','mint','contra',['条件句','否定结论'],'已知 P → Q 和 ¬Q，得到 ¬P。','fun p => nq (f p)'],
  unpack:['使用见证','sky','unpack',['存在证明','处理规则'],'处理规则对任意见证及其证据都要成立，结论不能依赖该局部见证。','Exists.elim h f'],
  twice:['作用两次','gold','twice',['自映射'],'输入自身类型不变的函数，得到连续作用两次的函数。','fun x => f (f x)'],
  choose:['布尔分支','mint','choose',['假值分支','真值分支'],'按 false 和 true 的顺序给出两个结果，构造布尔函数。','Bool.rec f t'],
  recur:['自然数递归','gold','recur',['初值','递推规则'],'由初值和接收前驱、前一结果的规则构造函数。','Nat.rec z step'],
  induction:['自然数归纳','lilac','induction',['基础情形','归纳步骤'],'证明关于 0 的命题，并从任意前驱的证据推出后继情形。本系列使用一元谓词。','Nat.rec base step'],
  em:['排中律','berry','em',[],'经典原则。给定命题的类型约束后，提供该命题或其否定的证明。','Classical.em _'],
  dne:['双重否定律','berry','dne',['双重否定'],'在经典逻辑中，由 ¬¬P 推出 P。这一步依赖排中律。','Classical.byContradiction h'],
  split: ['合取消去','lilac','split',['合取','处理规则'],'把 P ∧ Q 中的两份证据依次交给规则 P → Q → R，得到 R。','And.rec k h'],
  andSwap: ['交换合取','mint','andSwap',['合取'],'将 P ∧ Q 的证明转换成 Q ∧ P 的证明。','And.intro h.right h.left'],
  subst: ['等量代换','gold','subst',['等式','原证明'],'由 x = y 和关于 x 的已知事实，可以得到关于 y 的事实。同一项出现多次时，可选择替换位置。形式上这叫等式消去。','x = y → P x → P y'],
  congr: ['函数保等','berry','congr',['函数','等式'],'把同一个函数作用到等式两端。函数不必可逆。','congrArg f h'],
  app: ['函数应用','sand','app',['函数','参数'],'把 f : A → B 和 a : A 接进来，输出 f a : B。函数本身也是一个项。','f a'],
  bind: ['函数抽象','sky','bind',['函数体'],'用指定的局部变量构造函数。把结果接入函数体，输出的函数就不再依赖这个局部变量。','fun x => t'],
  pair: ['合并条件','mint','pair',['左证据','右证据'],'把两个已经证明的命题合成一条“并且”的陈述。左右两份证据各有自己的位置。','And.intro hp hq'],
  left: ['取左','sky','left',['合取'],'从 P ∧ Q 的证明里取出 P 的证明。','And.left h'],
  right: ['取右','lilac','right',['合取'],'从 P ∧ Q 的证明里取出 Q 的证明。','And.right h'],
  inl: ['补充右支','gold','inl',['左证据'],'接入 P 的证明，得到 P ∨ ◇2。接到 P ∨ Q 时，右支确定为 Q，无需证明 Q。','Or.inl hp'],
  inr: ['补充左支','berry','inr',['右证据'],'接入 Q 的证明，得到 ◇1 ∨ Q。接到 P ∨ Q 时，左支确定为 P，无需证明 P。','Or.inr hq'],
  refl: ['自反性','lilac','refl',['项'],'同一个对象必定等于自身。这个基本规则直接来自等式的定义。','Eq.refl x'],
  symm: ['对称性','sky','symm',['等式'],'把 x = y 的证明反转为 y = x 的证明。','Eq.symm h'],
  trans: ['传递性','mint','trans',['第一式','第二式'],'第一式的右端要与第二式的左端一致。由 x = y 和 y = z 得到 x = z。','Eq.trans h₁ h₂'],
  witness: ['给出见证','gold','witness',['见证','证据'],'给出具体的 x : A 和 P x 的证明，得到 ∃ x : A, P x 的证明。','Exists.intro x hx']
}
export function component(kind,task) {
  if(kind==='bind'&&task.features?.abstraction&&!task.features.scope)return ['函数抽象','sky','bind',['函数体'],'紫色卡片表示函数的输入。证明条件句时，它表示暂时接受的假设。','fun x => …']
  if(kind==='bind'&&task.features?.scope)return ['函数抽象','sky','bind',['函数体'],'函数需要一个输入，蕴含需要一条临时假设，全称证明需要任取一个对象。三种情形共用同一个抽象元件。','fun x => …']
  if(kind==='bind'||!kind.startsWith('bind'))return parts[kind]
  const [label,tone,art,ports,info]=parts.bind
  const {term,type}=task.given[+kind.slice(4)]
  return ['抽象 '+term,tone,art,ports,info,'fun ('+term+' : '+type+') => …']
}
