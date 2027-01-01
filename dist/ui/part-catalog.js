import {component,primitives} from '../core/components.js'
import {portSymbols} from '../board/port-pattern.js'
import {matchingPorts} from '../board/port-state.js'
import {displayType} from '../core/proof.js'
import {notation} from '../board/notation.js'
import {mathText} from '../board/math-text.js'

// Each part has one home. Names for other uses belong in the search index.
export const topics={
  本题规则:[],前置成果:[],
  函数与抽象:['app','bind','identity','constant','compose','iterate'],
  命题构造:['pTrue','pFalse','pIf','pNot','pAnd','pOr','pIff'],
  合取与析取:['pair','left','right','split','andSwap','forkImp','mapAnd','inl','inr','either'],
  逻辑推理:['truthIntro','iffChain','absurd','contra','em','dne'],
  量词与集合:['eachBit','someBit','witness','unpack','setDiff','subsetB','probe'],
  等式与代换:['refl','symm','trans','subst','congr','addEq','mulEq'],
  布尔运算:['low','high','choose','flip','boolAnd','boolOr','xor','eqBit','flipTwice','notFalse','notTrue'],
  自然数运算:['zero','one','succ','predNat','addNat','subN','mulNat','powNat','twice','halfN'],
  自然数定理:['predSucc','succInjective','zeroLeft','zeroRight','succLeft','succRight','addComm','throughN','assocN','peelN','cancelNat','suffixN'],
  比较与不等式:['isZeroB','sameB','lessN','atMost','equalN','minN','maxN','leChain','leAnti'],
  递归与归纳:['recur','historyN','earlier','induction','inductWith','strong','bitLength'],
  整数运算:['ofNatI','negSuccI','intCases','balance','credit','debt','negI','plusI','timesI','absI','distI','timesCommI'],
  有理数运算:['ratio','topQ','denQ','bottomQ','oneQ','plusQ','timesQ','negQ','invQ','divQ','betweenQ'],
  有理数定理:['timesCommQ','timesAssocQ','productQ','unitRightQ','unitSides','invFormQ','cancelFrac','undoQ','undoPair','uniqueQ'],
  列表:['emptyL','pushL','listRec','foldL','lengthL','sumL'],
  奇偶与递降:['evenB','halfLess','halfRem','squareRem','squareEven','splitEven','scaleDown','squareBound','halfRoot','rootDescent','falling']
}
const keywords={
  pTrue:'恒真命题 真命题 永真式 ⊤',pFalse:'恒假命题 永假 矛盾 ⊥',truthIntro:'永真命题的证明 真证明 ⊤',
  app:'蕴含消去 应用条件 分离规则 全称消去 代入',bind:'假设 蕴含引入 任取 全称引入 λ lambda',
  compose:'复合函数 ∘',pIf:'如果 则 充分条件',pNot:'非 取反',pIff:'当且仅当 充要条件 双向蕴含 互推 等值 iff A ↔ B P ↔ Q',
  pAnd:'且 并且',pOr:'或 或者',pair:'逻辑 合取引入 且',left:'逻辑 合取消去 且 左投影 等价正向',right:'逻辑 合取消去 且 右投影 等价反向',
  andSwap:'交换律 反向等价 等价对称',iffChain:'充要条件 双向蕴含 互推 当且仅当 等价传递性 iff',
  inl:'析取引入 或 左注入',inr:'析取引入 或 右注入',either:'析取消去 或 分情况',
  absurd:'矛盾 假命题消去',dne:'反证法',em:'经典逻辑',contra:'逆否命题',
  eachBit:'任意 所有',someBit:'至少一个',witness:'存在引入',unpack:'存在消去',subsetB:'子集',setDiff:'差集',
  subst:'替换 改写 重写',symm:'等号反向 反转',trans:'等号传递',congr:'合同性 同余',
  one:'1',zero:'0',powNat:'幂 指数 次方',succ:'加一',predNat:'减一',subN:'自然数减法',
  atMost:'小于等于',leChain:'小于等于',minN:'最小值',maxN:'最大值',
  ratio:'有理数 分式',invQ:'乘法逆元',negQ:'相反数',scaleDown:'约分',evenB:'偶数 整除',
  pushL:'列表 插入',foldL:'折叠 遍历',choose:'条件判断 if',
  notFalse:'布尔非 非假',notTrue:'布尔非 非真',predSucc:'前驱 后继 减一',succInjective:'后继相等 消去',
  cancelNat:'消去律 消项 加法消去',zeroRight:'加法单位元 加零',zeroLeft:'加法单位元 零加',
  timesCommQ:'乘法交换律',timesAssocQ:'乘法结合律',productQ:'分子 分母 分数乘法',unitRightQ:'乘法单位元',
  invFormQ:'逆元 分子 分母',cancelFrac:'倒数 乘法逆元 约分',halfLess:'除二 变小',halfRem:'除二 带余除法',
  squareRem:'模二 平方奇偶',rootDescent:'无理数 根号二 无限递降'
}
const normalize=s=>s.normalize('NFKC').toLowerCase().replace(/<->|<=>|⇔/g,'↔').replace(/<=/g,'≤')
  .replace(/!=/g,'≠').replace(/\/\\/g,'∧').replace(/\\\//g,'∨').replace(/\bforall\b/g,'∀').replace(/\bexists\b/g,'∃')
  .replace(/->|=>|⇒/g,'→').replace(/\*/g,'×').replace(/-/g,'−').replace(/[\s\uFE0E\uFE0F]/g,'')
const homes=new Map(Object.entries(topics).flatMap(([topic,keys])=>keys.map(key=>[key,topic])))
export function catalogEntries(items,task,library,lessons=[]){
  const view=task.laws&&notation(task)
  return items.map(({kind,reason})=>{
    const key=kind.replace(/^bind\d+$/,'bind'),law=task.laws?.[kind]
    const topic=law?(law.origins?'前置成果':'本题规则'):homes.get(key)
    const def=component(kind,task),entry=library.parts.get(kind)
    const source=law?'local':primitives[key]?'basic':entry?.consequence?'proof':entry?.task.taskKind
    const earned=entry?!entry.reference:!!law?.origins&&!law.blocked&&!law.reference
    const prior=law?.origins?.map(o=>lessons[o.index]).filter(Boolean)||[]
    const note=reason||(entry?.reference||law?.reference?'开发者参考':law?prior.map(l=>l.number).join(' · '):
      earned?'我的'+({proof:'定理',construction:'构造',definition:'定义'}[source]):'')
    const statement=law&&view.full(displayType(law.type))
    const fields=[def[0],keywords[key],topic,...portSymbols(key,task),def[5],entry?.level.name,entry?.level.number,
      ...prior.flatMap(l=>[l.name,l.number]),statement,law?law.type:key]
    const index=fields.filter(Boolean).flatMap(s=>[normalize(s),normalize(mathText(s))])
    return {kind,def,topic,source,earned,note,reason,statement,fields:[...new Set(index)]}
  })
}
// Use the board's ordinary type check, without placing or connecting anything.
// Independent challenges deliberately offer no compatibility hints.
export function fitsPort(board,task,port,item){
  if(!port||task.independent||item.reason||board.nodes.length>=48)return false
  const id='p'+board.uid
  const candidates=port.includes('.')?[id]:item.def[3].map((_,i)=>id+'.'+i)
  if(!candidates.length)return false
  const test={...board,nodes:[...board.nodes,{id,kind:item.kind}],uid:board.uid+1}
  return matchingPorts(test,task,port,candidates).length>0
}
export function catalogGroups(entries,{query='',source='all',usable=false}={}){
  const words=query.trim().split(/\s+/).filter(Boolean).map(normalize)
  // In “f 单位元”, f denotes the displayed function, not a letter from
  // ArithmeticFunction. Keep partial matches while typing a single word.
  const matches=words.map(word=>{
    if(words.length>1&&/^[a-z]$/.test(word)){
      const standalone=new RegExp('(^|[^a-z])'+word+'([^a-z]|$)')
      return field=>standalone.test(field)
    }
    return field=>field.includes(word)
  })
  const groups=new Map(Object.keys(topics).map(t=>[t,[]]))
  for(const item of entries){
    if(usable&&item.reason)continue
    if(source==='earned'?!item.earned:source!=='all'&&source!==item.source)continue
    if(!matches.every(test=>item.fields.some(test)))continue
    groups.get(item.topic).push(item)
  }
  const rank=item=>words.length&&item.fields[0]===words.join('')?0:
    words.every(word=>item.fields[0].includes(word))?1:2
  const order=(a,b)=>rank(a)-rank(b)||Number(!!a.reason)-Number(!!b.reason)||
    topics[a.topic].indexOf(a.kind)-topics[b.topic].indexOf(b.kind)
  const visible=[...groups].filter(([,items])=>items.length)
  for(const [,items] of visible)items.sort(order)
  if(words.length)visible.sort(([,a],[,b])=>rank(a[0])-rank(b[0]))
  return visible
}
