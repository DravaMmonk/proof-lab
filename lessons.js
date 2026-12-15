// A derived part can enter the catalog only through a predecessor's proof.
export const derived=['addEq','mulEq','twice','contra','dne','left','right','andSwap','symm','trans','congr']
export const parts = {
  addEq:['加法保等','mint','join',['左等式','右等式'],'由 a = b 和 c = d 得到 a + c = b + d。加数的位置保持不变。','a = b → c = d → a + c = b + d'],
  mulEq:['乘法保等','gold','join',['左等式','右等式'],'由 a = b 和 c = d 得到 a * c = b * d。两端各有一个因子来自第一条等式。','a = b → c = d → a * c = b * d'],
  succ:['后继','mint','apply',['自然数'],'自然数 n 的下一个数是 Nat.succ n。','Nat.succ n'],
  predNat:['前驱','gold','apply',['自然数'],'零的前驱仍取零。对后继取前驱就会回到原数。','Nat.pred n'],
  leChain:['不等式传递','sky','chain',['前段','后段'],'把 a ≤ b 和 b ≤ c 接成 a ≤ c。用于自然数。','Nat.le_trans h k'],
  leAnti:['反对称性','berry','swap',['正向','反向'],'自然数互不大于对方时，两者相等。','Nat.le_antisymm h k'],
  strong:['强归纳','lilac','chain',['递降步骤'],'要证明每个自然数都有性质 P，可在任意 n 处使用所有严格小于 n 的情形。','fun n => Nat.strongRecOn n step'],
  either:['分类讨论','lilac','split',['左分支','右分支'],'两种情况都能得到同一结论时，输出一条接收析取证据的规则。再用函数应用传入证据。','fun h => Or.elim h f g'],
  absurd:['假消去','berry','apply',['矛盾'],'False 没有构造器。一旦真的得到 False，就能推出任意命题。','False.elim h'],
  contra:['逆否推理','mint','swap',['条件句','否定结论'],'已知 P → Q 和 Q → False，得到 P → False。','fun p => nq (f p)'],
  unpack:['存在消去','sky','exists',['存在证明','处理规则'],'处理规则对任意见证及其证据都要成立，结论不能依赖该局部见证。','Exists.elim h f'],
  twice:['作用两次','gold','chain',['自映射'],'输入自身类型不变的函数，得到连续作用两次的函数。','fun x => f (f x)'],
  choose:['布尔分支','mint','split',['假值分支','真值分支'],'按 false 和 true 的顺序给出两个结果，构造布尔函数。','Bool.rec f t'],
  recur:['自然数递归','gold','chain',['初值','递推规则'],'由初值和接收前驱、前一结果的规则构造函数。','Nat.rec z step'],
  induction:['自然数归纳','lilac','chain',['基础情形','归纳步骤'],'证明关于 0 的命题，并从任意前驱的证据推出后继情形。本系列使用一元谓词。','Nat.rec base step'],
  em:['排中律','berry','split',[],'经典原则。给定命题的类型约束后，提供该命题或其否定的证明。','Classical.em _'],
  dne:['双否消去','berry','swap',['双重否定'],'经典定理。由无法否定 P 得到 P，依赖排中律。','Classical.byContradiction h'],
  split: ['合取消去','lilac','split',['合取','处理规则'],'一份合取证据同时包含两项条件。凡是需要这两项条件的规则，都能使用这份证据。','And.rec k h'],
  andSwap: ['交换合取','mint','swap',['合取'],'将 P ∧ Q 的证明转换成 Q ∧ P 的证明。','And.intro h.right h.left'],
  subst: ['等量代换','gold','subst',['等式','原证明'],'由 x = y 和关于 x 的已知事实，可以得到关于 y 的事实。同一项出现多次时，可选择替换位置。形式上这叫等式消去。','x = y → P x → P y'],
  congr: ['函数保等','berry','congr',['函数','等式'],'把同一个函数作用到等式两端。函数不必可逆。','congrArg f h'],
  app: ['函数应用','sand','apply',['函数','参数'],'把 f : A → B 和 a : A 接进来，输出 f a : B。函数本身也是一个项。','f a'],
  bind: ['函数抽象','sky','lambda',['函数体'],'用指定的局部变量构造函数。把结果接入函数体，输出的函数就不再依赖这个局部变量。','fun x => t'],
  pair: ['合取引入','mint','join',['左证据','右证据'],'把两个已经证明的命题合成一条“并且”的陈述。左右两份证据各有自己的位置。','And.intro hp hq'],
  left: ['取左','sky','left',['合取'],'从 P ∧ Q 的证明里取出 P 的证明。','And.left h'],
  right: ['取右','lilac','right',['合取'],'从 P ∧ Q 的证明里取出 Q 的证明。','And.right h'],
  inl: ['左引入','gold','left',['左证据'],'用 P 的证明构造 P ∨ Q 的证明。先留出 ?Q，接线后由接收端推断右侧命题。','Or.inl hp'],
  inr: ['右引入','berry','right',['右证据'],'用 Q 的证明构造 P ∨ Q 的证明。先留出 ?P，接线后由接收端推断左侧命题。','Or.inr hq'],
  refl: ['自反性','lilac','eq',['项'],'同一个对象必定等于自身。这个基本规则直接来自等式的定义。','Eq.refl x'],
  symm: ['对称性','sky','swap',['等式'],'把 x = y 的证明反转为 y = x 的证明。','Eq.symm h'],
  trans: ['传递性','mint','chain',['第一式','第二式'],'第一式的右端要与第二式的左端一致。由 x = y 和 y = z 得到 x = z。','Eq.trans h₁ h₂'],
  witness: ['存在引入','gold','exists',['见证','证据'],'给出具体的 x : A 和 P x 的证明，得到 ∃ x : A, P x 的证明。','Exists.intro x hx']
}
export function component(kind,task) {
  if(kind==='bind'&&task.features?.abstraction&&!task.features.scope)return ['函数抽象','sky','lambda',['函数体'],'紫色卡片表示函数的输入。证明条件句时，它表示暂时接受的假设。','fun x => …']
  if(kind==='bind'&&task.features?.scope)return ['函数抽象','sky','lambda',['函数体'],'函数需要一个输入，蕴含需要一条临时假设，全称证明需要任取一个对象。三种情形共用同一个抽象元件。','fun x => …']
  if(kind==='bind'||!kind.startsWith('bind'))return parts[kind]
  const [label,tone,art,ports,info]=parts.bind
  const {term,type}=task.given[+kind.slice(4)]
  return ['抽象 '+term,tone,art,ports,info,'fun ('+term+' : '+type+') => …']
}

const family=k=>/^bind\d+$/.test(k)?'bind':k

export function inventory(lessons,lesson){
  const known=lesson.known||lesson.unlock
  return known.flatMap(k=>k==='bind'&&lesson.local.length?lesson.local:[k]).map(kind=>{
    const reason=!lesson.canAdd?'本关不可添加元件':
      kind==='bind'&&!lesson.features?.abstraction?'需要先学习函数抽象':
      !lesson.tools.includes(kind)?'本关限制使用':''
    return {kind,reason}
  })
}

// Each JSON file contains a complete puzzle. The manifest only decides play order.
export function compile(config){
  const {tasks:defs,version,...common}=config
  const entries=version===1?[{taskId:'1'}]:defs
  if(![1,2].includes(version)||!Array.isArray(entries)||!entries.length)throw Error('无效的任务配置 '+common.id)
  const seen=new Set()
  const tasks=entries.map(def=>{
    if(!/^[a-zA-Z0-9_-]+$/.test(def.taskId||'')||seen.has(def.taskId))throw Error('无效或重复的任务编号 '+common.id)
    seen.add(def.taskId)
    return {...compileTask({...def,...common}),taskId:def.taskId}
  })
  return {...tasks[0],config,tasks,unlock:[...new Set(tasks.flatMap(t=>t.unlock))]}
}
function compileTask(config){
  const {id,chapter,components,initialBoard,presentation}=config
  const fail=msg=>{throw Error(id+' · '+msg)}
  if(!/^[\w-]+$/.test(id)||!chapter?.title)fail('无效的关卡标识')
  for(const field of ['title','objective']){
    if(!config[field]?.trim())fail('缺少 '+field)
  }
  const assessment=config.assessment||'proof'
  if(!['proof','subgoals'].includes(assessment))fail('未知的任务验收方式')
  const cases=[config,...(config.additionalCases||[])].map(({inputs,outputs,context})=>{
    if(inputs.length!==config.inputs.length||outputs.length!==config.outputs.length||!outputs.length)fail('案例端口数不同')
    const given=inputs.map(({id,term,type,role,label},i)=>{
      if(id!=='s'+i||!term||!type||!['local','constant','given'].includes(role))fail('输入端口无效')
      return {term,type,...(label?{label}:{}),local:role==='local',constant:role==='constant'}
    })
    const goals=outputs.map(({id,type},i)=>{
      if(id!=='t'+i||!type)fail('输出端口无效')
      return type
    })
    if(assessment==='subgoals'&&goals.some(g=>!g.startsWith('∀ ')))fail('局部子目标练习需要全称目标')
    return {given,goals,assessment,behavior:config.behavior,context:context||''}
  })
  const local=cases[0].given.flatMap((_,i)=>cases.every(t=>t.given[i]?.local)?['bind'+i]:[])
  const kinds=Object.keys(parts).concat(local)
  // Older configurations described the quick tray as a delta.
  const legacy=[...new Set([...(components.base||[]),...(components.add||[])])].filter(k=>!components.remove?.includes(k))
  const recommended=components.recommended??legacy
  const unlock=components.unlock??recommended.map(family)
  const {only,disabled=[],canAdd=true,canDelete=true}=components
  for(const k of [...unlock,...(only||[]),...disabled])if(!Object.hasOwn(parts,k))fail('未知元件 '+k)
  for(const k of recommended)if(!kinds.includes(k))fail('无效的推荐元件 '+k)
  const rules=[]
  const names=ids=>ids.map(k=>parts[k][0]).join('、')
  if(!canAdd||only?.length===0)rules.push('不可添加元件')
  else if(only)rules.push('仅可使用'+names(only))
  if(disabled.length)rules.push('禁用'+names(disabled))
  if(!canDelete)rules.push('不可删除元件')
  const tools=kinds.filter(k=>(!only||only.includes(family(k)))&&!disabled.includes(family(k)))
  const restriction=rules.length?'本关'+rules.join('，')+'。':''
  return {config,id,chapter,presentation,cases,start:initialBoard,tools,unlock,restriction,local,canAdd,
    tray:canAdd?recommended.filter(k=>tools.includes(k)):[],deletable:canDelete,
    name:config.title,task:config.objective,text:config.intro||'',formula:config.example||'',
    hints:config.hints||[],outro:config.outro?.trim()||''}
}
// Reference answers and recommended trays use only the guaranteed toolkit.
export function playableTask(task,done){
  const earned=task.bonuses.filter(b=>done.includes(b.index))
  return {...task,known:[...task.known,...earned.map(b=>b.kind)],
    tools:[...task.tools,...earned.filter(b=>b.allowed).map(b=>b.kind)]}
}
export function course(configs){
  const bonuses=[]
  const lessons=configs.map(compile)
  const chapters=[],ids=new Set(),byId=new Map()
  for(const [i,l] of lessons.entries()){
    if(ids.has(l.id))throw Error('重复关卡 '+l.id)
    ids.add(l.id)
    const requirements=l.config.requires??(i?[lessons[i-1].id]:[])
    if(!Array.isArray(requirements)||requirements.some(k=>!byId.has(k)))throw Error('前置关卡缺失或顺序错误 '+l.id)
    l.requires=requirements.map(k=>byId.get(k))
    const deps=l.requires.map(j=>lessons[j])
    l.optional=l.config.optional===true
    if(!l.optional&&deps.some(d=>d.optional))throw Error('主线不能依赖挑战关 '+l.id)
    l.ancestors=[...new Set(deps.flatMap(d=>[...d.ancestors,byId.get(d.id)]))]
    const inherited=[...new Set(deps.flatMap(d=>[...d.known,...d.rewards]))]
    l.rewards=l.config.proves||[]
    if(l.unlock.some(k=>derived.includes(k))||l.rewards.some(k=>!derived.includes(k)||inherited.includes(k))||
      (l.rewards.length&&l.tasks.some(t=>t.config.assessment==='subgoals')))throw Error('定理来源无效 '+l.id)
    const known=[...new Set([...inherited,...l.unlock])]
    const features=Object.assign({},...deps.map(d=>d.features))
    for(const name of l.config.teaches||[])features[name]=true
    const introduced=new Set(inherited)
    for(const t of l.tasks){
      for(const k of t.unlock)introduced.add(k)
      t.features=features
      t.known=[...introduced]
      t.bonuses=bonuses.filter(b=>!introduced.has(b.kind)).map(b=>({...b,allowed:t.tools.includes(b.kind)}))
      t.tools=t.tools.filter(k=>introduced.has(family(k))&&(k!=='bind'||features.abstraction))
      if(t.tray.some(k=>!t.tools.includes(k)))throw Error('推荐元件尚未引入 '+l.id)
      for(const c of t.cases)c.features=features
    }
    if(l.optional)for(const kind of l.rewards)bonuses.push({kind,index:i})
    Object.assign(l,{known,features,tools:l.tasks[0].tools,bonuses:l.tasks[0].bonuses})
    byId.set(l.id,i)
    const series=l.config.series||{id:1,title:'数学基础'}
    if(chapters.at(-1)?.series.id!==series.id||chapters.at(-1)?.id!==l.chapter.id)chapters.push({...l.chapter,series,start:i,count:0})
    l.chapterIndex=chapters.length-1
    const chapter=chapters.at(-1)
    l.number=(series.id===1?'':series.id+'·')+chapter.id+'-'+(++chapter.count)
  }
  return {lessons,chapters,number:i=>lessons[i].number}
}
export async function loadCourse(){
  async function read(file){
    const response=await fetch(new URL('levels/'+file,import.meta.url))
    if(!response.ok)throw Error('无法读取 '+file)
    return response.json()
  }
  const files=await read('index.json')
  return course(await Promise.all(files.map(read)))
}

// Preserve the course order and the full chapter path, including in filtered results.
function normalise(s){
  return s.normalize('NFKC').toLowerCase().replace(/->/g,'→').replace(/\bforall\b/g,'∀')
    .replace(/\bexists\b(?!\.)/g,'∃').replace(/\s+/g,'')
}
export function findEntries(lessons,query){
  const term=normalise(query)
  const seriesMap=new Map()
  let total=0
  for(const l of lessons){
    const entry=l.config.encyclopedia
    if(!entry)continue
    const series=l.config.series||{id:1,title:'数学基础'}
    const {chapter}=l
    const fields=[entry.title,entry.formula,entry.definition,l.name,l.number,series.title,chapter.title]
    if(term&&!fields.some(s=>normalise(s).includes(term)))continue
    if(!seriesMap.has(series.id))seriesMap.set(series.id,{...series,chapters:[]})
    const group=seriesMap.get(series.id)
    let section=group.chapters.find(c=>c.id===chapter.id)
    if(!section){
      section={id:chapter.id,title:chapter.title,entries:[]}
      group.chapters.push(section)
    }
    section.entries.push(l)
    total++
  }
  return {groups:[...seriesMap.values()],total,searching:!!term}
}

// Labels are derived from placement order and never stored in a circuit.
export function componentLabels(nodes,task){
  const groups=new Map(),labels=new Map()
  for(const {kind,id} of nodes){
    const name=component(kind,task)[0]
    if(!groups.has(name))groups.set(name,[])
    groups.get(name).push(id)
  }
  for(const [name,ids] of groups){
    ids.forEach((id,i)=>labels.set(id,ids.length===1?name:name+' '+(i+1)))
  }
  return labels
}
