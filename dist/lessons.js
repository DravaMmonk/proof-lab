export const parts = {
  app: ['函数应用','sand','apply',['函数','参数'],'把 f : A → B 和 a : A 接进来，输出 f a : B。函数本身也是一个项。','f a'],
  bind: ['函数抽象','sky','lambda',['函数体'],'用指定的局部变量构造函数。把结果接入函数体，输出的函数就不再依赖这个局部变量。','fun x => t'],
  pair: ['合取引入','mint','join',['左证据','右证据'],'分别证明 P 和 Q，就能组成 P ∧ Q 的证明。顺序会影响类型。','And.intro hp hq'],
  left: ['取左','sky','left',['合取'],'从 P ∧ Q 的证明里取出 P 的证明。','And.left h'],
  right: ['取右','lilac','right',['合取'],'从 P ∧ Q 的证明里取出 Q 的证明。','And.right h'],
  inl: ['左引入','gold','left',['左证据'],'用 P 的证明构造 P ∨ Q 的证明。另一侧命题由目标给出。','Or.inl hp'],
  inr: ['右引入','berry','right',['右证据'],'用 Q 的证明构造 P ∨ Q 的证明。另一侧命题由目标给出。','Or.inr hq'],
  refl: ['自反性','lilac','eq',['项'],'同一个项与它自身相等。给出 x，得到 x = x 的证明。','Eq.refl x'],
  symm: ['对称性','sky','swap',['等式'],'把 x = y 的证明反转为 y = x 的证明。','Eq.symm h'],
  trans: ['传递性','mint','chain',['第一式','第二式'],'第一式的右端要与第二式的左端一致。由 x = y 和 y = z 得到 x = z。','Eq.trans h₁ h₂'],
  witness: ['存在引入','gold','exists',['见证','证据'],'给出具体的 x : A 和 P x 的证明，得到 ∃ x : A, P x 的证明。','Exists.intro x hx']
}
export function component(kind,task) {
  if(!kind.startsWith('bind'))return parts[kind]
  const [label,tone,art,ports,info]=parts.bind
  const {term,type}=task.given[+kind.slice(4)]
  return ['抽象 '+term,tone,art,ports,info,'fun ('+term+' : '+type+') => …']
}

// Each JSON file contains a complete puzzle. The manifest only decides play order.
export function compile(config){
  const {id,chapter,components,initialBoard,presentation}=config
  const fail=msg=>{throw Error(id+' · '+msg)}
  if(config.version!==1||!/^[\w-]+$/.test(id)||!chapter?.title)fail('无效的关卡标识')
  for(const field of ['title','intro','objective','outro']){
    if(!config[field]?.trim())fail('缺少 '+field)
  }
  const cases=[config,...(config.additionalCases||[])].map(({inputs,outputs,context})=>{
    if(inputs.length!==config.inputs.length||outputs.length!==config.outputs.length||!outputs.length)fail('案例端口数不同')
    const given=inputs.map(({id,term,type,role},i)=>{
      if(id!=='s'+i||!term||!type||!['local','constant','given'].includes(role))fail('输入端口无效')
      return {term,type,local:role==='local',constant:role==='constant'}
    })
    const goals=outputs.map(({id,type},i)=>{
      if(id!=='t'+i||!type)fail('输出端口无效')
      return type
    })
    return {given,goals,context:context||''}
  })
  const allowed=new Set([...components.base,...components.add])
  for(const k of components.remove)allowed.delete(k)
  for(const part of allowed){
    if(/^bind\d+$/.test(part)){
      if(cases.some(t=>!t.given[+part.slice(4)]?.local))fail('抽象元件缺少对应局部变量')
    }else if(!Object.hasOwn(parts,part)||part==='bind')fail('未定义的元件 '+part)
  }
  return {config,id,chapter,presentation,cases,start:initialBoard,tools:[...allowed],
    tray:components.canAdd===false?[]:[...allowed],deletable:components.canDelete!==false,
    name:config.title,task:config.objective,text:config.intro,formula:config.example||'',
    hints:config.hints||[],outro:config.outro}
}
export function course(configs){
  const lessons=configs.map(compile)
  const chapters=[],ids=new Set()
  for(const [i,l] of lessons.entries()){
    if(ids.has(l.id))throw Error('重复关卡 '+l.id)
    ids.add(l.id)
    if(chapters.at(-1)?.id!==l.chapter.id)chapters.push({...l.chapter,start:i,count:0})
    l.chapterIndex=chapters.length-1
    const chapter=chapters.at(-1)
    l.number=chapter.id+'-'+(++chapter.count)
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
