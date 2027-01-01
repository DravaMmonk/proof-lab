import {computationKind} from '../core/computation.js'
import {displayType} from '../core/proof.js'
import {checkCreation,program,products} from '../core/creations.js'
import {lower} from '../core/proof-ir.js'
import {parts,primitives,derived,component} from '../core/components.js'
import {taskKey} from './progress.js'
export const taskLabels={construction:'构造',definition:'定义',proof:'证明'}
const proofScopes={
  reduction:{label:'证明归约',result:'归约完成',note:'本题核验从一个陈述到另一个陈述的推导。要得到结论，还需提供起点的证明。'},
  conditional:{label:'条件推导',result:'条件推导完成',note:'本题检验从给定前提到结论的推导。前提本身仍需单独证明。'}
}
export const taskCaption=t=>t.scope?.label||t.kindLabel+'题'
const family=k=>/^bind\d+$/.test(k)?'bind':k

const expandBindings=(kinds,local)=>kinds.flatMap(k=>k==='bind'&&local.length?local:[k])
export function inventory(lessons,lesson){
  const known=lesson.known||lesson.unlock
  return expandBindings(known,lesson.local).map(kind=>{
    const reason=!lesson.canAdd?'本关不可添加元件':
      kind==='bind'&&!lesson.features?.abstraction?'需要先学习函数抽象':
      !lesson.tools.includes(kind)?'本关限制使用':lesson.blocked?.[kind]||''
    return {kind,reason}
  })
}

// Each JSON file contains a complete puzzle. The manifest only decides play order.
export function compile(config){
  const {tasks:defs,version,...common}=config
  const entries=version===1?[{taskId:'1'}]:defs
  if(![1,2].includes(version)||!Array.isArray(entries)||!entries.length)throw Error('无效的任务配置 '+common.id)
  if(common.tutorial!==undefined&&(typeof common.tutorial!=='string'||!common.tutorial.trim()))throw Error('基础教学关需要说明教学内容 '+common.id)
  const seen=new Set()
  const tasks=entries.map(def=>{
    if(!/^[a-zA-Z0-9_-]+$/.test(def.taskId||'')||seen.has(def.taskId))throw Error('无效或重复的任务编号 '+common.id)
    seen.add(def.taskId)
    return {...compileTask({...def,...common}),taskId:def.taskId}
  })
  return {...tasks[0],config,tasks,unlock:[...new Set(tasks.flatMap(t=>t.unlock))]}
}
function compileTask(config){
  const {id,chapter,components,initialBoard,presentation,taskKind}=config
  const fail=msg=>{throw Error(id+' · '+msg)}
  if(!/^[\w-]+$/.test(id)||!chapter?.title)fail('无效的关卡标识')
  for(const field of ['title','objective']){
    if(!config[field]?.trim())fail('缺少 '+field)
  }
  if(typeof taskKind!=='string'||!Object.hasOwn(taskLabels,taskKind))fail('任务题型无效')
  if(config.scope!==undefined&&(!Object.hasOwn(proofScopes,config.scope)||taskKind!=='proof'))
    fail('证明范围无效')
  const matching=presentation.mode==='match'
  const hasCases=taskKind!=='proof'&&presentation.showCases!==false
  if(matching&&taskKind!=='construction')fail('配对任务必须是构造题')
  if(config.workshop){
    if(taskKind==='proof'||config.behavior||config.additionalCases?.length||config.assessment||
      !(config.workshop.rules?.length||config.workshop.recurrence))fail('无效的接线契约')
  }else if(taskKind==='proof'||matching){
    if(config.behavior)fail('此任务不应设置计算规则')
  }else if(computationKind(config.behavior)!==taskKind)fail('缺少对应题型的计算规则')
  if(taskKind==='construction'&&!config.workshop&&(!matching||hasCases)&&!config.additionalCases?.length)fail('构造题需要多个案例')
  const assessment=config.assessment||'proof'
  if(!['proof','subgoals','noChoice'].includes(assessment))fail('未知的任务验收方式')
  if(assessment==='noChoice'&&taskKind!=='proof')fail('公理审查仅用于证明任务')
  const showTerms=presentation.showTerms===true
  if(presentation.showTerms!=null&&typeof presentation.showTerms!=='boolean')fail('显示项名设置无效')
  const cases=[config,...(config.additionalCases||[])].map(({inputs,outputs,context,sample})=>{
    if(config.scope==='conditional'&&!inputs.some(v=>v.role==='given'))fail('条件推导缺少前提')
    if(inputs.length!==config.inputs.length||outputs.length!==config.outputs.length||!outputs.length)fail('案例端口数不同')
    const given=inputs.map(({id,term,type,role,label,trial,axioms},i)=>{
      if(id!=='s'+i||!term||!type||!['local','constant','given'].includes(role))fail('输入端口无效')
      if(trial&&(role!=='constant'||!trial.type||!trial.term||!trial.detail))fail('实例缺少核验依据')
      if(assessment==='noChoice'&&role==='constant'&&
        (!Array.isArray(axioms)||!axioms.every(s=>typeof s==='string')||trial))fail('需提供卡片的公理依赖')
      return {term,type,...(label?{label}:{}),...(trial?{trial}:{}),...(axioms?{axioms}:{}),local:role==='local',constant:role==='constant'}
    })
    const goals=outputs.map(({id,type},i)=>{
      if(id!=='t'+i||!type)fail('输出端口无效')
      return type
    })
    if(assessment==='subgoals'&&goals.some(g=>!g.startsWith('∀ ')))fail('局部子目标练习需要全称目标')
    const goalTerms=outputs.map(({term})=>term)
    if(goalTerms.some(term=>term!=null&&(!showTerms||typeof term!=='string'||!term.trim())))fail('目标项名无效')
    if(sample){
      const natural=x=>Number.isSafeInteger(x)&&x>=0
      if(taskKind!=='construction'||!config.behavior||!sample.label||!given.every(v=>v.constant)||
        !Array.isArray(sample.expected)||sample.expected.length!==goals.length||!sample.expected.every(natural)||
        goals.some(g=>g!=='Nat'&&!(g==='Nat → Nat'&&natural(sample.argument))))fail('数值案例无效')
    }
    const laws=components.laws
    if(laws&&(taskKind!=='proof'||!Object.entries(laws).every(([key,g])=>
      /^law_[a-zA-Z0-9_]+$/.test(key)&&g.term&&g.label&&g.type&&Number.isInteger(g.arity)&&g.arity>=0&&g.arity<=4&&
      (assessment!=='noChoice'||Array.isArray(g.axioms)))))fail('无效的本题规则')
    return {given,goals,...(laws?{laws:structuredClone(laws)}:{}),...(config.phase==='master'?{independent:true}:{}),...(config.workshop?{workshop:config.workshop}:{}),showTerms:showTerms||!!sample,goalTerms,assessment,sample,behavior:config.behavior,context:context||'',symbols:presentation.symbols}
  })
  const local=cases[0].given.flatMap((_,i)=>cases.every(t=>t.given[i]?.local)?['bind'+i]:[])
  const lawKeys=Object.keys(components.laws||{})
  const kinds=Object.keys(parts).concat(local,lawKeys)
  // Older configurations described the quick tray as a delta.
  const legacy=[...new Set([...(components.base||[]),...(components.add||[])])].filter(k=>!components.remove?.includes(k))
  const recommended=components.recommended??legacy
  const unlock=components.unlock??recommended.map(family)
  const {only,disabled=[],canAdd=true,canDelete=true}=components
  for(const k of [...unlock,...(only||[]),...disabled])if(!Object.hasOwn(parts,k))fail('未知元件 '+k)
  for(const k of recommended)if(!kinds.includes(k))fail('无效的推荐元件 '+k)
  const fixedTray=!!only&&!components.dataOnly
  const tray=fixedTray?expandBindings(only,local):recommended
  const rules=[]
  const names=ids=>ids.map(k=>parts[k][0]).join('、')
  if(!canAdd||only?.length===0)rules.push('不可添加元件')
  else if(fixedTray&&!config.workshop)rules.push('仅可使用给定的元件')
  if(!fixedTray&&disabled.length)rules.push('禁用'+names(disabled))
  if(!canDelete)rules.push('不可删除元件')
  const tools=kinds.filter(k=>(!only||only.includes(family(k)))&&!disabled.includes(family(k))&&
    (k!=='probe'||cases.every(c=>c.given.some(g=>g.trial))))
  const restriction=rules.length?'本关'+rules.join('，')+'。':''
  // The active view merges level defaults with a selected task. Clear
  // provenance left by the first task when switching to a different one.
  return {config,id,chapter,hasCases,products:products(config),lawKeys,citedBy:undefined,creationCase:undefined,
    optional:!config.tutorial,presentation,taskKind,kindLabel:taskLabels[taskKind],scope:proofScopes[config.scope],cases,start:initialBoard,tools,unlock,restriction,local,canAdd,
    fixedTray,tray:canAdd?tray.filter(k=>tools.includes(k)):[],deletable:canDelete,
    name:config.title,task:config.objective,text:config.intro||'',formula:config.example||'',
    hints:config.hints||[],outro:config.outro?.trim()||''}
}
// Preserve the authored order even when an optional part is earned later.
function allowedTray(task,tools){
  if(!task.canAdd)return []
  return expandBindings(task.config.components.only,task.local).filter(k=>tools.includes(k))
}
// Reference answers and recommended trays use only the guaranteed toolkit.
export function playableTask(task,done,parts){
  const earned=task.bonuses.filter(b=>done.includes(b.index)||parts?.get(b.kind)?.retained)
  const additional=earned.filter(b=>b.allowed).map(b=>b.kind)
  const tools=[...task.tools,...additional]
  const features={...task.features}
  for(const b of task.skills)if(done.includes(b.index))features[b.name]=true
  const alternative=!task.config.phase&&task.config.alternativeAnswer?.nodes
  return {...task,features,known:[...task.known,...earned.map(b=>b.kind)],
    tools,tray:task.fixedTray?allowedTray(task,tools):[...task.tray,...additional.filter(k=>alternative&&alternative.some(n=>n.kind===k))]}
}
export const resultName=(level,task,example,goal)=>'q_'+level.replaceAll('-','_')+'_'+task+'_'+example+'_'+goal
// Two goals on one board can be checked as separate declarations in the bank.
export const resultAt=(level,task,example,goal)=>task.pair?
  resultName(level,task.pair[goal].taskId,example,0):resultName(level,task.taskId,example,goal)
export function* citedResults(term){
  for(const [,name] of term.matchAll(/\b(q_\w+_\d+_\d+)(?:_law\d+)?\b/g))yield name
}
export function course(configs){
  const bonuses=[],skills=[],sources=new Map(),declarations=new Map(),programs={}
  const lessons=configs.map(compile)
  const chapters=[],ids=new Set(),byId=new Map(),saveKeys=new Set()
  let lastTutorial
  for(const [i,l] of lessons.entries()){
    if(ids.has(l.id))throw Error('重复关卡 '+l.id)
    ids.add(l.id)
    // Inserting practice before a lesson must not make that practice compulsory.
    const requirements=l.config.requires??(lastTutorial?[lastTutorial]:[])
    const proofs=l.config.proofRequires??requirements
    if([requirements,proofs].some(list=>!Array.isArray(list)||list.some(k=>!byId.has(k))))throw Error('前置关卡缺失或顺序错误 '+l.id)
    l.requires=requirements.map(k=>byId.get(k))
    l.proofRequires=proofs.map(k=>byId.get(k))
    const deps=l.proofRequires.map(j=>lessons[j])
    if(!l.optional&&l.requires.some(j=>lessons[j].optional))throw Error('基础教学关不能依赖选做关 '+l.id)
    if(!l.optional)lastTutorial=l.id
    l.ancestors=[...new Set(l.requires.flatMap(j=>[...lessons[j].ancestors,j]))]
    if(l.config.after){
      l.after=byId.get(l.config.after)
      if(!l.optional||!l.requires.includes(l.after))throw Error('练习顺序错误 '+l.id)
    }
    // The route orders practice. Only the original concepts and producers
    // supply rules and evidence when checking a submission.
    l.proofAncestors=[...new Set(l.proofRequires.flatMap(j=>[...lessons[j].proofAncestors,j]))]
    if(l.proofRequires.some(j=>!l.ancestors.includes(j)))throw Error('缺少成果来源 '+l.id)
    const inherited=[...new Set(deps.flatMap(d=>[...d.known,...d.rewards]))]
    if(l.tasks.some(t=>t.config.proves)||l.unlock.some(k=>!Object.hasOwn(primitives,k)))throw Error('仅基础元件可直接引入 '+l.id)
    l.rewards=l.tasks.flatMap(t=>t.products)
    const known=[...new Set([...inherited,...l.unlock])]
    const features=Object.assign({},...deps.map(d=>d.features))
    for(const name of l.config.teaches||[])features[name]=true
    const introduced=new Set(inherited)
    for(const t of l.tasks){
      const key=taskKey(l,t)
      if(saveKeys.has(key))throw Error('重复的任务存档标识 '+key)
      saveKeys.add(key)
      for(const k of t.unlock)introduced.add(k)
      t.features=features
      t.skills=skills.filter(b=>!features[b.name])
      t.known=[...introduced,...t.lawKeys]
      t.bonuses=bonuses.filter(b=>!introduced.has(b.kind)).map(b=>({...b,allowed:t.tools.includes(b.kind)}))
      t.tools=t.tools.filter(k=>t.lawKeys.includes(k)||introduced.has(family(k))&&(k!=='bind'||features.abstraction))
      if(t.fixedTray)t.tray=t.tray.filter(k=>t.tools.includes(k))
      if(t.tray.some(k=>!t.tools.includes(k)))throw Error('推荐元件尚未引入 '+l.id)
      for(const [example,c] of t.cases.entries()){
        c.features=features
        if(c.behavior||c.workshop)c.programs={...programs}
        // Value transfers are explicit and follow the same example on
        // both boards. Equal types alone cannot identify a player's result.
        for(const [n,g] of c.given.entries()){
          const ref=t.config.inputs[n].copyOf
          if(!ref)continue
          if(!g.constant)throw Error('只能接入已构造的常量 '+l.id)
          g.sampleResult=resultName(ref.level,ref.task,example,ref.goal)
          g.label??=g.term
        }
        for(const g of [...c.given,...Object.values(c.laws||{})]){
          if(!g.constant)continue
          for(const name of g.sampleResult?[g.sampleResult]:citedResults(g.term)){
            const source=declarations.get(name)
            if(!source||source.index!==i&&!l.proofAncestors.includes(source.index))
              throw Error('引用未完成的前置成果 '+l.id+' / '+name)
            const producer=lessons[source.index].tasks.find(item=>item.taskId===source.task)
            if(g.sampleResult&&(producer.taskKind!=='construction'||producer.cases.length!==t.cases.length||
                producer.cases[example].goals[source.goal]!==g.type))throw Error('案例输出与输入不符 '+name)
            if(producer.config.assessment==='subgoals')throw Error('不能引用未完成的子目标 '+name)
            if(producer.taskKind==='proof'&&source.case!==0)throw Error('不能引用未提交的辅助证明案例 '+name)
            producer.citedBy??=[]
            if(!producer.citedBy.some(x=>x.index===i&&x.task===t.taskId))
              producer.citedBy.push({index:i,task:t.taskId})
            g.origins??=[]
            if(!g.origins.includes(source))g.origins.push(source)
          }
        }
      }
      const origin={level:l.id,task:t.taskId,index:i}
      t.cases.forEach((c,j)=>c.goals.forEach((_,goal)=>{
        const name=resultAt(l.id,t.config,j,goal)
        if(declarations.has(name))throw Error('重复的证明名称 '+name)
        declarations.set(name,{...origin,goal,case:j})
      }))
      for(const kind of t.products){
        if(!derived.includes(kind)||sources.has(kind))throw Error('元件来源无效 '+l.id+' / '+kind)
        if(kind===t.config.creates){
          t.creationCase=checkCreation(t)
          if(t.taskKind!=='proof')programs[kind]=program(lower(t.config.referenceAnswer,t.cases[t.creationCase]))
        }
        sources.set(kind,{...origin,case:t.creationCase??0})
      }
    }
    // Independent branches can contribute earned tools without gating entry.
    for(const kind of [...l.unlock,...l.rewards])bonuses.push({kind,index:i})
    for(const name of l.config.teaches||[])skills.push({name,index:i})
    Object.assign(l,{known,features,skills:l.tasks[0].skills,tools:l.tasks[0].tools,bonuses:l.tasks[0].bonuses})
    byId.set(l.id,i)
    const series=l.config.series||{id:1,title:'数学基础'}
    // Authored chapter IDs are local to a series. Display numbers follow the full course.
    if(chapters.at(-1)?.series.id!==series.id||chapters.at(-1)?.id!==l.chapter.id){
      chapters.push({...l.chapter,series,number:chapters.length+1,start:i,count:0})
    }
    l.chapterIndex=chapters.length-1
    l.chapter=chapters.at(-1)
    l.number=l.chapter.number+'-'+(++l.chapter.count)
  }
  return {lessons,chapters,sources,number:i=>lessons[i].number}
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
    const fields=[entry.title,entry.formula,displayType(entry.formula),entry.definition,l.name,l.number,series.title,chapter.title]
    if(term&&!fields.some(s=>normalise(s).includes(term)))continue
    if(!seriesMap.has(series.id))seriesMap.set(series.id,{...series,chapters:[]})
    const group=seriesMap.get(series.id)
    let section=group.chapters.find(c=>c.id===chapter.id)
    if(!section){
      section={id:chapter.id,number:chapter.number,title:chapter.title,entries:[]}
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
