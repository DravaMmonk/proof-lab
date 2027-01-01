import {parts,primitives,component} from '../core/components.js'
import {ops} from '../core/workshop/operators.js'
import {displayType} from '../core/proof.js'
import {notation} from '../board/notation.js'
import {icon,partArt} from '../assets/art.js'
import {findResult} from '../course/library.js'
import {originIndex,primitiveForm} from '../course/origin-index.js'
import {lessons,sources,session,canPlace,data} from '../course/session.js'
import {solved} from '../course/progress.js'
import {esc,code,textBtn} from './dom.js'
import {dialog,actionBar,primary} from './dialogs.js'
import {pathPanel} from './summary.js'
import {circuitDiagram} from './circuit.js'
import {sketch,insertSketch} from './notebook.js'

const category={construction:'构造',definition:'定义',proof:'定理'}
const resultType=task=>task.scope?.label||category[task.taskKind]
const location=(level,task)=>level.number+' '+level.name+(level.tasks.length>1?' · 任务 '+(level.tasks.indexOf(task)+1):'')
const sourceLink=(index,task,label,kind)=>textBtn('source:'+index+'/'+task.taskId+(kind?'/'+kind:''),label,'book','review-button')
const leanForm=k=>'<code class="lean-form">'+esc(primitiveForm(k))+'</code>'

function sourceIndex(entry){
  const {rows,basic}=originIndex(entry,session.library)
  const steps=rows.map(({entry,depth,uses,via,inputs,rules,missing},i)=>{
    const {index,task,level,reference}=entry
    const title=location(level,task)
    const {full}=notation(entry.check.ir,entry.check)
    const cited=uses.map(j=>textBtn('source-cite:'+j,'#'+(j+1)+' '+[...via.get(j)].join('、'),null,'origin-cite')).join('')
    const cases=inputs.map(g=>{
      const label=g.label||g.term
      const role=g.trial?'实例':g.constant?'本题规则':'题设'
      return '<li>'+role+' · '+esc(label)+'　'+code(full(displayType(g.type)))+
        (g.trial?'　'+code(full(displayType(g.trial.type))):'')+'</li>'
    }).join('')
    const terms=rules.map(k=>parts[k][0]).join('、')
    return '<li tabindex="-1"><div><b>#'+(i+1)+'</b> '+(i?sourceLink(index,task,title):esc(title))+'</div>'+
      '<small>'+(reference?'开发者参考':esc(entry.slot.name))+(depth?' · 第 '+depth+' 层来源':' · 当前解法')+
      (entry.classical?' · 依赖选择公理':'')+'</small>'+
      (cited?'<p class="origin-links">引用 '+cited+'</p>':'')+(terms?'<p>基础元件　'+esc(terms)+'</p>':'')+
      (cases?'<ul>'+cases+'</ul>':'')+(missing.length?'<p>缺少来源　'+esc(missing.join('、'))+'</p>':'')+'</li>'
  }).join('')
  const forms=basic.map(k=>'<li><b>'+esc(parts[k][0])+'</b> · '+primitives[k]+leanForm(k)+'</li>').join('')
  return '<details class="origin-index"><summary>元件源头索引'+icon('down',16)+'</summary>'+
    '<p class="sub">只列出接到目标的元件和题设。点编号查引用，点关卡名看原接线。</p>'+
    '<ol>'+steps+'</ol>'+(forms?'<h3>基础元件与 Lean 写法</h3><ul>'+forms+'</ul>':'')+'</details>'
}
function references(g){
  return g.origins.map(o=>{
    const level=lessons[o.index],task=level.tasks.find(t=>t.taskId===o.task)
    const entry=findResult(session.library,o)
    const state=!entry?'待完成':entry.reference?'开发者参考':'我的'+resultType(task)
    return sourceLink(o.index,task,state+' · '+location(level,task))
  }).join('')
}
export function origin(kind,context=session.task){
  const law=context.laws?.[kind]
  if(law){
    const {full}=notation(context)
    return '<div class="origin">'+(law.origins?'前置成果 · 仅用于本题':'本题规则 · 仅用于本题')+
      '<p>'+code(full(displayType(law.type)))+'</p>'+(law.origins?references(law):'')+'</div>'
  }
  const k=kind.replace(/^bind\d+$/,'bind')
  if(Object.hasOwn(primitives,k)){
    const level=lessons.find((l,i)=>i<=session.at&&l.unlock.includes(k)&&(i===session.at||lessons[session.at].proofAncestors.includes(i)))
    return '<p class="origin">'+primitives[k]+(level?' · '+esc(level.number+' '+level.name):'')+leanForm(k)+'</p>'
  }
  const {index,task:id}=sources.get(k)
  const task=lessons[index].tasks.find(t=>t.taskId===id)
  const entry=session.library.parts.get(k)
  const title=!entry?'待完成':entry.reference?'开发者参考':entry.consequence?'我的定理':'我的'+resultType(task)
  return '<div class="origin">'+sourceLink(index,task,title+' · '+location(lessons[index],task),k)+
    (entry?.classical?'<p>依赖选择公理</p>':'')+'</div>'
}

function inputSources(report,usedOnly=false){
  const {ir}=report,{full}=notation(ir,report)
  const rules=usedOnly?[]:Object.entries(ir.laws||{}).map(([key,g])=>{
    const placed=ir.nodes.filter(n=>n.op===key)
    return {...g,key,id:(placed.find(n=>ir.used.includes(n.id))||placed[0])?.id}
  })
  return [...ir.given,...rules].filter(g=>g.origins).map(g=>{
    const used=ir.used.includes(g.id)
    if(!used&&usedOnly)return ''
    const locate=usedOnly?'':g.id?textBtn('find-input:'+g.id,'定位卡片','fit','review-button'):
      canPlace(g.key)?textBtn('use-part:'+g.key,'放入元件','tray','review-button'):''
    return '<div class="dependency"><b>'+esc(g.label||lessons[g.origins[0].index].name)+'</b>'+
      (used?'<small class="used">接入目标</small>':'')+
      '<p>'+code(full(displayType(g.type)))+'</p>'+references(g)+locate+'</div>'
  }).join('')
}
export function showInputs(){
  dialog('前置成果','<p>这些卡片引用了前面完成的任务。点开来源，可以沿接线继续追溯。</p>'+
    inputSources(session.report),'reading dependencies bottom-sheet')
}
export function showSource(key){
  const [index,id,requested]=key.split('/'),level=lessons[index]
  const task=level?.tasks.find(t=>t.taskId===id)
  if(!task||index>session.at)return
  const kind=task.products.includes(requested)?requested:task.config.creates
  const entry=findResult(session.library,{level:level.id,task:id})
  const heading=kind?parts[kind][0]:level.name
  const label=entry?(entry.reference?'开发者参考线路':'我的'+resultType(task)+' · '+entry.slot.name):'尚无通过验证的线路'
  let body='<p class="sub">'+esc(location(level,task))+'</p><p class="grading-note">'+esc(label)+'</p>'
  if(ops[kind]?.law){
    const {full}=notation(task.cases[0])
    body+='<p>'+(ops[kind].law.lawNumber?'随这份接线一起验证的规律':'这份接线证明的定理')+'</p>'+code(full(displayType(ops[kind].law.type)))
  }
  if(task.scope)body+='<p>'+esc(task.scope.note)+'</p>'
  let reusable
  if(entry){
    const {check}=entry,{ir}=check
    if(!entry.reference){
      const item={index:+index,shape:sketch(entry.slot.board,task)}
      if(!insertSketch(session.board,session.lesson,item,session.at).reason)reusable=item
    }
    body+=sourceIndex(entry)+'<details'+(ir.used.length<=12?' open':'')+'><summary>内部接线'+icon('down',16)+'</summary>'+
      circuitDiagram(check)+'</details>'+pathPanel(check)
    const dependencies=ir.rules.map(k=>{
      const part=component(k,ir)
      return '<div class="source-rule">'+partArt(part)+'<b>'+esc(part[0])+'</b>'+origin(k,ir)+'</div>'
    }).join('')
    const inputs=inputSources(check,true)
    if(dependencies||inputs)body+='<h3>用到的元件与成果</h3>'+dependencies+inputs
  }
  const incomplete=entry&&kind&&!session.library.parts.has(kind)&&level.tasks.find(t=>!solved(data,level,t))
  if(incomplete)body+='<p class="grading-note">这份解法已通过。完成同一关的其余任务后，就能使用这个元件。</p>'
  const target=incomplete||task
  const here=Number(index)===session.at&&target.taskId===session.lesson.taskId
  const jump=here?'':textBtn('source-level:'+index+'/'+target.taskId,incomplete?'继续完成本关':entry?'回到来源任务':'前往完成','flag')
  const insert=kind&&canPlace(kind)?primary('use-part:'+kind,'放入元件','tray'):''
  const copy=reusable?textBtn('reuse:0','放入内部接线','wire'):''
  const d=dialog(heading,body+actionBar(jump,copy,insert),'reading dependencies source-sheet bottom-sheet')
  if(reusable)d.proofEntries=[reusable]
}
