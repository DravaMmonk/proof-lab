import {parts,primitives} from '../core/components.js'
import {displayType} from '../core/proof.js'
import {notation} from '../board/notation.js'
import {icon,partArt} from '../assets/art.js'
import {findResult} from '../course/library.js'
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
const sourceLink=(index,task,label)=>textBtn('source:'+index+'/'+task.taskId,label,'book','review-button')
export function origin(kind){
  const k=kind.replace(/^bind\d+$/,'bind')
  if(Object.hasOwn(primitives,k)){
    const level=lessons.find((l,i)=>i<=session.at&&l.unlock.includes(k)&&(i===session.at||lessons[session.at].ancestors.includes(i)))
    return '<p class="origin">'+primitives[k]+(level?' · '+esc(level.number+' '+level.name):'')+'</p>'
  }
  const {index,task:id}=sources.get(k)
  const task=lessons[index].tasks.find(t=>t.taskId===id)
  const entry=session.library.parts.get(k)
  const title=!entry?'待完成':entry.reference?'开发者参考':'我的'+resultType(task)
  return '<div class="origin">'+sourceLink(index,task,title+' · '+location(lessons[index],task))+
    (entry?.classical?'<p>依赖选择公理</p>':'')+'</div>'
}

function inputSources(report,usedOnly=false){
  const {ir}=report,{full}=notation(ir,report)
  return ir.given.filter(g=>g.origins).map(g=>{
    const used=ir.used.includes(g.id)
    if(!used&&usedOnly)return ''
    const links=g.origins.map(o=>{
      const level=lessons[o.index],task=level.tasks.find(t=>t.taskId===o.task)
      const entry=findResult(session.library,o)
      const state=!entry?'待完成':entry.reference?'开发者参考':'我的'+resultType(task)
      return sourceLink(o.index,task,state+' · '+location(level,task))
    }).join('')
    const locate=usedOnly?'':textBtn('find-input:'+g.id,'定位卡片','fit','review-button')
    return '<div class="dependency"><b>'+esc(g.label||lessons[g.origins[0].index].name)+'</b>'+
      (used?'<small class="used">接入目标</small>':'')+
      '<p>'+code(full(displayType(g.type)))+'</p>'+links+locate+'</div>'
  }).join('')
}
export function showInputs(){
  dialog('前置成果','<p>这些卡片引用了前面完成的任务。点开来源，可以沿接线继续追溯。</p>'+
    inputSources(session.report),'reading dependencies bottom-sheet')
}
export function showSource(key){
  const [index,id]=key.split('/'),level=lessons[index]
  const task=level?.tasks.find(t=>t.taskId===id)
  if(!task||index>session.at)return
  const kind=task.config.creates,entry=findResult(session.library,{level:level.id,task:id})
  const heading=kind?parts[kind][0]:level.name
  const label=entry?(entry.reference?'开发者参考线路':'我的'+resultType(task)+' · '+entry.slot.name):'尚无通过验证的线路'
  let body='<p class="sub">'+esc(location(level,task))+'</p><p class="grading-note">'+esc(label)+'</p>'
  if(task.scope)body+='<p>'+esc(task.scope.note)+'</p>'
  let reusable
  if(entry){
    const {check}=entry,{ir}=check
    if(!entry.reference){
      const item={index:+index,shape:sketch(entry.slot.board,task)}
      if(!insertSketch(session.board,session.lesson,item,session.at).reason)reusable=item
    }
    body+='<details'+(ir.used.length<=12?' open':'')+'><summary>内部接线'+icon('down',16)+'</summary>'+
      circuitDiagram(check)+'</details>'+pathPanel(check)
    const dependencies=ir.rules.map(k=>'<div class="source-rule">'+partArt(parts[k])+'<b>'+esc(parts[k][0])+'</b>'+origin(k)+'</div>').join('')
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
