import {verifiedCases} from './case-picker.js'
import {advanced} from '../course/advanced.js'
import {notation} from '../board/notation.js'
import {displayType} from '../core/proof.js'
import {compareTerms,proofPath,formatLean,summaryKind} from './proof-summary.js'
import {parts} from '../core/components.js'
import {icon,partArt} from '../assets/art.js'
import {airship} from '../assets/scenery.js'
import {esc,formulaMarkup,btn,textBtn,code} from './dom.js'
import {lessons,number,data,hardMode,taskLabel,hasNextTask,session} from '../course/session.js'
import {tutorialProgress} from '../course/progress.js'
import {workspace} from '../board/workspace.js'
import {findResult} from '../course/library.js'
import {levelTitle} from './map.js'
import {solutionButton} from './solutions.js'
import {dialog,actionBar,primary} from './dialogs.js'

function pathPanel(res,preview=false){
  const {given,steps}=proofPath(res)
  const {full,proofs}=notation(res.ir,res)
  const goals=res.ir.goals.map(g=>code(full(displayType(g.statement)))).join('、')
  const facts=(title,items)=>items.length?'<div><b>'+title+'</b><div class="proof-givens">'+
    items.map(g=>code((proofs.get(g.id)??full(g.label||g.term))+' : '+full(displayType(g.type)))).join('')+'</div></div>':''
  const inputs=res.ir.symbols?
    facts('前提',given.filter(g=>!g.constant))+facts('已知',given.filter(g=>g.constant)):facts('已知',given)
  const rows=steps.map(({id,title,text,refs},i)=>{
    const locate=res===session.report&&document.getElementById('node-'+id)
    const label=locate?btn('proof-step:'+id,'在画布上查看第 '+(i+1)+' 步 · '+title,null,'step-link','',esc(title)+icon('fit',15)):'<strong>'+esc(title)+'</strong>'
    const body=text.map(fragment=>typeof fragment==='string'?esc(fragment):code(full(displayType(fragment.math)))).join('')
    return '<li><span class="proof-ordinal" aria-hidden="true">'+(i+1)+'</span><div>'+label+
      (refs.length?'<small>由第 '+refs.join('、')+' 步</small>':'')+'<p>'+body+'</p></div></li>'
  }).join('')
  return '<div class="proof-path">'+
    '<div class="proof-statement"><div><b>目标</b><div>'+goals+'</div></div>'+
    inputs+'</div>'+
    '<ol class="proof-steps">'+rows+'</ol>'+
    (preview?'<details class="origin"><summary>Lean 预览'+icon('down',17)+'</summary>'+
      '<p class="sub">这是由你的接线生成的 Lean 代码。游戏已检查接线，Lean 离线核验仅覆盖内置参考答案。</p>'+
      '<pre tabindex="0">'+esc(formatLean(res.code))+'</pre>'+textBtn('copy','复制代码','copy')+'</details>':'')+'</div>'
}
function outcomePanel(lesson,report){
  if(hardMode())return ''
  if(report.ir.workshop&&lesson.hasCases){
    const {scope,work}=report.certificate
    return '<div class="outcomes"><h3>'+esc(scope)+'</h3>'+
      (work?'<p class="checked-law">'+formulaMarkup(work)+'。</p>':'')+verifiedCases(lesson,session.task,report)+'</div>'
  }
  if(lesson.presentation.compareTerms){
    const pairs=compareTerms(lesson.config,session.task,report)
    const {full}=notation(session.task,report)
    const line=(label,key)=>'<div><b>'+label+'</b><div>'+pairs.map(p=>code(full(p[key]+' : '+displayType(p.goal)))).join('、')+'</div></div>'
    return '<details class="outcomes"><summary>展开参考解法对照'+icon('down',17)+'</summary><div class="proof-statement">'+
      line('你的答案','term')+line('另一种答案','other')+'</div></details>'
  }
  if(!lesson.hasCases)return ''
  const definition=lesson.taskKind==='definition'
  const title=definition?'函数计算':'全部 '+report.examples.length+' 组输入通过'
  const {checks}=report.results[0]
  const equations=definition&&lesson.config.behavior!=='flip'?checks.map(c=>code(c.input+' → '+c.output)).join('，'):''
  return '<div class="outcomes"><h3>'+title+'</h3>'+verifiedCases(lesson,session.task,report)+
    (equations?'<p>一般规则　'+equations+'</p>':'')+'</div>'
}
function summaryAdvance(){
  const back=session.sourceTrail.at(-1)
  if(back&&(data.done.includes(session.at)||back.level===session.at))return primary('return-source','返回原题','undo')
  if(workspace.map.canContinue)return primary('continue','继续','start')
  if(hasNextTask())return primary('nextTask','下一任务','taskNext')
  return ''
}
function resultCard(level,task){
  const next=task.citedBy?.[0]
  if(!next||task.products.length)return ''
  const entry=findResult(session.library,{level:level.id,task:task.taskId})
  const to=lessons[next.index]
  const destination=to===level?'本关任务 '+(to.tasks.findIndex(t=>t.taskId===next.task)+1):to.number+' '+to.name
  const title=entry?.reference?'开发者参考线路':entry?'已收录 · '+(task.scope?.label||task.kindLabel+'成果'):'请亲自完成并提交'
  return '<div class="earned">'+btn('source:'+session.at+'/'+task.taskId,'查看来源 · '+title,null,'earned-part','',
    icon('book',22)+'<span><b>'+title+'</b><small>'+esc(destination)+' 会用到这份成果</small></span>'+icon('down',15))+'</div>'
}
function summary(){
  const series=session.lesson.config.series
  const cleared=lessons.every((l,i)=>l.config.series.id!==series.id||data.done.includes(i))
  const level=lessons[session.at],complete=data.done.includes(session.at)
  const earned=level.tasks.flatMap(t=>complete||t.taskId===session.lesson.taskId?t.products.map(k=>({t,k})):[])
  const prize=earned.length?'<div class="earned">'+earned.map(({t,k})=>{
    const part=parts[k],entry=session.library.parts.get(k)
    const note=!complete&&!entry?.retained?'完成本关后可用':entry?.reference?'开发者参考线路':entry?'已收录 · 后续关卡可用':'请亲自完成并提交'
    return btn('source:'+session.at+'/'+t.taskId+'/'+k,'查看来源 · '+part[0],null,'earned-part','',
      partArt(part)+'<span><b>'+esc(part[0])+'</b><small>'+note+'</small></span>'+icon('book',18))
  }).join('')+'</div>':''
  const kind=summaryKind(session.lesson,session.report)
  const reference=hardMode()?'':textBtn('reference-check','参考核验','check','review-button')
  const heading=kind==='subgoals'?'子目标推导':session.lesson.kindLabel+'过程'
  const scope=session.lesson.scope
  const result=scope?.result||{construction:'构造通过',definition:'定义通过',proof:'证明成立'}[kind]
  const rank=advanced(level)
  const basics=tutorialProgress(data,lessons)
  const lastTutorial=!level.optional&&basics.done===basics.total&&session.at===lessons.findLastIndex(l=>!l.optional)
  const finish=cleared?series.title+' · 全部通过':lastTutorial?'主线全部完成':rank?rank.label+'通过':result
  const title=kind==='subgoals'?'已找到全部子目标':hasNextTask()?taskLabel()+' · '+result:scope&&!lastTutorial?result:finish
  const advance=summaryAdvance()
  const footer=workspace.map.browsing?
    actionBar(textBtn('atlas:return','回到关卡','back'),primary('close','继续探索','map')):
    actionBar(textBtn('close','留在本关','close'),
      advance?textBtn('map','地图','map'):primary('map','继续探索','map'),advance)
  dialog(title,'<div class="won">'+airship()+'<h3>'+number(session.at)+'　'+levelTitle(session.lesson)+'</h3>'+
    (session.lesson.outro?'<p>'+formulaMarkup(notation(session.task).prose(session.lesson.outro))+'</p>':'')+
    (scope?'<p class="grading-note">'+scope.note+'</p>':'')+'</div>'+
    (session.reopened?.length?'<p class="grading-note">这份新解法改变了后续线路的结果。已保留原方案，请从 '+number(session.reopened[0])+' 重新检验。</p>':'')+
    prize+resultCard(level,session.lesson)+solutionButton()+outcomePanel(session.lesson,session.report)+'<div class="proof-heading"><h3>'+heading+'</h3>'+reference+'</div>'+pathPanel(session.report,!session.task.workshop&&kind!=='subgoals'&&session.lesson.presentation.mode!=='match')+
    footer,'success bottom-sheet')
}

export {summary,pathPanel}
