import {proofPath,formatLean} from './proof-summary.js'
import {parts} from '../core/components.js'
import {icon} from '../assets/art.js'
import {airship} from '../assets/scenery.js'
import {esc,textBtn,code} from './dom.js'
import {lessons,number,data,taskLabel,hasNextTask,session,unlocked} from '../course/session.js'
import {star} from './map.js'
import {dialog,actionBar,primary} from './dialogs.js'

function pathPanel(res){
  const {given,steps}=proofPath(res)
  const goals=res.ir.goals.map(g=>code(g.statement)).join('、')
  const facts=given.map(g=>code(g.term+' : '+g.type)).join('')
  const rows=steps.map(({title,text,refs},i)=>{
    const body=text.map(fragment=>typeof fragment==='string'?esc(fragment):code(fragment.math)).join('')
    return '<li><span class="proof-ordinal" aria-hidden="true">'+(i+1)+'</span><div><strong>'+esc(title)+'</strong>'+
      (refs.length?'<small>由第 '+refs.join('、')+' 步</small>':'')+'<p>'+body+'</p></div></li>'
  }).join('')
  return '<div class="proof-path">'+
    '<div class="proof-statement"><div><b>目标</b><div>'+goals+'</div></div>'+
    (facts?'<div><b>已知</b><div class="proof-givens">'+facts+'</div></div>':'')+'</div>'+
    '<ol class="proof-steps">'+rows+'</ol>'+
    (res.ir.behavior?'<p class="behavior-ok">构造的函数也通过了计算检查。</p>':'')+
    (res.judgments?'':'<details class="origin"><summary>查看 Lean 表达式预览'+icon('down',17)+'</summary><pre tabindex="0">'+esc(formatLean(res.code))+'</pre></details>')+'</div>'
}
function summaryAdvance(){
  if(hasNextTask())return primary('nextTask','下一任务','taskNext')
  if(!data.done.includes(session.at))return primary('prevTask','上一任务','taskBack')
  // Replaying a solved level follows the map, including optional challenges.
  const next=lessons[session.at+1]
  if(!next||!unlocked(session.at+1))return primary('fullmap','完整地图')
  const title=next.config.series.id!==session.lesson.config.series.id?'下一系列':next.chapterIndex!==session.lesson.chapterIndex?'下一章':'下一关'
  return primary('level:'+(session.at+1),title)
}
function summary(){
  const series=session.lesson.config.series
  const cleared=lessons.every((l,i)=>l.config.series.id!==series.id||l.optional||data.done.includes(i))
  const earned=lessons[session.at].rewards
  const prize=earned.length&&!hasNextTask()&&data.done.includes(session.at)?
    '<div class="earned">后续关卡可用 · '+earned.map(k=>esc(parts[k][0])).join('、')+'</div>':''
  const partial=!!session.report.judgments
  const heading=partial?'子目标推导':(session.task.behavior||session.lesson.presentation.mode!=='proof')?'构造过程':'证明过程'
  const title=partial?'已找到全部子目标':hasNextTask()?taskLabel()+'通过':session.lesson.optional?'挑战通过':cleared?series.title+' · 主线通关':'验证通过'
  dialog(title,'<div class="won">'+airship()+'<h3>'+number(session.at)+(session.lesson.optional?star:'')+'　'+esc(session.lesson.name)+'</h3>'+
    (session.lesson.outro?'<p>'+esc(session.lesson.outro)+'</p>':'')+'</div>'+
    prize+'<div class="proof-heading"><h3>'+heading+'</h3></div>'+pathPanel(session.report)+
    actionBar(textBtn('close','留在本关'),summaryAdvance()),'success bottom-sheet')
}

export {summary}
