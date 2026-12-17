import {notation} from '../board/notation.js'
import {displayType} from '../core/proof.js'
import {proofPath,formatLean,summaryKind} from './proof-summary.js'
import {parts} from '../core/components.js'
import {icon} from '../assets/art.js'
import {airship} from '../assets/scenery.js'
import {esc,textBtn,code} from './dom.js'
import {lessons,number,data,taskLabel,hasNextTask,session,unlocked} from '../course/session.js'
import {levelTitle} from './map.js'
import {dialog,actionBar,primary} from './dialogs.js'

function pathPanel(res,preview=false){
  const {given,steps}=proofPath(res)
  const {full}=notation(res.ir,res)
  const goals=res.ir.goals.map(g=>code(full(displayType(g.statement)))).join('、')
  const facts=given.map(g=>code(full(g.term+' : '+displayType(g.type)))).join('')
  const rows=steps.map(({title,text,refs},i)=>{
    const body=text.map(fragment=>typeof fragment==='string'?esc(fragment):code(full(displayType(fragment.math)))).join('')
    return '<li><span class="proof-ordinal" aria-hidden="true">'+(i+1)+'</span><div><strong>'+esc(title)+'</strong>'+
      (refs.length?'<small>由第 '+refs.join('、')+' 步</small>':'')+'<p>'+body+'</p></div></li>'
  }).join('')
  return '<div class="proof-path">'+
    '<div class="proof-statement"><div><b>目标</b><div>'+goals+'</div></div>'+
    (facts?'<div><b>已知</b><div class="proof-givens">'+facts+'</div></div>':'')+'</div>'+
    '<ol class="proof-steps">'+rows+'</ol>'+
    (res.ir.behavior?'<p class="behavior-ok">'+(res.ir.goals[0].statement==='Prop'?'构造的命题与目标一致。':'构造的函数也通过了计算检查。')+'</p>':'')+
    (preview?'<details class="origin"><summary>Lean 预览'+icon('down',17)+'</summary>'+
      '<p class="sub">这是由你的接线生成的 Lean 代码。游戏已检查接线，Lean 离线核验仅覆盖内置参考答案。</p>'+
      '<pre tabindex="0">'+esc(formatLean(res.code))+'</pre>'+textBtn('copy','复制代码','copy')+'</details>':'')+'</div>'
}
function summaryAdvance(){
  if(hasNextTask())return primary('nextTask','下一任务','taskNext')
  // Follow map availability even when earlier tasks were skipped.
  const next=lessons[session.at+1]
  if(!next||!unlocked(session.at+1))return primary('map','地图')
  const title=next.config.series.id!==session.lesson.config.series.id?'下一系列':next.chapterIndex!==session.lesson.chapterIndex?'下一章':'下一关'
  return primary('level:'+(session.at+1),title)
}
function summary(){
  const series=session.lesson.config.series
  const cleared=lessons.every((l,i)=>l.config.series.id!==series.id||l.optional||data.done.includes(i))
  const earned=lessons[session.at].rewards
  const prize=earned.length&&!hasNextTask()&&data.done.includes(session.at)?
    '<div class="earned">后续关卡可用 · '+earned.map(k=>esc(parts[k][0])).join('、')+'</div>':''
  const kind=summaryKind(session.lesson,session.report)
  const heading={subgoals:'子目标推导',construction:'构造过程',proof:'证明过程'}[kind]
  const title=kind==='subgoals'?'已找到全部子目标':hasNextTask()?taskLabel()+'通过':session.lesson.optional?'挑战通过':cleared?series.title+' · 主线通关':'验证通过'
  dialog(title,'<div class="won">'+airship()+'<h3>'+number(session.at)+'　'+levelTitle(session.lesson)+'</h3>'+
    (session.lesson.outro?'<p>'+esc(session.lesson.outro)+'</p>':'')+'</div>'+
    prize+'<div class="proof-heading"><h3>'+heading+'</h3></div>'+pathPanel(session.report,kind==='proof')+
    actionBar(textBtn('close','留在本关'),summaryAdvance()),'success bottom-sheet')
}

export {summary,pathPanel}
