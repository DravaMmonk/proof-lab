import {notation} from '../board/notation.js'
import {displayType} from '../core/proof.js'
import {compareTerms,proofPath,formatLean,summaryKind} from './proof-summary.js'
import {parts} from '../core/components.js'
import {icon} from '../assets/art.js'
import {airship} from '../assets/scenery.js'
import {esc,btn,textBtn,code} from './dom.js'
import {lessons,number,data,taskLabel,hasNextTask,session,unlocked} from '../course/session.js'
import {nextMain} from '../course/progress.js'
import {levelTitle} from './map.js'
import {dialog,actionBar,primary} from './dialogs.js'

function pathPanel(res,preview=false){
  const {given,steps}=proofPath(res)
  const {full}=notation(res.ir,res)
  const goals=res.ir.goals.map(g=>code(full(displayType(g.statement)))).join('、')
  const facts=(title,items)=>items.length?'<div><b>'+title+'</b><div class="proof-givens">'+
    items.map(g=>code(full((g.label||g.term)+' : '+displayType(g.type)))).join('')+'</div></div>':''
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
  if(lesson.presentation.compareTerms){
    const pairs=compareTerms(lesson.config,session.task,report)
    const {full}=notation(session.task,report)
    const line=(label,key)=>'<div><b>'+label+'</b><div>'+pairs.map(p=>code(full(p[key]+' : '+displayType(p.goal)))).join('、')+'</div></div>'
    return '<div class="outcomes"><h3>同一个目标，不同的项</h3><div class="proof-statement">'+
      line('你的答案','term')+line('另一种答案','other')+'</div></div>'
  }
  const row=(input,output)=>'<li>'+code(input)+'<span aria-label="得到">→</span>'+code(output)+icon('check',16)+'</li>'
  if(lesson.taskKind==='proof')return ''
  const definition=lesson.taskKind==='definition'
  const title=definition?'函数计算':'全部 '+report.examples.length+' 组输入通过'
  const {checks,calls}=report.results[0]
  const context=definition&&calls[0].context?'<p>'+esc(calls[0].context)+'</p>':''
  const equations=definition&&lesson.config.behavior!=='flip'?checks.map(c=>code(c.input+' → '+c.output)).join('，'):''
  const rows=definition?calls.map(c=>row(c.input,c.output)):
    report.examples.map((results,i)=>{
      const c=lesson.cases[i]
      if(c.sample){
        const output=results.map((r,j)=>c.goals[j]==='Nat → Nat'?'中间函数输入 '+c.sample.argument+' 得 '+r.output:r.output).join('，')
        return row(c.sample.label,output)
      }
      if(results[0].output)return row(c.given[0].term,results[0].output)
      const inputs=c.given.map(v=>v.term).join('，')
      const outputs=results.map(r=>r.term+' : '+r.goal).join('，')
      return row(inputs,outputs)
    })
  return '<div class="outcomes"><h3>'+title+'</h3>'+context+'<ul>'+rows.join('')+'</ul>'+
    (equations?'<p>一般规则　'+equations+'</p>':'')+'</div>'
}
function summaryAdvance(){
  if(hasNextTask())return primary('nextTask','下一任务','taskNext')
  const next=lessons[session.at+1]
  if(next?.optional||!unlocked(session.at+1)){
    const challenge=next?.optional&&unlocked(session.at+1)?textBtn('level:'+(session.at+1),'选做挑战'):''
    const main=nextMain(data,lessons,session.at)
    return challenge+(main<0?primary('map','地图'):primary('level:'+main,'继续主线'))
  }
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
  const heading=kind==='subgoals'?'子目标推导':session.lesson.kindLabel+'过程'
  const scope=session.lesson.scope
  const result=scope?.result||{construction:'构造通过',definition:'定义通过',proof:'证明成立'}[kind]
  const title=kind==='subgoals'?'已找到全部子目标':hasNextTask()?taskLabel()+' · '+result:scope?result:session.lesson.optional?'挑战通过':cleared?series.title+' · 主线通关':result
  dialog(title,'<div class="won">'+airship()+'<h3>'+number(session.at)+'　'+levelTitle(session.lesson)+'</h3>'+
    (session.lesson.outro?'<p>'+esc(session.lesson.outro)+'</p>':'')+
    (scope?'<p class="grading-note">'+scope.note+'</p>':'')+'</div>'+
    prize+outcomePanel(session.lesson,session.report)+'<div class="proof-heading"><h3>'+heading+'</h3>'+textBtn('reference-check','参考核验','check','review-button')+'</div>'+pathPanel(session.report,kind!=='subgoals'&&session.lesson.presentation.mode!=='match')+
    actionBar(textBtn('close','留在本关'),summaryAdvance()),'success bottom-sheet')
}

export {summary,pathPanel}
