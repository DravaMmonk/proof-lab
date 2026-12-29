import {slotIndex} from './term-index.js'
import {notation} from './notation.js'
import {submission} from './submission.js'
import {buildLibrary,usesPreview,submitSolution} from '../course/library.js'
import {nextUnfinished,nextTutorial} from '../course/progress.js'
import {component} from '../core/components.js'
import {cue} from '../assets/sound.js'
import {$,all,clamp,toast,textBtn} from '../ui/dom.js'
import {lessons,data,hardMode,session,slot,save,unavailable} from '../course/session.js'
import {workspace} from './workspace.js'
import {mission} from '../ui/mission.js'
import {shelf} from '../ui/tray.js'
import {focusCard} from './layout.js'
import {paintReadings,paintTerms,labels,refresh} from './render.js'
import {controls} from '../ui/toolbar.js'
import {render,stopRun} from './board.js'
import {dialog,actionBar,primary} from '../ui/dialogs.js'
import {summary} from '../ui/summary.js'

// Walk only the submitted circuit, in dependency order. No stored solutions are needed.
function trace(){
  const {report,board,task}=session
  if(report.judgments)return report.results.map((_,i)=>board.links['t'+i+'.0']||'t'+i)
  const steps=[],visited=new Set(),errors=new Set()
  function visit(id){
    if(!id||visited.has(id))return
    visited.add(id)
    const value=report.values[id]
    if(!value)return
    const node=board.nodes.find(n=>n.id===id)
    if(node)component(node.kind,task)[3].forEach((_,i)=>visit(board.links[id+'.'+i]))
    if(value.msg&&value.id!==id)return
    steps.push(id)
    if(value.msg)errors.add(value.msg)
  }
  report.results.forEach((result,i)=>{
    visit(board.links['t'+i+'.0'])
    if(result.msg&&!errors.has(result.msg)){
      steps.push('t'+i)
      errors.add(result.msg)
    }
  })
  return steps
}
function locateNode(id,force=false){
  const el=$('node-'+id)
  if(!el)return
  focusCard(el,force)
  refresh()
}
function skipLevel(){
  if(!lessons[session.at].optional)return
  const next=nextUnfinished(data,lessons,session.at)
  const basic=nextTutorial(data,lessons,session.at)
  const dest=next<0?'返回地图':'进入 '+lessons[next].number
  const gap=next>session.at+1&&lessons.slice(session.at+1,next).some(l=>l.ancestors.includes(session.at))
  const note=gap?'需要本关成果的题，等你回来完成后再做。':''
  const shortcut=basic>next?textBtn('level:'+basic,'直达主线 '+lessons[basic].number):''
  dialog('跳过本关？','<p>跳过后将'+dest+'。当前方案和已完成的任务都会保留，跳过不计通关。'+note+'</p>'+
    actionBar(shortcut,textBtn('close','取消'),primary(next<0?'map':'level:'+next,'确认跳过')))
}
function submit(){
  const {state}=submission(session)
  if(state==='skip')return skipLevel()
  workspace.closed=false
  if(!session.task.workshop)workspace.casesOpen=session.lesson.taskKind!=='proof'
  workspace.trayOpen=workspace.phoneTermsOpen=false
  workspace.termFocus=''
  workspace.port=workspace.sel=workspace.moveTarget=null
  mission()
  if(workspace.phone)shelf()
  paintReadings();paintTerms();refresh()
  const blocked=unavailable(session.board)
  if(blocked){controls();return toast('「'+labels.get(blocked.id)+'」尚未解锁，请先移除或解锁。')}
  if(session.busy){finish();return}
  if(session.checked&&session.report.pass){controls();summary();return}
  session.checked=false
  if(hardMode())return finish()
  const steps=trace()
  let step=0
  function advance(){
    all('.tracing').forEach(el=>el.classList.remove('tracing'))
    const id=steps[step++]
    if(!id){finish();return}
    $('node-'+id)?.classList.add('tracing')
    session.busy=setTimeout(advance,clamp(1350/steps.length,85,225))
  }
  session.busy=setTimeout(advance,50);controls()
}
function finish(){
  stopRun()
  session.checked=true
  if(!session.report.pass){
    render()
    if(hardMode()){
      $('announcement').textContent='未通过'
      cue('miss')
      return
    }
    const err=session.report.first
    const conflict=workspace.wiring.invalid.values().next().value
    locateNode(conflict?.split('.')[0]??err.id)
    if(!conflict)$('node-'+err.id)?.classList.add('error')
    const message=notation(session.task,session.report).full(err.msg||'验证未通过，请检查接线。')
    toast(session.report.values[err.id]?.outputConflict?slotIndex()(message):message)
    cue('miss')
  }else{
    const preview=slot().reference||usesPreview(session.report.ir,session.library)
    session.reopened=submitSolution(data,lessons,session.at,session.lesson,session.board,preview?null:slot().name)
    if(session.lesson.products.length||session.lesson.citedBy||lessons[session.at].rewards.length)session.library=buildLibrary(lessons,data,session.at)
    save();render(true);cue('win');summary()
  }
}

export {locateNode,submit,skipLevel}
