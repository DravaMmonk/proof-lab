import {slotIndex} from './term-index.js'
import {notation} from './notation.js'
import {submission} from './submission.js'
import {recordTask,nextMain} from '../course/progress.js'
import {component} from '../core/components.js'
import {cue} from '../assets/sound.js'
import {$,all,clamp,toast,textBtn} from '../ui/dom.js'
import {lessons,data,session,slot,save,unavailable} from '../course/session.js'
import {workspace} from './workspace.js'
import {mission} from '../ui/mission.js'
import {shelf} from '../ui/tray.js'
import {focusCard} from './layout.js'
import {paintTerms,labels,refresh} from './render.js'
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
function submit(){
  const {state,missing}=submission(session)
  if(state==='incomplete'){
    locateNode(missing[0])
    const card=session.lesson.presentation.mode==='match'?'类型卡':'目标卡'
    return toast('还有 '+missing.length+' 张'+card+'未接线。请先接好再试。')
  }
  if(state==='skip'){
    const main=nextMain(data,lessons,session.at)
    const dest=main<0?'返回地图':'继续主线'
    return dialog('跳过本关？','<p>跳过后将'+dest+'。当前方案会保留，跳过不计通关。你可以从地图回来继续挑战。</p>'+
      actionBar(textBtn('close','取消'),primary(main<0?'map':'level:'+main,'确认跳过')))
  }
  workspace.closed=false
  workspace.casesOpen=false
  workspace.trayOpen=workspace.phoneTermsOpen=false
  workspace.termFocus=''
  workspace.port=workspace.sel=workspace.moveTarget=null
  mission()
  if(workspace.phone)shelf()
  paintTerms();refresh()
  const blocked=unavailable(session.board)
  if(blocked){controls();return toast('「'+labels.get(blocked.id)+'」尚未解锁，请先移除或解锁。')}
  if(session.busy){finish();return}
  if(session.checked&&session.report.pass){controls();summary();return}
  session.checked=false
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
    const err=session.report.first
    const conflict=workspace.wiring.invalid.values().next().value
    locateNode(conflict?.split('.')[0]??err.id)
    if(!conflict)$('node-'+err.id)?.classList.add('error')
    const message=notation(session.task,session.report).full(err.msg||'验证未通过，请检查接线。')
    toast(session.report.values[err.id]?.outputConflict?slotIndex()(message):message)
    cue('miss')
  }else{
    recordTask(data,lessons[session.at],session.at,session.lesson,session.board,slot().reference?null:slot().name)
    save();render(true);cue('win');summary()
  }
}

export {locateNode,submit}
