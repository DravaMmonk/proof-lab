import {inputLabel} from './port-display.js'
import {notation} from './notation.js'
import {displayType} from '../core/proof.js'
import {obligations} from '../ui/notebook.js'
import {recordTask} from '../course/progress.js'
import {component} from '../core/components.js'
import {cue} from '../assets/sound.js'
import {$,all,esc,clamp,toast} from '../ui/dom.js'
import {lessons,data,session,slot,save,unavailable} from '../course/session.js'
import {workspace} from './workspace.js'
import {mission} from '../ui/mission.js'
import {shelf} from '../ui/tray.js'
import {position,applyView,deskSpace} from './layout.js'
import {nodeOf,boardFormula,paintTerms,labels,refresh} from './render.js'
import {controls} from '../ui/toolbar.js'
import {render,stopRun} from './board.js'
import {dialog} from '../ui/dialogs.js'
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
function locateNode(id){
  const el=$('node-'+id)
  if(!el)return
  const [x,y]=position(id)
  const {top,bottom}=workspace.phone?{top:0,bottom:0}:deskSpace()
  workspace.camera.x=-x*workspace.camera.z
  workspace.camera.y=-y*workspace.camera.z+(workspace.phone?-workspace.size.h*.09:(top+bottom)/2-workspace.size.cy)
  applyView();refresh()
}
function showObligations(){
  const r=session.report,items=obligations(r)
  const html=items.map(({port,type,locals},i)=>{
    const id=nodeOf(port),n=+port.split('.')[1]
    const name=labels.get(id)
    const header=name?name+' · 输入 '+(n+1):'目标 '+(+id.slice(1)+1)
    const context=locals.map(k=>r.values[k].term+' : '+displayType(r.values[k].type))
    return '<button class="goal-card" data-do="find-hole:'+i+'"><strong>'+esc(header)+'</strong>'+
      (context.length?'<small>可用局部条件</small><code>'+boardFormula(context.join('，'))+'</code>':'')+
      '<code class="goal-target">⊢ '+boardFormula(inputLabel(r,port,displayType(type)))+'</code></button>'
  }).join('')
  dialog('待证目标','<p class="sub">点选目标定位到空端口。图形内标与类型检查中的待定内容对应。</p>'+html,'reading goal-sheet')
}
function submit(){
  workspace.closed=false
  workspace.trayOpen=workspace.phoneTermsOpen=false
  workspace.termFocus=''
  workspace.port=workspace.sel=workspace.moveTarget=null
  if(workspace.phone){mission();shelf()}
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
    $('node-'+err.id)?.classList.add('error')
    toast(notation(session.task,session.report).full(err.msg||'验证未通过，请检查接线。'))
    cue('miss')
  }else{
    recordTask(data,lessons[session.at],session.at,session.lesson,session.board,slot().reference?null:slot().name)
    save();render(true);cue('win');summary()
  }
}

export {locateNode,showObligations,submit}
