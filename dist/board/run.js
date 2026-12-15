import {formatLean} from '../ui/proof-summary.js'
import {obligations} from '../ui/notebook.js'
import {recordTask} from '../course/progress.js'
import {component} from '../core/components.js'
import {cue} from '../assets/sound.js'
import {$,all,esc,clamp,textBtn,toast} from '../ui/dom.js'
import {lessons,data,session,slot,save,unavailable} from '../course/session.js'
import {workspace} from './workspace.js'
import {mission} from '../ui/mission.js'
import {shelf} from '../ui/tray.js'
import {position,applyView,deskSpace} from './layout.js'
import {nodeOf,portFormula,paintTerms,labels,localTag,refresh} from './render.js'
import {controls} from '../ui/toolbar.js'
import {render,stopRun} from './board.js'
import {dialog,actionBar,primary} from '../ui/dialogs.js'
import {summary} from '../ui/summary.js'

// Walk only the submitted circuit, in dependency order. No stored solutions are needed.
function trace(){
  const steps=[],visited=new Set()
  if(session.report.judgments)return session.report.results.map((result,i)=>({
    id:session.board.links['t'+i+'.0']||'t'+i,label:'局部目标',
    expr:result.judgment||result.msg,issue:!result.pass
  }))
  function visit(id){
    if(!id||visited.has(id))return
    visited.add(id)
    const j=session.board.nodes.findIndex(n=>n.id===id)
    const val=session.report.values[id]
    if(!val)return
    let label=session.report.locals[id]?localTag(session.report.locals[id]):'已知'
    if(j>=0){
      const def=component(session.board.nodes[j].kind,session.task)
      label=labels.get(id)
      def[3].forEach((_,i)=>visit(session.board.links[id+'.'+i]))
    }
    const source=id.startsWith('s')&&session.task.given[+id.slice(1)]
    if(!val.msg||val.id===id)steps.push({id,label,expr:val.msg||(j<0?(source?.label||val.term)+' : ':'')+val.type,issue:!!val.msg})
  }
  session.report.results.forEach((result,i)=>{
    visit(session.board.links['t'+i+'.0'])
    if(result.msg&&!steps.some(s=>s.expr===result.msg))steps.push({id:'t'+i,label:'目标',expr:result.msg,issue:true})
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
    const context=locals.map(k=>r.values[k].term+' : '+r.values[k].type)
    return '<button class="goal-card" data-do="find-hole:'+i+'"><strong>'+esc(header)+'</strong>'+
      (context.length?'<small>可用局部条件</small><code>'+esc(context.join('，'))+'</code>':'')+
      '<code class="goal-target">⊢ '+portFormula(type)+'</code></button>'
  }).join('')
  dialog('待证目标','<p class="sub">点选目标定位到空端口。问号表示类型仍待确定。</p>'+html,'reading goal-sheet')
}
function viewLean(){
  const steps=trace()
  if(session.blockedWire)steps.unshift({label:'接线',expr:typeof session.blockedWire==='string'?session.blockedWire:'不能把输出接回它自己的输入。',issue:true})
  // Disconnected components do not participate in validation, but can still have errors.
  session.board.nodes.forEach(({id})=>{
    const v=session.report.values[id]
    if(session.report.judgments&&steps.some(s=>s.id===id))return
    if(v?.msg&&v.id===id&&!steps.some(s=>s.id===id)){
      steps.push({label:'未接入目标 · '+labels.get(id),expr:v.msg,issue:true})
    }
  })
  const log=steps.map(s=>'<li class="'+(s.issue?'bad':'')+'"><span>'+s.label+'</span><code>'+esc(s.expr)+'</code></li>').join('')
  dialog('Lean 预览','<h3>构造过程</h3><ol class="trace">'+log+'</ol><h3>由接线生成的代码</h3><pre tabindex="0">'+esc(formatLean(session.report.code))+'</pre><p class="sub">'+(session.report.ir.goals.some(g=>!g.root||!session.report.ir.facts[g.root].valid)?'下划线表示缺少可用的证明项。':'')+'当前接线由游戏检查。Lean 离线核验仅覆盖内置参考答案。</p>'+actionBar(textBtn('copy','复制代码','copy','btn aux'),primary('close','回到工作台')),'reading')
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
    const item=steps[step++]
    if(!item){finish();return}
    $('node-'+item.id)?.classList.add('tracing')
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
    $('announcement').textContent='验证未通过，可打开 Lean 代码查看详情。'
    cue('miss')
  }else{
    recordTask(data,lessons[session.at],session.at,session.lesson,session.board,slot().reference?null:slot().name)
    save();render(true);cue('win');summary()
  }
}

export {locateNode,showObligations,viewLean,submit}
