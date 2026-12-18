import {icon} from '../assets/art.js'
import {$,esc,btn,textBtn} from './dom.js'
import {session,slot,hasCatalog} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {alignTools} from './mission.js'
import {positionTray} from './tray.js'
import {lowerPanelsTop} from '../board/layout.js'

function tools(){
  $('tools').innerHTML='<div class="board-corner">'+btn('slots','切换方案',null,'slots-toggle','aria-expanded="false" aria-controls="slot-menu"',icon('slots',18)+'<span>'+esc(slot().name)+'</span>'+icon('down',15))+
    '<div id="slot-menu" role="group" aria-label="我的方案" hidden></div></div>'+
    '<div class="board-zoom">'+textBtn('confirm-restart','恢复开局','reset','')+'<i class="sep"></i>'+textBtn('undo','撤销','undo','',session.undo.length?'':'disabled')+
    textBtn('redo','重做','redo','',session.redo.length?'':'disabled')+
    (session.board.nodes.length>1?'<i class="sep"></i>'+btn('arrange','整理画布','arrange','arrange'):'')+
    '<i class="sep"></i>'+btn('minus','缩小','minus')+
    (workspace.phone?'':'<output id="zoom">'+Math.round(workspace.camera.z*100)+'%</output>')+btn('plus','放大','plus')+
    textBtn('fit',workspace.phone?'恢复最小比例并回到顶部':'适配画布','fit','')+'</div>'
  alignTools()
}
function alignSelection(){
  if(!session.lesson||$('screen-notice').open)return
  const pane=$('selection').parentElement
  const work=pane.getBoundingClientRect()
  const run=$('dock').querySelector('.task-controls')
  if(!run)return
  const anchor=run.getBoundingClientRect()
  const top=workspace.phone?lowerPanelsTop():anchor.top
  pane.style.setProperty('--action-inset',Math.max(8,work.right-anchor.right)+'px')
  $('level').style.setProperty('--action-bottom',Math.ceil(work.bottom-top)+10+'px')
  if(!workspace.phone&&$('palette'))positionTray(workspace.trayPosition)
}
const selectionInsets=new ResizeObserver(alignSelection)
function panelButton(action,title,glyph,id,open){
  return textBtn(action,title,glyph,'mobile-key','aria-controls="'+id+'" aria-expanded="'+open+'" aria-pressed="'+open+'"')
}
function controls(){
  const won=session.checked&&session.report.pass
  const action={construction:'运行案例',definition:'检查函数',proof:'验证证明'}[session.lesson.taskKind]
  const label=session.busy?'快进':won?'通关小结':action
  const taskOpen=!workspace.closed&&!workspace.casesOpen
  const cases=session.lesson.taskKind==='proof'?'':panelButton('cases','案例','cases','case-panel',workspace.casesOpen)
  const mobileKeys=workspace.phone?panelButton('fold',taskOpen?'收起任务':'展开任务','file','mission',taskOpen)+cases+
    (hasCatalog()?panelButton('tray','元件托盘','tray','shelf',workspace.trayOpen):'')+
    (session.lesson.features.named?panelButton('terms','类型速查','terms','term-panel',workspace.phoneTermsOpen):''):''
  $('dock').innerHTML=mobileKeys+'<div class="task-controls">'+(workspace.phone?'':cases)+
    textBtn(won&&!session.busy?'summary':'submit',label,session.busy?'fast':won?'check':'flag','play-action run-go '+(session.busy?'is-busy':won?'is-pass':session.checked?'is-fail':''))+'</div>'
  selectionInsets.disconnect()
  for(const el of [workspace.phone?$('shelf'):$('selection'),$('dock').querySelector('.task-controls'),$('board'),$('controls')])selectionInsets.observe(el)
}
function layoutPanels(){
  if(workspace.phone){
    $('sidebar').after($('shelf'))
    $('selection').before($('term-panel'))
  }else{
    $('sidebar-art').before($('term-panel'))
    $('selection').before($('shelf'))
  }
}

export {tools,controls,layoutPanels}
