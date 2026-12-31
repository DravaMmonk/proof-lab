import {icon} from '../assets/art.js'
import {$,esc,btn,textBtn} from './dom.js'
import {session,hardMode,slot,hasTray} from '../course/session.js'
import {submission} from '../board/submission.js'
import {workspace} from '../board/workspace.js'
import {alignTools} from './mission.js'
import {mapKey} from './world-controls.js'
import {positionTray} from './tray.js'
import {lowerPanelsTop,syncScroll} from '../board/layout.js'

function tools(){
  $('tools').innerHTML='<div class="board-corner">'+btn('slots','切换方案',null,'slots-toggle','aria-expanded="false" aria-controls="slot-menu"',icon('slots',18)+'<span>'+esc(slot().name)+'</span>'+icon('down',15))+
    '<div id="slot-menu" role="group" aria-label="我的方案" hidden></div></div>'+
    '<div class="board-zoom">'+mapKey('map','查看地图','map')+'<i class="sep"></i>'+
    textBtn('confirm-restart','恢复开局','reset','')+'<i class="sep"></i>'+textBtn('undo','撤销','undo','',session.undo.length?'':'disabled')+
    textBtn('redo','重做','redo','',session.redo.length?'':'disabled')+
    '<i class="sep"></i>'+btn('arrange','整理接线','arrange','arrange')+
    (workspace.phone?btn('page-jump','跳到画布下端','down','','id="page-jump" hidden'):'')+'</div>'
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
  if(workspace.phone)syncScroll()
  else if($('palette'))positionTray(workspace.trayPosition)
  workspace.map.panelsChanged()
}
const selectionInsets=new ResizeObserver(alignSelection)
function panelButton(action,title,glyph,id,open){
  const short={cases:'案例',tray:'元件',terms:'类型',fold:'任务'}[action]
  return textBtn(action,title,glyph,'mobile-key','data-short="'+short+'" aria-controls="'+id+'" aria-expanded="'+open+'" aria-pressed="'+open+'"')
}
function controls(){
  const {state,label,icon}=submission(session)
  const taskOpen=!workspace.closed&&!workspace.casesOpen
  const mobileKeys=workspace.phone?panelButton('fold',taskOpen?'收起任务':'展开任务','file','mission',taskOpen)+
    (session.lesson.hasCases?panelButton('cases','案例','cases','case-panel',workspace.casesOpen):'')+
    (hasTray()?panelButton('tray','元件托盘','tray','shelf',workspace.trayOpen):'')+
    (session.lesson.features.named?panelButton('terms','类型速查','terms','term-panel',workspace.phoneTermsOpen):''):''
  $('dock').innerHTML=mobileKeys+'<div class="task-controls">'+
    textBtn(state==='pass'?'summary':'submit',label,hardMode()&&state==='fail'?'close':icon,'play-action run-go is-'+state)+'</div>'
  selectionInsets.disconnect()
  for(const el of [$('selection'),$('dock').querySelector('.task-controls'),$('board'),$('controls')])selectionInsets.observe(el)
  if(workspace.phone)for(const id of ['shelf','term-panel','mission'])selectionInsets.observe($(id))
}
function layoutPanels(){
  // The old selection bar has the previous layout's insets. Refresh will
  // recreate it after the new tray and camera have been fitted.
  $('selection').replaceChildren()
  if(workspace.phone){
    $('sidebar').after($('shelf'))
    $('selection').before($('term-panel'))
  }else{
    $('sidebar-art').before($('term-panel'))
    $('selection').before($('shelf'))
  }
}

export {tools,controls,layoutPanels}
