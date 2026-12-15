import {watchLayout} from './ui/viewport.js'
import {missionScene} from './assets/scenery.js'
import {bindSound} from './assets/sound.js'
import {loadCourse} from './course/lessons.js'
import {validate} from './core/proof.js'
import {$,esc,toast} from './ui/dom.js'
import {applyTheme} from './ui/theme.js'
import {data,session,startSession,restorePreferences} from './course/session.js'
import {workspace} from './board/workspace.js'
import {fitHeader} from './ui/map.js'
import {alignTools} from './ui/mission.js'
import {fitTray} from './ui/tray.js'
import {fit,renderBoard} from './board/render.js'
import {layoutPanels} from './ui/toolbar.js'
import {render,resetPanels,go,stopRun} from './board/board.js'
import {syncDeveloper} from './ui/settings.js'
import {watchRelease} from './ui/release.js'

applyTheme(restorePreferences().theme)
const onLayout=watchLayout()
let course
try{
  course=await loadCourse()
  for(const level of course.lessons)for(const lesson of level.tasks){
    if(!validate(lesson.start,lesson))throw Error('开局接线无效 · '+lesson.id)
  }
}catch(e){
  $('game').innerHTML='<div class="load-error"><p>关卡加载失败</p><p>'+esc(e.message)+'</p><button class="btn">重试</button></div>'
  $('game').querySelector('button').onclick=()=>location.reload()
  throw e
}

startSession(course,toast)
const {stopDrag}=await import('./board/interaction.js')

new ResizeObserver(fitHeader).observe($('header'))
document.fonts.ready.then(fitHeader)
$('sidebar-art').innerHTML=missionScene('detach')
syncDeveloper()
bindSound()
document.documentElement.dataset.mathFont=data.mathFont||'qed'
document.fonts.load('700 16px "QED Math"').then(()=>{
  if(session.lesson&&!workspace.gesture&&!session.busy&&!$('screen-notice').open&&data.mathFont!=='mono')renderBoard()
}).catch(()=>{document.documentElement.dataset.mathFont='mono'})
// Do not enter a level, mark its preface as read, or measure a hidden board.
onLayout(layout=>{
  if($('screen-notice').open){
    stopDrag();stopRun()
    return
  }
  if(workspace.gesture)stopDrag()
  const sameLayout=workspace.phone===(layout==='phone')
  workspace.phone=layout==='phone'
  if(!sameLayout)layoutPanels()
  if(!session.lesson)go(session.at)
  else{
    const previous=workspace.size
    if(!sameLayout)resetPanels()
    render(true)
    if(!sameLayout||previous.w!==workspace.size.w||previous.h!==workspace.size.h)fit(true)
  }
})
new ResizeObserver(alignTools).observe($('mission'))
new ResizeObserver(()=>{
  if(!session.lesson||$('screen-notice').open)return
  if(workspace.size.w===$('board').clientWidth&&workspace.size.h===$('board').clientHeight)return
  fitTray();renderBoard();fit(true)
}).observe($('board'))

watchRelease()
