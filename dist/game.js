import {watchLayout} from './ui/viewport.js'
import {missionScene} from './assets/scenery.js'
import {bindSound} from './assets/sound.js'
import {course as compileCourse} from './course/lessons.js'
import {stopDrag} from './board/interaction.js'
import {validate} from './core/proof.js'
import {$,toast} from './ui/dom.js'
import {applyTheme} from './ui/theme.js'
import {session,startSession,restorePreferences} from './course/session.js'
import {workspace} from './board/workspace.js'
import {fitHeader} from './ui/map.js'
import {mountWorld} from './ui/world.js'
import {alignTools} from './ui/mission.js'
import {fitTray} from './ui/tray.js'
import {renderBoard} from './board/render.js'
import {applyView} from './board/layout.js'
import {layoutPanels} from './ui/toolbar.js'
import {render,resetPanels,go,stopRun} from './board/board.js'
import {syncDeveloper} from './ui/settings.js'
import {watchRelease} from './ui/release.js'

export function start(configs){
  applyTheme(restorePreferences().theme)
  const course=compileCourse(configs)
  for(const level of course.lessons)for(const lesson of level.tasks){
    if(!validate(lesson.start,lesson))throw Error('开局接线无效 · '+lesson.id)
  }

  startSession(course,toast)
  workspace.map=mountWorld((index,step,travel)=>go(index,false,step,travel),resizeBoard)

  new ResizeObserver(fitHeader).observe($('header'))
  document.fonts.ready.then(fitHeader)
  $('sidebar-art').innerHTML=missionScene('detach')
  syncDeveloper()
  bindSound()
  document.fonts.load('700 16px "QED Math"').then(()=>{
    if(session.lesson&&!workspace.gesture&&!session.busy&&!workspace.map.traveling&&!$('screen-notice').open)renderBoard()
  }).catch(error=>console.warn('QED Math 加载失败，已使用系统字体。',error))
  // Do not enter a level, mark its preface as read, or measure a hidden board.
  watchLayout(layout=>{
    if($('screen-notice').open){
      workspace.map.visibility()
      stopDrag();stopRun()
      return
    }
    if(workspace.gesture)stopDrag()
    const sameLayout=workspace.phone===(layout==='phone')
    workspace.phone=layout==='phone'
    if(!sameLayout)layoutPanels()
    if(!session.lesson)go(session.at)
    else{
      if(!sameLayout)resetPanels()
      if(!sameLayout||!workspace.map.traveling)render(true,!sameLayout)
      restoreCamera()
      workspace.map.visibility()
    }
  })
  new ResizeObserver(alignTools).observe($('mission'))
  function restoreCamera(){
    if(!workspace.needsRestore)return
    workspace.needsRestore=false
    applyView()
  }
  function resizeBoard(){
    if(document.hidden||!session.lesson||$('screen-notice').open||workspace.map.traveling)return
    const {clientWidth:w,clientHeight:h}=$('board')
    if(!w||!h||(!workspace.needsRestore&&workspace.size.w===w&&workspace.size.h===h))return
    // Retracting browser chrome must not unmount the captured node mid-drag.
    if(workspace.gesture){
      if(workspace.size.w===w){
        workspace.gesture.resize=resizeBoard
        return
      }
      stopDrag()
    }
    fitTray();renderBoard()
    restoreCamera()
  }
  new ResizeObserver(resizeBoard).observe($('board'))
  window.addEventListener('pageshow',resizeBoard)
  document.addEventListener('visibilitychange',resizeBoard)

  watchRelease()
}
