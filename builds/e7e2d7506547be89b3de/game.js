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
import {layoutPanels} from './ui/toolbar.js'
import {render,resetPanels,go,stopRun} from './board/board.js'
import {syncDeveloper} from './ui/settings.js'
import {watchRelease} from './ui/release.js'

export function start(configs){
  applyTheme(restorePreferences().theme)
  const onLayout=watchLayout()
  const course=compileCourse(configs)
  for(const level of course.lessons)for(const lesson of level.tasks){
    if(!validate(lesson.start,lesson))throw Error('开局接线无效 · '+lesson.id)
  }

  startSession(course,toast)
  workspace.map=mountWorld((index,step,travel)=>{
    if(index===session.at&&step===session.taskIndex){
      resetPanels(true)
      render(true,true)
    }else go(index,false,step,travel)
  })

  new ResizeObserver(fitHeader).observe($('header'))
  document.fonts.ready.then(fitHeader)
  $('sidebar-art').innerHTML=missionScene('detach')
  syncDeveloper()
  bindSound()
  document.fonts.load('700 16px "QED Math"').then(()=>{
    if(session.lesson&&!workspace.gesture&&!session.busy&&!$('screen-notice').open)renderBoard()
  }).catch(error=>console.warn('QED Math 加载失败，已使用系统字体。',error))
  // Do not enter a level, mark its preface as read, or measure a hidden board.
  onLayout(layout=>{
    if($('screen-notice').open){
      workspace.map.cancel()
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
      render(true,!sameLayout)
    }
  })
  new ResizeObserver(alignTools).observe($('mission'))
  new ResizeObserver(()=>{
    if(!session.lesson||$('screen-notice').open)return
    if(workspace.size.w===$('board').clientWidth&&workspace.size.h===$('board').clientHeight)return
    fitTray();renderBoard()
  }).observe($('board'))

  watchRelease()
}
