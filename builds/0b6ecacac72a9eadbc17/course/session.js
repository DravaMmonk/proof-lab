import {readArchive,loadPlayer,writePlayer} from './profiles.js'
import {nextTutorial,nextUnfinished,canEnter,taskStatus} from './progress.js'
import {resumeCourse} from './library.js'
import {inventory} from './lessons.js'

let lessons,chapters,number,archive,profileId,data,notify
export let sources
export function restorePreferences(){
  try{archive=readArchive(localStorage)}catch{archive=readArchive({getItem:()=>null})}
  return archive.preferences
}
function startSession(course,onMessage){
  ;({lessons,chapters,number,sources}=course)
  notify=onMessage
  activatePlayer()
  const index=locate(data.at)
  session.at=unlocked(index)?index:nextOpen()
}
const locate=id=>lessons.findIndex(l=>l.id===id)
function activatePlayer(){
  profileId=archive.active
  data=playerProgress(profileId)
}
export function playerProgress(id){
  const player=loadPlayer(archive,id)
  resumeCourse(player,lessons)
  return player
}
const session={
  at:0,taskIndex:0,caseIndex:0,lesson:null,group:null,board:null,task:null,
  checked:false,accepted:null,report:null,undo:[],redo:[],busy:null,tipCount:1,spot:null,sourceTrail:[]
}
export const hardMode=()=>data.difficulty==='hard'
const taskLabel=()=>lessons[session.at].tasks.length>1?'任务'+(session.taskIndex+1):'任务'
const canAdvance=()=>hasNextTask()&&taskStatus(data,lessons[session.at],session.taskIndex+1,true)!=='locked'
const hasNextTask=()=>session.taskIndex+1<lessons[session.at].tasks.length

let storeFailed=false
const slot=()=>session.group.saves[session.group.index]
function persist(operation){
  if(session.group&&session.board)slot().board=session.board
  data.at=session.lesson.id
  archive=writePlayer(localStorage,profileId,{...data,done:data.done.map(i=>lessons[i].id)},operation)
  storeFailed=false
}
function save(){
  try{persist()}catch{if(!storeFailed)notify('浏览器无法保存进度，请导出本关方案。');storeFailed=true}
}
const unlocked=i=>canEnter(data,lessons,i)
function nextOpen(){
  const main=nextTutorial(data,lessons)
  return main<0?Math.max(0,nextUnfinished(data,lessons)):main
}
const available=()=>inventory(lessons,session.lesson)
const canPlace=k=>available().some(item=>item.kind===k&&!item.reason)
const hasCatalog=()=>session.lesson.canAdd&&!session.lesson.fixedTray&&available().length>0
const hasTray=()=>session.lesson.fixedTray?session.lesson.tray.some(canPlace):hasCatalog()
function unavailable(circuit){
  const usable=new Set(available().filter(item=>!item.reason).map(item=>item.kind))
  return circuit.nodes.find(n=>!usable.has(n.kind)&&!session.lesson.start.nodes.some(v=>v.id===n.id&&v.kind===n.kind))
}

export {lessons,chapters,number,archive,profileId,data,locate,session,taskLabel,canAdvance,hasNextTask,storeFailed,slot,persist,save,unlocked,nextOpen,available,canPlace,hasCatalog,hasTray,startSession,unavailable,activatePlayer}
