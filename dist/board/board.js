import {swapPart} from './swap.js'
import {sameCircuit,retainsCheck} from './submission.js'
import {caseCount,selectCase} from '../ui/case-picker.js'
import {trayIntent,recentFocus} from './tray-intent.js'
import {restoreBoard,taskKey,taskStatus,solved,selectPersonalSlot} from '../course/progress.js'
import {buildLibrary,savedSubmission,withLibrary} from '../course/library.js'
import {escapesScope,localId,starter,assessTask,loop} from '../core/proof.js'
import {cue} from '../assets/sound.js'
import {$,all,clamp,toast} from '../ui/dom.js'
import {lessons,data,hardMode,session,slot,save,unlocked,canPlace,hasTray} from '../course/session.js'
import {workspace} from './workspace.js'
import {header,locked} from '../ui/map.js'
import {mission,preface} from '../ui/mission.js'
import {shelf,fitTray} from '../ui/tray.js'
import {tools,controls} from '../ui/toolbar.js'
import {minZoom,arrangedPositions,settled,visibleArea,cards,revealAssumption,revealCard,setPosition} from './layout.js'
import {fit,isIn,nodeOf,portName,scopePalette,renderBoard,paintReadings,refresh} from './render.js'
import {closeAll} from '../ui/dialogs.js'
import {hideTooltip} from '../ui/tooltip.js'

function sameLayout(pos){
  for(const [id,[x,y]] of settled)if(pos[id]?.[0]!==x||pos[id][1]!==y)return false
  return true
}
function arrange(){
  const pos=arrangedPositions()
  if(!pos)return toast('画布太长，已保留当前布局。')
  if(sameLayout(pos)){fit(true);return toast('接线已整理好。')}
  const next=structuredClone(session.board)
  next.pos[workspace.phone?'phone':'desk']=pos
  edit(next,true)
  if(session.board!==next)return
  toast('已按接线整理，可撤销。')
}
function render(full=false,reset=false,priority){
  hideTooltip()
  session.report=assessTask(session.board,session.lesson,session.task)
  const {facts,goals}=session.report.ir
  for(const id of workspace.watched.keys()){
    if(!(id.startsWith('t')?goals[id.slice(1)]:facts[id]))workspace.watched.delete(id)
  }
  $('level').className='level '+(workspace.phone?'play-phone cl-phone':'play-desk cl-level')
  if(full)header()
  if(full||workspace.casesOpen)mission()
  shelf();tools();controls();fitTray()
  if(reset&&workspace.phone)workspace.camera.z=minZoom()
  if(!renderBoard(priority))return false
  if(reset)fit(true)
  if(priority?.insert)revealCard(priority.insert,priority.anchor)
  return true
}
export function switchCase(index){
  if(!workspace.casesOpen)return
  const {lesson,task,report}=session
  const count=caseCount(lesson,task,report)
  if(!Number.isInteger(index)||index<0||index>=count)return
  toast('')
  workspace.port=workspace.moveTarget=null
  workspace.sel='case'
  session.caseIndex=index
  if(task.workshop||lesson.taskKind==='definition'||task===lesson.cases[index]){
    selectCase($('case-panel'),index)
    paintReadings();refresh()
  }else{
    session.task=lesson.cases[index]
    workspace.termFocus=''
    render(true)
  }
  const cells=all('td.current',$('case-panel'))
  $('announcement').textContent='案例 '+(index+1)+'，共 '+count+' 组。'+cells.map(el=>el.innerText).join('，')
}
function resetPanels(fromMap=false){
  workspace.closed=false
  workspace.trayOpen=workspace.phone&&(fromMap?hasTray():session.lesson.tray.length>0&&!session.lesson.presentation.trayClosed)
  workspace.phoneTermsOpen=false
  workspace.termFocus=''
}
function newSlot(){return {name:'方案 1',board:starter(session.lesson)}}
function go(i,keep=false,requested,travel){
  if(!unlocked(i))return locked(i)
  if(!travel)workspace.map.hide()
  scopePalette.byOwner.clear()
  closeAll();stopRun()
  const level=lessons[i]
  const remembered=level.tasks.findIndex(t=>t.taskId===data.taskAt[level.id])
  const index=requested??remembered
  session.reopened=[]
  session.taskIndex=level.tasks[index]&&taskStatus(data,level,index,true)!=='locked'?index:
    Math.max(0,level.tasks.findIndex((_,j)=>taskStatus(data,level,j,true)==='ready'))
  // Direct navigation leaves a source visit. Task switches within it keep the way back.
  if(!keep&&(requested==null||travel==='world'))session.sourceTrail=[]
  const previous=session.sourceTrail.at(-1)
  const returning=previous?.level===i&&previous.task===session.taskIndex
  if(returning)session.sourceTrail.pop()
  if(session.at!==i)workspace.trayPosition=null
  session.at=i
  session.library=buildLibrary(lessons,data,i)
  session.lesson={...level,...withLibrary(level.tasks[session.taskIndex],data,session.library)}
  session.caseIndex=0
  workspace.casesOpen=false
  workspace.watched.clear()
  session.task=session.lesson.cases[0]
  data.taskAt[level.id]=session.lesson.taskId
  session.group=data.sets[taskKey(level,session.lesson)]??={index:0,saves:[newSlot()]}
  if(!data.developer)selectPersonalSlot(session.group,session.lesson)
  restoreBoard(slot(),session.lesson)
  session.board=slot().board
  session.undo=[];session.redo=[];workspace.sel=workspace.port=null;session.spot=null
  const submitted=savedSubmission(data,level,session.lesson)
  const checked=slot().reference?solved(data,level,session.lesson):!!submitted&&sameCircuit(submitted.board,session.board)
  session.checked=checked&&assessTask(session.board,session.lesson).pass
  session.accepted=session.checked?session.board:null
  if(!keep){resetPanels(travel==='world');session.tipCount=1}
  toast('');render(true,true)
  if(!keep&&!travel&&!returning&&!solved(data,level,session.lesson))preface()
  save()
}
function useBoard(next,chosen=null){
  session.checked=retainsCheck(session,next)
  session.board=next
  workspace.sel=chosen
  workspace.port=null
  stopRun()
  toast('')
}
function edit(next,refit=false,chosen=null,priority=chosen){
  const previousLocals=cards.localEntries
  const {checked,redo}=session
  session.undo.push(session.board)
  session.redo=[]
  useBoard(next,chosen)
  if(!priority&&!refit)priority={resize:true}
  if(!render(false,refit,priority)){
    session.board=session.undo.pop()
    session.checked=checked
    session.redo=redo
    render()
    return toast('画布空间不足，请先整理元件。')
  }
  if(session.undo.length>100)session.undo.shift()
  const revealed=cards.localEntries.filter(([id])=>!previousLocals.some(([key])=>key===id))
  for(const [id] of revealed)revealAssumption(id)
  if(revealed.length)refresh()
  save()
}
function history(back){
  const from=back?session.undo:session.redo
  if(!from.length)return
  ;(back?session.redo:session.undo).push(session.board)
  useBoard(from.pop())
  cue('undo');save();render()
}
function selectPort(k){
  workspace.port=k
  $('announcement').textContent='已选中'+portName(k)+'，请选择另一端。'
}
function pick(k){
  workspace.sel=null
  if(session.busy){stopRun();controls()}
  if(workspace.port===k)workspace.port=null
  else if(!workspace.port&&session.board.links[k]){
    const next=positionedBoard(),src=next.links[k]
    delete next.links[k];edit(next)
    if(session.board!==next)return
    if(!workspace.phone)selectPort(src)
    cue(workspace.phone?'undo':'detach')
  }else if(!workspace.port||isIn(workspace.port)===isIn(k)){
    selectPort(k);cue('tap')
  }else{
    const input=isIn(k)?k:workspace.port,src=isIn(k)?workspace.port:k
    if(session.board.links[input]===src){workspace.port=null;return refresh()}
    if(loop(session.board.links,src,nodeOf(input))){
      if(hardMode())return
      cue('blocked');return toast('不能把输出接回它自己的输入。')
    }
    const next=positionedBoard();next.links[input]=src
    if(escapesScope(next)){
      if(hardMode())return
      toast('局部变量只能用于所属抽象的函数体。')
      cue('blocked');return
    }
    const previous=workspace.wiring.invalid
    edit(next)
    if(session.board!==next)return
    // A long inferred formula can push the next socket behind the sidebar.
    if(!workspace.phone&&input.startsWith('p'))revealCard(nodeOf(input))
    const blocked=[...workspace.wiring.invalid].some(key=>key===input||!previous.has(key))
    cue(blocked?'blocked':'connect')
  }
  refresh()
}
function positionedBoard(layout=settled){
  const next=structuredClone(session.board)
  const positions=next.pos[workspace.phone?'phone':'desk']??={}
  for(const [key,point] of layout)positions[key]=[...point]
  return next
}
export function move(id,x,y,layout){
  const next=positionedBoard(layout)
  if(!layout)setPosition(id,x,y,next)
  if(sameLayout(next.pos[workspace.phone?'phone':'desk'])){
    workspace.moveTarget=null
    return renderBoard()
  }
  edit(next,false,null,{move:id})
}
function insertionAnchor(next){
  const {phone,port,sel:selected,wiring}=workspace
  const area=visibleArea(),origin=$('world').getBoundingClientRect(),z=workspace.camera.z
  const ports=all('.port',$('ports')).map(el=>{
    const key=el.dataset.port,r=el.getBoundingClientRect()
    const x=(r.left+r.width/2-origin.left)/z,y=(r.top+r.height/2-origin.top)/z
    const visible=r.right>area.left&&r.left<area.right&&r.bottom>area.top&&r.top<area.bottom
    return {key,x,y,along:phone?y:x,visible}
  })
  const recent=recentFocus(session.board,session.undo,phone?'phone':'desk')
  const intent=trayIntent(next,session.task,ports,{port,selected,recent,states:wiring.states,
    values:wiring.expected.values,links:wiring.links,hard:hardMode()})
  if(!intent)return null
  const {primary}=intent,key=primary.key
  const id=nodeOf(key),cross=phone?primary.x:primary.y
  const inputs=Object.keys(wiring.states).filter(k=>nodeOf(k)===id)
  const side=isIn(key)&&inputs.length===2?(key.endsWith('.0')?-1:1):0
  const peer=side&&intent.inferred[id+(side<0?'.1':'.0')]
  return {id,cross,before:isIn(key),side,peer,intent}
}
// Tray clicks replace a selection. Dragging from the tray and inserting
// parts from the notebook still create independent gates.
export function pickPart(kind){
  const id=workspace.selectedPart
  if(!id)return add(kind)
  if(!canPlace(kind)||session.board.nodes.some(n=>n.id===id&&n.kind===kind))return
  const next=positionedBoard()
  const reason=swapPart(next,session.lesson,session.task,id,kind)
  if(reason){cue('blocked');return toast(reason)}
  workspace.moveTarget=null
  edit(next,false,id)
  if(session.board===next){
    revealCard(id)
    cue('place')
  }
}
function add(kind,xy,layout){
  if(!canPlace(kind))return
  if(session.board.nodes.length>=48)return toast('工作台最多放 48 个元件。')
  const id='p'+session.board.uid
  const next=positionedBoard(layout)
  next.uid++;next.nodes.push({kind,id})
  const manual=!!xy||!!session.spot
  const positions=next.pos[workspace.phone?'phone':'desk']
  if(manual&&!layout)positions[id]=(xy||session.spot).map(n=>Math.round(clamp(n,-4800,4800)))
  session.spot=null
  if(manual)edit(next,false,id,{move:id})
  else edit(next,false,null,{insert:id,anchor:insertionAnchor(next)})
  cue('place')
}
function remove(id){
  if(!id?.startsWith('p'))return
  if(!session.lesson.deletable){
    if($('node-'+id)?.classList.contains('moving'))renderBoard()
    return toast('本关元件不可删除。')
  }
  const next=structuredClone(session.board)
  next.nodes=next.nodes.filter(n=>n.id!==id)
  for(const [k,v] of Object.entries(session.board.links))if(nodeOf(k)===id||v===id||v===localId(id))delete next.links[k]
  Object.values(next.pos).forEach(l=>{delete l[id];delete l[localId(id)]});edit(next)
}
function stopRun(){
  clearTimeout(session.busy);session.busy=null
  all('.tracing').forEach(el=>el.classList.remove('tracing'))
}

export {arrange,render,resetPanels,go,edit,history,pick,add,remove,stopRun}
