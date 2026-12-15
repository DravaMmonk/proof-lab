import {proofPath,formatLean} from './proof-summary.js'
import {scopeColors} from './scope-colors.js'
import {portDisplay,invalidInputs} from './port-display.js'
import {termIndex} from './term-index.js'
import {flowLayout,separateCards,trayLocation} from './flow.js'
import {entries,insertSketch,obligations} from './notebook.js'
import {proofPackage} from './proof-package.js'
import {readArchive,loadPlayer,writePlayer} from './profiles.js'
import {nextMain,canEnter,restoreBoard,migrateCircuit,hasGrant,resumeTasks,taskKey,taskStatus,recordTask,solved,actions,targets,applyProgress,aboutGesture} from './progress.js'
import {watchLayout} from './viewport.js'
import {playableTask,loadCourse,inventory,component,componentLabels,parts,findEntries} from './lessons.js'
import {escapesScope,localId,starter,assess,loop,validate} from './proof.js'
import {icon,termArt,picture,partArt} from './art.js'
import {emblem,missionScene,scenery,airship} from './scenery.js'
import {bindSound,restoreAudio,soundSettings,audible,toggleAudio,cue} from './sound.js'

const $=id=>document.getElementById(id)
const all=(s,root=document)=>Array.from(root.querySelectorAll(s))
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const clamp=(n,min,max)=>Math.max(min,Math.min(max,n))
const btn=(action,label,glyph,cls='',attrs='',extra='')=>'<button type="button" data-do="'+action+'" aria-label="'+esc(label)+'" title="'+esc(label)+'" class="'+cls+'" '+attrs+'>'+ (glyph?icon(glyph):'')+extra+'</button>'
const textBtn=(act,label,glyph,cls='btn',attrs='')=>btn(act,label,glyph,cls,attrs,'<span>'+esc(label)+'</span>')
const code=s=>'<code>'+esc(s)+'</code>'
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
const {lessons,chapters,number}=course
let archive
try{archive=readArchive(localStorage)}catch{archive=readArchive({getItem:()=>null})}
let profileId=archive.active,data=loadPlayer(archive)
const locate=id=>lessons.findIndex(l=>l.id===id)
function resumePlayer(){
  data.done=data.done.map(locate).filter(i=>i>=0)
  resumeTasks(data,lessons)
}
resumePlayer()
let taskIndex=0
const taskLabel=()=>lessons[at].tasks.length>1?'任务'+(taskIndex+1):'任务'
const canAdvance=()=>hasNextTask()&&taskStatus(data,lessons[at],taskIndex+1,true)!=='locked'
const hasNextTask=()=>taskIndex+1<lessons[at].tasks.length
let at=Math.max(0,locate(data.at)),lesson,group,board,task,checked,report,sel,port,undo,redo
let phone,closed=false,moveTarget=null,trayOpen=false,camera={x:0,y:0,z:1},size,gesture,flashTimer,busy,tipCount=1,spot=null
let storeFailed=false,blockedWire=false
const slot=()=>group.saves[group.index]
function persist(operation){
  if(group&&board)slot().board=board
  data.at=lesson.id
  archive=writePlayer(localStorage,profileId,{...data,done:data.done.map(i=>lessons[i].id)},operation)
  storeFailed=false
}
function save(){
  try{persist()}catch{if(!storeFailed)toast('浏览器无法保存进度，请导出本关方案。');storeFailed=true}
}
function toast(t){
  clearTimeout(flashTimer)
  const el=$('message')
  el.textContent=t
  $('announcement').textContent=t
  flashTimer=setTimeout(()=>el.textContent='',3100)
}
const unlocked=i=>canEnter(data,lessons,i)
const nextOpen=()=>Math.max(0,nextMain(data,lessons))
if(!unlocked(at))at=nextOpen()
const available=()=>inventory(lessons,lesson)
const canPlace=k=>available().some(item=>item.kind===k&&!item.reason)
const hasCatalog=()=>available().length>0
const restriction=()=>lesson.restriction?'<span class="restriction">'+esc(lesson.restriction)+'</span>':''
function unavailable(circuit){
  const usable=new Set(available().filter(item=>!item.reason).map(item=>item.kind))
  return circuit.nodes.find(n=>!usable.has(n.kind)&&!lesson.start.nodes.some(v=>v.id===n.id&&v.kind===n.kind))
}
const star='<span class="level-star" aria-hidden="true">★</span>'
const circle='<i class="route-circle" aria-hidden="true"></i>'
function badge(i,done=false){
  const style=(lessons[i].optional?' challenge':'')+(done?' done':'')
  return '<span class="brief-id'+style+'">'+(done?icon('check',15):'')+number(i)+(lessons[i].optional?star:'')+'</span>'
}
const mapBadge=i=>'<span class="map-number"><span class="brief-id">'+number(i)+'</span>'+(lessons[i].optional?star:'')+'</span>'
// The outer button keeps the same hit area and keyboard order for both shapes.
const challengeShape='<svg class="stop-star" aria-hidden="true" viewBox="0 0 44 44">'+
  '<path d="M20 4.6Q22 .6 24 4.6L29.2 14L39.7 16Q43 16.6 40.6 19.2L33.1 27L34.5 37.4Q35 40.8 31.8 39.3L22 34.8L12.2 39.3Q9 40.8 9.5 37.4L10.9 27L3.4 19.2Q1 16.6 4.3 16L14.8 14Z"/></svg>'
const art=emblem('detach')
const logo='<span class="course-seal">'+art+'</span>'
const levelName=i=>(lessons[i].optional?'可选挑战 · ':'')+number(i)+' '+lessons[i].name+(data.done.includes(i)?' · 已通关':'')
const navBtn=(i,style,content)=>btn('level:'+i,levelName(i),null,style+(lessons[i].optional?' challenge':''),
  (i===at?'aria-current="step" ':'')+(unlocked(i)?'':'aria-disabled="true" data-blocked'),content)
// Current position and saved completion are independent, including across chapters.
function levelStop(i,chapter){
  const done=data.done.includes(i),n=i-chapter.start+1
  const state=[i===at?'here':'',done?'done':''].filter(Boolean).join(' ')
  const label=done?icon('check'):lessons[i].optional?'<span class="stop-index'+(n>9?' double':'')+'">'+n+'</span>':n
  return navBtn(i,state,(lessons[i].optional?challengeShape:'')+label)
}
function adjacentStops(offset){
  const chapter=chapters[lesson.chapterIndex+offset]
  if(!chapter)return ''
  const count=Math.min(2,chapter.count)
  const start=chapter.start+(offset<0?chapter.count-count:0)
  const side=offset<0?'previous':'next'
  return '<span class="adjacent '+side+'" role="group" aria-label="'+(offset<0?'上一章':'下一章')+' · '+esc(chapter.title)+'">'+
    Array.from({length:count},(_,j)=>levelStop(start+j,chapter)).join('')+'</span>'
}
function header(){
  hideTooltip()
  const audio=audible(soundSettings.read())
  const chapter=chapters[lesson.chapterIndex]
  const start=Math.max(chapter.start,Math.min(at-3,chapter.start+chapter.count-7))
  const title=phone?lesson.name:'证明完毕'
  $('header').innerHTML=btn('map',phone?'关卡地图 · '+levelName(at):'证明完毕 · 关卡地图',null,'course-switch'+(title.length>7?' long-title':''),'aria-haspopup="dialog"',
    logo+(phone?badge(at,data.done.includes(at)):'')+'<strong>'+esc(title)+'</strong>'+icon('down',16))+
    (phone?'':'<nav class="play-stops" aria-label="关卡导航">'+adjacentStops(-1)+
      '<span class="chapter-stops">'+Array.from({length:Math.min(7,chapter.count)},(_,j)=>levelStop(start+j,chapter)).join('')+'</span>'+
      adjacentStops(1)+'</nav>')+
    '<div class="head-tools">'+headerActions(audio)+'</div>'
  fitHeader()
}
function headerActions(audio){
  const sound=audio?'静音':'开启音效',glyph=audio?'sound':'mute'
  const reference=textBtn('book','百科','book','headbtn')+textBtn('guide','操作指南','guide','headbtn')
  const bulb=icon('hint',21,'var(--play-gold)')
  if(phone)return (lesson.hints.length?btn('hint','提示',null,'headbtn','',bulb):'')+
    reference+btn('sound',sound,glyph,'headbtn','data-silent')+btn('settings','设置','gear','headbtn')
  return (lesson.text?textBtn('preface','前言','scroll','headbtn'):'')+
    (lesson.hints.length?btn('hint','提示',null,'headbtn brief-tip','',bulb+'<span>提示</span>'):'')+
    reference+textBtn('sound',sound,glyph,'headbtn','data-silent')+textBtn('settings','设置','gear','headbtn')
}
function fitHeader(){
  const bar=$('header'),title=bar.querySelector('.course-switch'),tools=bar.querySelector('.head-tools')
  if(!tools||!bar.clientWidth)return
  if(!phone){
    // Preserve every action and collapse labels from the right as space runs out.
    const labels=all('button span',tools)
    for(const label of labels)label.hidden=false
    const right=bar.getBoundingClientRect().right-parseFloat(getComputedStyle(bar).paddingRight)
    while(labels.length&&tools.getBoundingClientRect().right>right+.5)labels.pop().hidden=true
    return
  }
  const extras=all('button:not([data-do=settings])',tools)
  for(const b of extras)b.hidden=false
  tools.classList.remove('icons-only')
  const boundary=title.getBoundingClientRect().right+10
  if(tools.getBoundingClientRect().left<boundary)tools.classList.add('icons-only')
  while(extras.length&&tools.getBoundingClientRect().left<boundary)extras.pop().hidden=true
}
new ResizeObserver(fitHeader).observe($('header'))
document.fonts.ready.then(fitHeader)
function taskSwitcher(){
  const level=lessons[at]
  if(level.tasks.length<2)return ''
  return '<div class="task-switcher" role="group" aria-label="切换任务">'+level.tasks.map((item,i)=>{
    const status=taskStatus(data,level,i,true),locked=status==='locked'
    const label='任务'+(i+1)+(locked?' · 未解锁':status==='done'?' · 已通过':'')
    const skip=status==='ready'&&level.tasks.slice(0,i).some(prev=>!solved(data,level,prev))
    const symbol=locked?icon('lock',12):status==='done'?icon('check',13):''
    const face='<span class="task-number" aria-hidden="true">'+(i+1)+symbol+'</span>'
    return btn('task:'+i,label,null,skip?'dev-control':status,
      'aria-pressed="'+(i===taskIndex)+'"'+(locked?' disabled':' data-objective="'+esc(item.task)+'"'),face)
  }).join('')+'</div>'
}
function mission(){
  const diagram=lesson.presentation.diagram&&task.given[0]
  const formula=task.goals.length===1?'⊢ '+task.goals[0]:task.goals.join('、')
  $('mission').classList.toggle('shut',phone&&closed)
  $('mission').innerHTML='<div class="mission-copy" id="brief"><div class="brief-head '+(lesson.name.length>=6?'long-title':'')+'">'+badge(at)+'<h1>'+esc(lesson.name)+'</h1></div>'+
    '<div class="brief-text">'+taskSwitcher()+
    '<p class="objective">'+esc(lesson.task)+restriction()+'</p>'+
    (phone&&lesson.text?textBtn('preface','前言','scroll','preface-link'):'')+'</div>'+
    (diagram?'<div class="judgment"><span><b>'+esc(diagram.term)+'</b><small>项</small></span><em>:</em><span><b>'+esc(diagram.type)+'</b><small>类型</small></span></div>':
    '<div class="formula">'+code(formula)+'</div>')+
    '</div>'
  alignTools()
}
function alignTools(){
  if(phone)$('tools').style.setProperty('--task-height',closed?'0px':$('mission').offsetHeight+10+'px')
}
function trayFace(def){
  return '<span class="assembly-icon">'+partArt(def)+'</span><span class="assembly-label">'+esc(def[0])+'</span>'
}
function sidebarHeading(title,glyph){
  return '<h2 class="sidebar-heading">'+icon(glyph)+title+'</h2>'
}
function mobileToggle(action,title,glyph,id,open){
  return textBtn(action,title,glyph,'mobile-key','aria-controls="'+id+'" aria-expanded="'+open+'" aria-pressed="'+open+'"')
}
let trayPosition=null
function shelf(){
  const tray=$('shelf')
  tray.classList.toggle('open',phone&&trayOpen)
  if(!hasCatalog()){tray.replaceChildren();return}
  const items=lesson.tray.filter(canPlace).map(k=>{
    const d=component(k,task)
    return btn('add:'+k,d[0],null,'tray-item','data-assembly-part="tray" data-piece="'+k+'"',trayFace(d))
  }).join('')
  const more=btn('parts','全部元件','plus','catalog-slot','data-tray-slot','<span>全部元件</span>')
  const handle=phone?'':'<button type="button" class="tray-handle" aria-label="移动元件托盘" title="拖动或用方向键移动，双击或按 Home 归位" data-silent></button>'
  tray.innerHTML=handle+'<div id="palette" class="assembly-tray-scroll palette">'+items+(phone?more:'')+'</div>'+(phone?'':more)
}
function trayArea(){
  const work=$('board').getBoundingClientRect(),run=$('dock').getBoundingClientRect()
  return {w:work.width,h:work.height,top:$('tools').getBoundingClientRect().bottom-work.top+12,
    runLeft:run.left-work.left,runTop:run.top-work.top}
}
function positionTray(target,area=trayArea()){
  const tray=$('shelf')
  const {x,y}=trayLocation(area,tray.offsetWidth,tray.offsetHeight,target)
  trayPosition=target?{x,y}:null
  tray.style.setProperty('--tray-x',x+'px')
  tray.style.setProperty('--tray-y',y+'px')
}
function fitTray(){
  if(phone||!$('palette'))return
  const tray=$('shelf'),items=$('palette'),area=trayArea()
  tray.style.setProperty('--tray-limit',Math.floor(area.runLeft-28)+'px')
  tray.classList.remove('compact-parts')
  if(items.scrollWidth>items.clientWidth)tray.classList.add('compact-parts')
  positionTray(trayPosition,area)
}
function leanButton(cls=''){
  return btn('lean','查看 Lean 代码','code',cls,'','<span>Lean</span>')
}
function tools(){
  $('tools').innerHTML='<div class="board-corner">'+btn('slots','切换方案',null,'slots-toggle','aria-expanded="false" aria-controls="slot-menu"',icon('slots',18)+'<span>'+esc(slot().name)+'</span>'+icon('down',15))+
    '<div id="slot-menu" role="group" aria-label="我的方案" hidden></div></div>'+
    '<div class="board-zoom">'+(phone?'':leanButton()+'<i class="sep"></i>')+textBtn('confirm-restart','恢复开局','reset','')+'<i class="sep"></i>'+textBtn('undo','撤销','undo','',undo.length?'':'disabled')+
    textBtn('redo','重做','redo','',redo.length?'':'disabled')+
    (board.nodes.length>1?'<i class="sep"></i>'+btn('arrange','整理画布','arrange','arrange'):'')+
    '<i class="sep"></i>'+btn('minus','缩小','minus')+
    (phone?'':'<output id="zoom">'+Math.round(camera.z*100)+'%</output>')+btn('plus','放大','plus')+
    textBtn('fit',phone?'恢复最小比例并回到顶部':'适配画布','fit','')+'</div>'
  alignTools()
}
function measure(){
  const w=$('board').clientWidth,h=$('board').clientHeight
  size={w,h,cx:w/2,cy:h/2+(phone?15:18)}
}
// Keep the upper edge in world coordinates, independent of the highest saved card.
const mobileTop=-292
const maxZoom=()=>phone?1.8:2.4
let minZoom=1
// Size the gap by the contents between terminals, independent of screen height.
const mobileRowGap=144
function mobileRows(n){return n<=2?n:Math.ceil(n/2)}
const inputRows=()=>Math.max(1,Math.ceil((task.given.length+localEntries.length)/3))
const inputSpace=()=>phone?(inputRows()-1)*134:0
function mobileOrigin(){
  const rows=mobileRows(board.nodes.length)
  const gap=rows?228+(rows-1)*mobileRowGap:lesson.tray.length?144:164
  return mobileTop+50+inputSpace()+gap/2
}
function overlayHeight(initial=false){
  const toolbar=$('tools').querySelector('.board-zoom')
  const inset=toolbar.getBoundingClientRect().bottom-$('board').getBoundingClientRect().top+24
  // Keep pan bounds stable when only the floating task is toggled.
  const extra=closed&&!initial?$('mission').offsetHeight+10:0
  return inset+extra
}
// The toolbar sets the opening camera, not the edge of the dotted canvas.
let canvasTop=mobileTop,settled=new Map()
function boundY(y,height){
  return phone?Math.max(y,canvasTop+Math.ceil(height/2)):y
}
function settleBoard(priority){
  settled.clear()
  if(phone)canvasTop=mobileTop-Math.ceil(overlayHeight()/minZoom)
  const cards=all('.node',$('pieces')).map(el=>{
    const id=el.dataset.id,w=el.offsetWidth,h=el.offsetHeight
    const [x,y]=position(id),side=boundX(4800,w)
    return {id,el,w,h,x,y,left:-side,right:side,top:phone?boundY(-4800,h):-4800,
      bottom:4800,gapX:phone?8:28,gapY:phone?28:18}
  })
  const result=separateCards(cards,priority)
  if(!result)return false
  settled=result
  for(const {id,el,x,y} of cards){
    const [u,v]=settled.get(id)
    el.style.left=u+'px'
    el.style.top=v+'px'
    if(priority&&(u!==x||v!==y)){
      const positions=board.pos[phone?'phone':'desk']??={}
      positions[id]=[u,v]
    }
  }
  return true
}
// Keep automatically paired cards apart when a formula expands.
const rowOffsets=new Map()
let layoutNodes=[],localEntries=[]
function spaceRows(){
  if(board.nodes.length<(phone?3:4))return
  const placed=board.pos[phone?'phone':'desk']||{}
  const pairs=[]
  for(let i=0;i+1<board.nodes.length;i+=2){
    const a=layoutNodes[i].id,b=layoutNodes[i+1].id
    if(placed[a]||placed[b])continue
    const left=$('node-'+a),right=$('node-'+b)
    pairs.push({a,b,left,right,w:left.offsetWidth,v:right.offsetWidth})
  }
  for(const {a,b,left,right,w,v} of pairs){
    const gap=phone?16:32,base=phone?176:230
    const available=phone?size.w-20-gap:Infinity
    // Give unused space from the shorter card to its neighbour.
    const l=Math.min(w,available-Math.min(v,available/2))
    const r=Math.min(v,available-l)
    if(l<w)left.style.maxWidth=l+'px'
    if(r<v)right.style.maxWidth=r+'px'
    const distance=Math.max(base,(l+r)/2+gap)
    const shift=phone?(l-r)/4:0
    for(const [id,el,x] of [[a,left,shift-distance/2],[b,right,shift+distance/2]]){
      rowOffsets.set(id,x)
      el.style.left=x+'px'
    }
  }
}
// Leave room for the ports of widened cards on the outer edges of a desktop row.
function spaceTerminals(){
  if(phone||!board.nodes.length)return
  let left=0,right=0
  for(const {id} of board.nodes){
    if(board.pos.desk?.[id])continue
    const [x]=position(id),half=$('node-'+id).offsetWidth/2
    left=Math.min(left,x-half)
    right=Math.max(right,x+half)
  }
  for(const el of all('.node[data-io]',$('pieces'))){
    const {id}=el.dataset
    if(board.pos.desk?.[id])continue
    const [x]=position(id),margin=el.offsetWidth/2+46
    const target=/^[sl]/.test(id)?Math.min(x,left-margin):Math.max(x,right+margin)
    rowOffsets.set(id,target)
    el.style.left=target+'px'
  }
}
function position(id){
  if(settled.has(id))return settled.get(id)
  const stored=board.pos[phone?'phone':'desk']?.[id]
  if(stored)return stored
  const src=/^[sl]/.test(id),end=id[0]==='t'
  const {w,h}=size
  if(src||end){
    const n=src?task.given.length+localEntries.length:task.goals.length
    const i=id.startsWith('l')?task.given.length+localEntries.findIndex(([k])=>k===id):+id.slice(1),f=i-(n-1)/2
    if(phone){
      const first=mobileTop+50
      if(src&&n>3){
        const cols=Math.ceil(n/inputRows()),row=Math.floor(i/cols),count=Math.min(cols,n-row*cols)
        return [(i%cols-(count-1)/2)*Math.min(170,(w-12)/count),first+row*134]
      }
      return [f*Math.min(170,(w-12)/n),end?2*mobileOrigin()-first-inputSpace():first]
    }
    const room=board.nodes.length===3?418:board.nodes.length>1?354:board.nodes.length?254:170
    const span=lesson.presentation.mode!=='proof'?Math.min(370,(w-260)*.43):Math.min(430,(w-245)*.46)
    return [rowOffsets.get(id)??(end?1:-1)*Math.max(room,span),f*Math.max(115,Math.min(158,(h-115)/Math.max(2.5,n)))]
  }
  const i=layoutNodes.findIndex(n=>n.id===id),n=layoutNodes.length
  if(n===1)return [0,phone?mobileOrigin():0]
  if(phone){
    const cols=n>2?2:1
    const mid=n%2===1&&i===n-1
    return [rowOffsets.get(id)??(mid?0:cols===2?88*(i%2?1:-1):(i?28:-28)),mobileOrigin()+(Math.floor(i/cols)-(mobileRows(n)-1)/2)*mobileRowGap]
  }
  if(n===2)return [(i?1:-1)*Math.min(136,Math.max(98,(w-465)/4)),(i?1:-1)*(w<940?76:45)]
  if(n===3){
    if(lesson.presentation.layout==='parallel')return [i===2?125:-125,i===2?0:(i?90:-90)]
    return [[-186,-82],[0,84],[180,-76]][i]
  }
  return [rowOffsets.get(id)??((i%2)-.5)*230,(Math.floor(i/2)-(Math.ceil(n/2)-1)/2)*158]
}
// Mobile uses a fixed-width board. Measure rendered cards, including saved layouts.
function boundX(x,width){
  if(!phone)return x
  const edge=Math.max(0,Math.floor((size.w/2-8)/minZoom-width/2))
  return clamp(x,-edge,edge)
}
function setPosition(id,x,y){
  const node=$('node-'+id)
  x=boundX(x,node.offsetWidth)
  y=boundY(y,node.offsetHeight)
  const pos=board.pos[phone?'phone':'desk']??={}
  pos[id]=[Math.round(clamp(x,-4800,4800)),Math.round(clamp(y,-4800,4800))]
}
function applyView(){
  if(phone){
    const range=size.w/2*Math.max(0,camera.z/minZoom-1)
    camera.x=clamp(camera.x,-range,range)
    let bottom=mobileTop
    for(const node of all('.node',$('pieces'))){
      const id=node.dataset.id
      const [,y]=position(id)
      bottom=Math.max(bottom,y+node.offsetHeight/2)
    }
    // Allow panning past floating controls without resizing or refitting the board.
    const clearance=$('controls').offsetHeight+$('shelf').offsetHeight+48
    const top=overlayHeight()-size.cy-canvasTop*camera.z
    const limit=Math.min(overlayHeight(true)-size.cy-mobileTop*camera.z,size.h-size.cy-bottom*camera.z-clearance)
    camera.y=clamp(camera.y,limit,top)
  }
  const {x,y,z}=camera
  $('world').style.transform='translate('+(size.cx+x)+'px,'+(size.cy+y)+'px) scale('+z+')'
  $('board').style.backgroundSize=23*z+'px '+23*z+'px'
  $('board').style.backgroundPosition=x+'px '+y+'px'
  $('tools').querySelector('[data-do="minus"]').disabled=z<=minZoom
  $('tools').querySelector('[data-do="plus"]').disabled=z>=maxZoom()
  if($('zoom'))$('zoom').textContent=Math.round(z*100)+'%'
}
function arrange(){
  const cards=all('.node',$('pieces')).map(el=>({id:el.dataset.id,w:el.offsetWidth,h:el.offsetHeight}))
  const pos=flowLayout(cards,board.links,phone,size.w,mobileTop)
  if(!pos)return toast('画布太长，已保留当前布局。')
  const next=structuredClone(board)
  next.pos[phone?'phone':'desk']=pos
  const wasChecked=checked
  edit(next,true)
  if(wasChecked){checked=true;renderBoard();controls()}
  toast('已按接线整理，可撤销。')
}
// Fit the board between the upper toolbar and the bottom controls.
function deskSpace(){
  const work=$('board').getBoundingClientRect()
  return {top:$('tools').getBoundingClientRect().bottom-work.top+22,
    bottom:lowerPanelsTop()-work.top-18}
}
function fit(reset=false){
  const nodes=all('.node',$('pieces'))
  let x1=Infinity,x2=-Infinity,y1=Infinity,y2=-Infinity
  for(const node of nodes){
    const [x,y]=position(node.dataset.id)
    x1=Math.min(x1,x-node.offsetWidth/2)
    x2=Math.max(x2,x+node.offsetWidth/2)
    y1=Math.min(y1,y-node.offsetHeight/2)
    y2=Math.max(y2,y+node.offsetHeight/2)
  }
  const {top,bottom}=phone?{top:0,bottom:size.h-100}:deskSpace()
  const width=size.w-(phone?18:84)
  const z=clamp(Math.min(width/(x2-x1),(bottom-top)/(y2-y1),reset?1:1.15),.22,2)
  if(phone){
    camera.z=clamp(Math.min(z,(size.h-104)/(y2-mobileTop)),.9,1)
    // Fit a single starter row above the tray on short screens. Opening or
    // closing panels later never changes the player's zoom.
    if(trayOpen&&board.nodes.length===1&&!Object.keys(board.pos.phone||{}).length){
      const trayTop=$('shelf').getBoundingClientRect().top
      const start=$('tools').querySelector('.board-zoom').getBoundingClientRect().bottom+24
      const available=trayTop-start-10
      if(available>0)camera.z=Math.min(camera.z,Math.max(.8,available/(y2-mobileTop+13)))
    }
    camera.y=overlayHeight(true)-size.cy-Math.min(y1,mobileTop)*camera.z
  }else{
    camera={x:-(x1+x2)*z/2,y:(top+bottom)/2-size.cy-(y1+y2)*z/2,z}
  }
  minZoom=camera.z
  if(phone)settleBoard()
  applyView()
  draw()
}
const isIn=k=>k.includes('.')
const nodeOf=k=>k.split('.')[0]
const portEl=k=>$('port-'+k)
const portName=k=>portEl(k)?.getAttribute('aria-label')
function socket(k,title,i=0,n=1){
  const input=isIn(k)
  const pos=(i+.5)/n*100
  return '<button class="port '+(input?'in':'out')+'" aria-label="'+esc(title)+'" data-port="'+k+'" id="port-'+k+'" style="--offset:'+pos+'%" title="'+esc(title)+'"></button>'
}
function tile(id,html,attr='',cls=''){
  const [x,y]=position(id)
  return '<div class="node '+cls+'" id="node-'+id+'" data-id="'+id+'" tabindex="0" style="left:'+x+'px;top:'+y+'px" '+attr+'>'+html+'</div>'
}
const chinese={Nat:'自然数',Bool:'布尔值',Type:'类型宇宙','Type 1':'更高的宇宙',Prop:'命题'}
// Keep solver notation and accessible port names intact. Wrap whole tokens
// so a subscript never breaks onto the next line on a narrow phone.
function portFormula(value){
  const text=esc(value)
  if(/^[A-Za-zα-ω][₀-₉0-9]*$/u.test(text))return '<i class="port-symbol">'+text+'</i>'
  return text.replace(/\?(?:[APBxfh]?[₀-₉]+)?/gu,token=>'<i class="port-symbol pending-symbol">'+token+'</i>')
}
let terms,faces,phoneTermsOpen=false,termFocus=''
function paintTerms(){
  const pane=$('term-panel')
  pane.hidden=!terms||(phone&&!phoneTermsOpen)
  pane.setAttribute('aria-label',phone?'类型速查':'类型检查')
  const top=(pane.querySelector('.term-list')||pane).scrollTop
  const rows=!pane.hidden?terms.rows.map((r,i)=>
    '<button data-do="highlightTerm:'+i+'" class="term-line'+(r.local?' scoped':'')+'" title="'+esc(r.full+' : '+r.type)+'"><b>'+esc(r.term)+'</b><span>:</span><span>'+esc(r.type)+'</span></button>'
  ).join(''):''
  const count=!pane.hidden&&lesson.features.backward&&!report.pass?obligations(report).length:0
  const goals=count?textBtn('obligations','待证 '+count,'wire','goal-list-btn'):''
  pane.innerHTML=phone||!terms?goals+rows:
    '<div class="type-head">'+sidebarHeading('类型检查','terms')+goals+'</div>'+
    '<div id="term-list" class="term-list">'+rows+'</div>'
  const list=pane.querySelector('.term-list')||pane
  list.scrollTop=top
  highlightTerms()
}
function highlightTerms(){
  for(const el of all('.term-lit',$('ports')))el.classList.remove('term-lit')
  if($('term-panel').hidden)return
  all('.term-line',$('term-panel')).forEach((el,i)=>{
    const row=terms.rows[i],active=termFocus===JSON.stringify([row.term,row.type])
    el.setAttribute('aria-pressed',active)
    if(active)for(const k of row.ports)portEl(k)?.classList.add('term-lit')
  })
}
function terminals(){
  const intro=lesson.presentation.mode!=='proof',match=lesson.presentation.mode==='match'
  return task.given.map(({term,type,local,label},i)=>{
    if(label)term=label
    const id='s'+i,tag=local?'局部':intro?'项':'已知'
    const desc=term+' : '+type
    return tile(id,'<span class="io-badge">'+tag+'</span>'+
      (intro?termArt(term,type):'')+'<div class="terminal-text">'+
      ('<b>'+(intro?esc(term):portFormula(faces?.[id]??term))+'</b>'+(match||terms?'':'<span> : '+(intro?esc(type):portFormula(type))+'</span>'))+'</div>'+
      socket(id,tag+' '+(faces?.[id]??term)+' 的输出端口'),'data-io="in" aria-label="'+esc(match?term:desc)+'"','is-source'+(local?' local':''))
  }).join('')+task.goals.map((g,i)=>{
    const id='t'+i,tag=intro?'类型':'目标',r=report.results[i]
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text"><b>'+(intro?esc(g):portFormula(g))+'</b>'+
      (intro&&chinese[g]?'<small>'+chinese[g]+'</small>':'')+'</div>'+
      socket(id+'.0',tag+' '+(terms?.names[id+'.0']?terms.names[id+'.0']+' : ':'')+g+' 的输入端口')+(checked?'<i class="mark">'+icon(r.pass?'check':'close')+'</i>':''),
      'data-io="out" data-goals="'+task.goals.length+'" aria-label="'+tag+' '+esc(g)+'"','is-sink'+(checked?(r.pass?' pass':' fail'):''))
  }).join('')
}
let labels,scopePalette={byOwner:new Map(),byLocal:new Map()}
function markScopes(){
  const mark=(id,hue)=>{
    const node=$('node-'+id)
    node.style.setProperty('--scope-hue',hue)
    node.classList.add('scope-colored')
  }
  for(const [id,l] of localEntries){
    const hue=scopePalette.byLocal.get(id)
    mark(id,hue)
    mark(l.owner,hue)
  }
  for(const node of all('.scope-body',$('pieces'))){
    const {scope}=report.values[node.dataset.id]
    const colors=[...scopePalette.byLocal].filter(([id])=>scope.has(id)).map(([,hue])=>hue)
    if(!colors.length)continue
    // Offset one dashed stroke per dependency on the same rounded border.
    // A whole number of cycles keeps the colours alternating across the seam.
    const cycle=12*colors.length,length=cycle*Math.ceil(48/colors.length)
    node.insertAdjacentHTML('beforeend','<svg class="scope-border" aria-hidden="true">'+
      colors.map((hue,i)=>'<rect width="100%" height="100%" pathLength="'+length+'" style="--scope-hue:'+hue+
        '" stroke-dasharray="8 '+(cycle-8)+'" stroke-dashoffset="'+(-i*12)+'"/>').join('')+'</svg>')
  }
}
function unit(node){
  const {id,kind}=node,d=component(kind,task),v=report.values[id],bad=v.msg&&!v.empty
  const reverse=lesson.features.named
  const name=labels.get(id)
  const preview=bad?'×':terms?faces[id]:!reverse&&(v.empty||v.type?.includes('?'))?'?':v.type||'?'
  const scope=kind==='bind'?' scope-owner':reverse&&v.scope.size?' scope-body':''
  const wide=preview.length>7
  return tile(id,gateFace(d,name,id,preview,bad,v.msg?'':v.term+' : '+v.type),
    'data-assembly-part="gate" aria-label="'+esc(name)+'"','is-part'+scope+(reverse?' dynamic':'')+(wide||reverse?' long':''))
}
function gateFace(d,name,id,preview,bad=false,title=''){
  const portAt=(j,s)=>id?(s?socket(id+'.'+j,name+' · '+s+'输入',j,d[3].length):socket(id,name+' 的输出端口')):
    '<span aria-hidden="true" class="port '+(s?'in':'out')+'" style="--offset:'+((j+.5)/(s?d[3].length:1)*100)+'%"></span>'
  function premise(s,j){
    if(!id||!lesson.features.named)return '<span>'+esc(s)+portAt(j,s)+'</span>'
    const p=report.ports[id+'.'+j]
    const short=faces[id+'.'+j],text=terms.names[id+'.'+j]+' : '+p.type
    return '<span class="premise '+(p.filled?'filled':'open')+'"><b title="'+esc(text)+'">'+portFormula(short)+'</b>'+portAt(j,text)+'</span>'
  }
  const display=preview.length>70?preview.slice(0,67).replace(/\?[APBxfh]?[₀-₉]*$/u,'')+'…':preview||'?'
  const output='<span class="readout '+(bad?'bad':'')+'" title="'+esc(title)+'">'+
    (id?portFormula(display):esc(display))+'</span>'+portAt(0)
  return '<span class="node-head">'+partArt(d)+'<b>'+esc(name)+'</b></span>'+
    '<span class="labels">'+d[3].map(premise).join('')+'</span>'+
    (id?'<span class="gate-output">'+output+'</span>':output)
}
const localTag=l=>({parameter:'局部输入',assumption:'局部假设',arbitrary:'任取对象'})[l.role]
function renderBoard(priority){
  settled.clear()
  const invalid=invalidInputs(board,report,links=>assess({...board,links},task))
  terms=lesson.features.named?termIndex(task,board,report):null
  faces=terms?portDisplay(report,terms.names):null
  labels=componentLabels(board.nodes,task)
  layoutNodes=board.nodes.slice().sort((a,b)=>Number(a.kind==='bind')-Number(b.kind==='bind'))
  localEntries=Object.entries(report.locals).filter(([key,l])=>!l.type.startsWith('?')||Object.values(board.links).includes(key))
  scopePalette=scopeColors(board.nodes,localEntries,scopePalette.byOwner)
  for(const [,l] of localEntries)labels.set(l.owner,({parameter:'函数抽象',assumption:'假设',arbitrary:'任取'})[l.role]+' '+l.name)
  const grouped=new Map()
  for(const {id,kind} of board.nodes)if(kind==='app'){
    const name=report.values[id].rule||parts.app[0]
    if(!grouped.has(name))grouped.set(name,[])
    grouped.get(name).push(id)
  }
  for(const [name,ids] of grouped)ids.forEach((id,i)=>labels.set(id,ids.length>1?name+' '+(i+1):name))
  measure()
  $('board').className='kit-board'+(lesson.presentation.mode!=='proof'?' intro':'')+(lesson.presentation.mode==='match'?' first':'')
  $('board').style.setProperty('--num',Math.max(phone?Math.ceil((task.given.length+localEntries.length)/inputRows()):task.given.length+localEntries.length,task.goals.length))
  rowOffsets.clear()
  const localCards=localEntries.map(([id,l])=>{
    const desc=l.name+' : '+l.type,tag=(l.role==='assumption'?'假设':localTag(l))+(faces?.[id]===l.name?'':' '+l.name)
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text">'+portFormula(faces?.[id]??desc)+'</div>'+
      socket(id,tag+' '+desc+' 的输出端口'),'data-io="in" aria-label="'+esc(desc)+'"','is-source local scope-local')
  }).join('')
  $('pieces').innerHTML=terminals()+localCards+board.nodes.map(unit).join('')
  mountPorts()
  for(const key of invalid)portEl(key)?.setAttribute('aria-invalid','true')
  markScopes()
  paintTerms()
  spaceRows()
  spaceTerminals()
  if(!settleBoard(priority))return false
  applyView()
  refresh()
  return true
}
// A transformed card creates its own stacking context. Keep the responsive
// layout anchors on the cards, but put the interactive sockets above the SVG.
let sockets=[]
function mountPorts(){
  const layer=$('ports')
  layer.replaceChildren()
  sockets=all('button.port',$('pieces')).map(button=>{
    const anchor=document.createElement('span')
    anchor.className=button.className+' port-anchor'
    anchor.style.cssText=button.style.cssText
    anchor.setAttribute('aria-hidden','true')
    const result=button.parentElement.querySelector(':scope > .readout')
    if(result)button.setAttribute('aria-description',result.title||result.textContent)
    button.replaceWith(anchor)
    layer.append(button)
    return {anchor,button,owner:anchor.closest('.node')}
  })
}
function positionPorts(){
  const origin=$('world').getBoundingClientRect()
  const centers=new Map()
  for(const {anchor,button} of sockets){
    const r=anchor.getBoundingClientRect()
    centers.set(button.dataset.port,[(r.left+r.width/2-origin.left)/camera.z,(r.top+r.height/2-origin.top)/camera.z])
  }
  for(const {button,owner} of sockets){
    const [x,y]=centers.get(button.dataset.port)
    button.classList.toggle('moving',owner.classList.contains('moving'))
    button.style.left=x+'px'
    button.style.top=y+'px'
  }
  return centers
}
function point(k){
  const el=portEl(k).getBoundingClientRect(),origin=$('world').getBoundingClientRect()
  return [(el.left+el.width/2-origin.left)/camera.z,(el.top+el.height/2-origin.top)/camera.z]
}
function curve([x,y],[u,v]){
  const dx=Math.abs(x-u)*.51,dy=Math.abs(y-v)*.51
  return 'M'+x+' '+y+' C'+(phone?[x,y+dy,u,v-dy,u,v]:[x+dx,y,u-dx,v,u,v]).join(' ')
}
const tone=id=>id[0]==='s'?(+id.slice(1)%6):(+id.slice(1)+3)%6
function wireColor(id){
  const hue=scopePalette.byLocal.get(id)
  return hue==null?'var(--w'+tone(id)+')':'hsl('+hue+' 55% var(--scope-light))'
}
function draw(ghost=null,hover=''){
  const centers=positionPorts()
  const svg=[]
  const lit=new Set()
  const pairs=Object.entries(board.links)
  for(const [input,output] of pairs){
    const active=(!port&&sel&&(sel===output||sel===nodeOf(input)))||hover===output||hover===input||port===output||port===input
    if(active){lit.add(input);lit.add(output)}
    const d=curve(centers.get(output),centers.get(input))
    const fail=checked&&input.startsWith('t')&&!report.results[+input[1]].pass
    const c=fail?'var(--fail)':wireColor(output)
    svg.push('<g class="wire '+(active?'lit':'')+'" style="color:'+c+'"><path class="halo" d="'+d+'"/><path class="lead" d="'+d+'"/></g>')
  }
  if(ghost&&port)svg.push('<path class="ghost" d="'+curve(...(isIn(port)?[ghost,centers.get(port)]:[centers.get(port),ghost]))+'"/>')
  $('wires').classList.toggle('focus-wires',lit.size>0)
  $('wires').innerHTML=svg.join('')
  for(const el of all('.port',$('ports'))){
    const k=el.dataset.port,src=isIn(k)?board.links[k]:k
    el.style.setProperty('--wire',src?wireColor(src):'var(--w0)')
    el.classList.toggle('connected',isIn(k)?!!src:pairs.some(([,s])=>s===k))
    el.classList.toggle('armed',k===port)
    el.classList.toggle('possible',!!port&&isIn(k)!==isIn(port)&&nodeOf(k)!==nodeOf(port))
    el.classList.toggle('lit',lit.has(k))
    el.setAttribute('aria-pressed',String(k===port))
  }
}
function refresh(){
  if(port&&!portEl(port))port=null
  if(sel&&!$('node-'+sel))sel=null
  for(const n of all('.node',$('pieces')))n.classList.toggle('selected',n.dataset.id===sel)
  draw()
  const node=board.nodes.find(n=>n.id===sel)
  if(!node||moveTarget!==sel)moveTarget=null
  $('board').classList.toggle('placing',!!moveTarget)
  $('selection').innerHTML=port?'<div class="choice"><span>'+esc(portName(port))+'</span>'+textBtn('ports','选择另一端','wire','')+'</div>':
    node?'<div class="choice inspect-choice">'+textBtn('inspect','详情','info','')+'</div><div class="choice"><b>'+esc(labels.get(sel))+'</b>'+(node.kind==='subst'&&(report.values[sel].sites?.count>1||node.positions)?textBtn('positions','替换位置','replace',''):'')+textBtn('move','移动','move','','aria-pressed="'+!!moveTarget+'"')+(lesson.deletable?'<i class="sep"></i>'+textBtn('remove','删除','delete',''):'')+'</div>':''
}
// The workspace stays full-size. Measure only the overlays that sit below
// the selected component's actions, including safe-area padding and wrapping.
function lowerPanelsTop(){
  const boxes=[$('dock').querySelector('.task-controls')]
  if(phone)boxes.push($('shelf'))
  else if($('shelf').getBoundingClientRect().bottom>boxes[0].getBoundingClientRect().top-72)boxes.push($('shelf'))
  return Math.min(...boxes.map(el=>el.getBoundingClientRect()).filter(r=>r.height).map(r=>r.top))
}
function alignSelection(){
  if(!lesson||$('screen-notice').open)return
  const pane=$('selection').parentElement
  const work=pane.getBoundingClientRect()
  const run=$('dock').querySelector('.task-controls')
  if(!run)return
  const anchor=run.getBoundingClientRect()
  const top=lowerPanelsTop()
  pane.style.setProperty('--action-inset',Math.max(8,work.right-anchor.right)+'px')
  $('level').style.setProperty('--action-bottom',Math.ceil(work.bottom-top)+10+'px')
}
const selectionInsets=new ResizeObserver(alignSelection)
function controls(){
  const won=checked&&report.pass
  const label=busy?'快进':won?'通关小结':'提交验证'
  const mobileKeys=phone?mobileToggle('fold',closed?'展开任务':'收起任务','file','mission',!closed)+
    (hasCatalog()?mobileToggle('tray','元件托盘','tray','shelf',trayOpen):'')+
    leanButton('mobile-key')+
    (lesson.features.named?mobileToggle('terms','类型速查','terms','term-panel',phoneTermsOpen):''):''
  $('dock').innerHTML=mobileKeys+'<div class="task-controls">'+
    btn(won&&!busy?'summary':'submit',label,busy?'fast':won?'check':'flag','play-action run-go '+(busy?'is-busy':won?'is-pass':checked?'is-fail':''),'','<span>'+label+'</span>')+'</div>'
  selectionInsets.disconnect()
  for(const el of [$('shelf'),$('dock').querySelector('.task-controls'),$('board'),$('controls')])selectionInsets.observe(el)
}
$('sidebar-art').innerHTML=missionScene('detach')
function layoutPanels(){
  if(phone){
    $('sidebar').after($('shelf'))
    $('selection').before($('term-panel'))
  }else{
    $('sidebar-art').before($('term-panel'))
    $('selection').before($('shelf'))
  }
}
function render(full=false,reset=false,priority){
  hideTooltip()
  blockedWire=false
  report=assess(board,task)
  $('level').className='level '+(phone?'play-phone cl-phone':'play-desk cl-level')
  if(full){header();mission()}
  shelf();tools();controls();fitTray()
  if(!renderBoard(priority))return false
  if(reset)fit(true)
  return true
}
function resetPanels(){
  closed=false
  trayOpen=phone&&lesson.tray.length>0
  phoneTermsOpen=false
  termFocus=''
}
function newSlot(){return {name:'方案 1',board:starter(lesson)}}
function go(i,keep=false,requested){
  if(!unlocked(i))return locked(i)
  scopePalette.byOwner.clear()
  closeAll();stopRun()
  const level=lessons[i]
  const remembered=level.tasks.findIndex(t=>t.taskId===data.taskAt[level.id])
  const index=requested??remembered
  taskIndex=level.tasks[index]&&taskStatus(data,level,index,true)!=='locked'?index:0
  if(at!==i)trayPosition=null
  at=i
  lesson={...level,...playableTask(level.tasks[taskIndex],data.done)}
  task=lesson.cases[0]
  if(level.id==='s2-2-frame')lesson.tray=lesson.tray.concat(['addEq','mulEq'].filter(k=>lesson.tools.includes(k)))
  data.taskAt[level.id]=lesson.taskId
  group=data.sets[taskKey(level,lesson)]??={index:0,saves:[newSlot()]}
  restoreBoard(slot(),lesson)
  board=slot().board
  undo=[];redo=[];sel=port=null;spot=null
  checked=solved(data,level,lesson)&&assess(board,task).pass
  if(!keep){resetPanels();tipCount=1}
  toast('');render(true,true)
  if(!keep&&lesson.text&&!data.done.includes(i))preface()
  save()
}
function edit(next,refit=false,chosen=null,priority=chosen){
  undo.push(board)
  if(undo.length>100)undo.shift()
  redo=[];board=next;sel=chosen;port=null;checked=false;stopRun();toast('')
  if(!render(false,refit,priority)){
    board=undo.pop();render();toast('画布空间不足，请先整理元件。');return
  }
  save()
}
function history(back){
  const from=back?undo:redo
  if(!from.length)return
  ;(back?redo:undo).push(board)
  const previous=board
  board=from.pop()
  port=sel=null;checked=checked&&JSON.stringify(previous.links)===JSON.stringify(board.links)&&JSON.stringify(previous.nodes)===JSON.stringify(board.nodes);stopRun();toast('');cue('undo');save();render(false,true)
}
function pick(k){
  sel=null
  if(busy){stopRun();controls()}
  if(port===k)port=null
  else if(!port&&board.links[k]){
    const next=structuredClone(board)
    delete next.links[k];edit(next);cue('undo')
  }else if(!port||isIn(port)===isIn(k)){
    port=k;cue('tap')
    $('announcement').textContent='已选中'+portName(k)+'，请选择另一端。'
  }else{
    const input=isIn(k)?k:port,src=isIn(k)?port:k
    if(loop(board.links,src,nodeOf(input))){blockedWire=true;cue('blocked');return}
    const next=structuredClone(board);next.links[input]=src
    if(escapesScope(next)){
      blockedWire='局部变量只能用于所属抽象的函数体。'
      cue('blocked');return
    }
    edit(next);cue('connect')
  }
  refresh()
}
function add(kind,xy){
  if(!canPlace(kind))return
  if(board.nodes.length>=48)return toast('工作台最多放 48 个元件。')
  const id='p'+board.uid
  const next=structuredClone(board)
  next.uid++;next.nodes.push({kind,id})
  const manual=!!xy||!!spot
  if(manual){
    const positions=next.pos[phone?'phone':'desk']??={}
    // A manual drop should not trigger a new default grid for existing parts.
    for(const [key,point] of settled)positions[key]=[...point]
    positions[id]=(xy||spot).map(n=>Math.round(clamp(n,-4800,4800)))
  }
  spot=null
  edit(next,!manual,manual?id:null,id)
  cue('place')
}
function remove(id){
  if(!lesson.deletable){
    if($('node-'+id)?.classList.contains('moving'))renderBoard()
    return toast('本关元件不可删除。')
  }
  const next=structuredClone(board)
  next.nodes=next.nodes.filter(n=>n.id!==id)
  for(const [k,v] of Object.entries(board.links))if(nodeOf(k)===id||v===id||v===localId(id))delete next.links[k]
  Object.values(next.pos).forEach(l=>{delete l[id];delete l[localId(id)]});edit(next,true)
}
function stopRun(){
  clearTimeout(busy);busy=null
  all('.tracing').forEach(el=>el.classList.remove('tracing'))
}
// Walk only the submitted circuit, in dependency order. No stored solutions are needed.
function trace(){
  const steps=[],visited=new Set()
  if(report.judgments)return report.results.map((result,i)=>({
    id:board.links['t'+i+'.0']||'t'+i,label:'局部目标',
    expr:result.judgment||result.msg,issue:!result.pass
  }))
  function visit(id){
    if(!id||visited.has(id))return
    visited.add(id)
    const j=board.nodes.findIndex(n=>n.id===id)
    const val=report.values[id]
    if(!val)return
    let label=report.locals[id]?localTag(report.locals[id]):'已知'
    if(j>=0){
      const def=component(board.nodes[j].kind,task)
      label=labels.get(id)
      def[3].forEach((_,i)=>visit(board.links[id+'.'+i]))
    }
    const source=id.startsWith('s')&&task.given[+id.slice(1)]
    if(!val.msg||val.id===id)steps.push({id,label,expr:val.msg||(j<0?(source?.label||val.term)+' : ':'')+val.type,issue:!!val.msg})
  }
  report.results.forEach((result,i)=>{
    visit(board.links['t'+i+'.0'])
    if(result.msg&&!steps.some(s=>s.expr===result.msg))steps.push({id:'t'+i,label:'目标',expr:result.msg,issue:true})
  })
  return steps
}
function locateNode(id){
  const el=$('node-'+id)
  if(!el)return
  const [x,y]=position(id)
  const {top,bottom}=phone?{top:0,bottom:0}:deskSpace()
  camera.x=-x*camera.z
  camera.y=-y*camera.z+(phone?-size.h*.09:(top+bottom)/2-size.cy)
  applyView();refresh()
}
function showObligations(){
  const r=report,items=obligations(r)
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
  if(blockedWire)steps.unshift({label:'接线',expr:typeof blockedWire==='string'?blockedWire:'不能把输出接回它自己的输入。',issue:true})
  // Disconnected components do not participate in validation, but can still have errors.
  board.nodes.forEach(({id})=>{
    const v=report.values[id]
    if(report.judgments&&steps.some(s=>s.id===id))return
    if(v?.msg&&v.id===id&&!steps.some(s=>s.id===id)){
      steps.push({label:'未接入目标 · '+labels.get(id),expr:v.msg,issue:true})
    }
  })
  const log=steps.map(s=>'<li class="'+(s.issue?'bad':'')+'"><span>'+s.label+'</span><code>'+esc(s.expr)+'</code></li>').join('')
  dialog('Lean 预览','<h3>构造过程</h3><ol class="trace">'+log+'</ol><h3>由接线生成的代码</h3><pre tabindex="0">'+esc(formatLean(report.code))+'</pre><p class="sub">'+(report.ir.goals.some(g=>!g.root||!report.ir.facts[g.root].valid)?'下划线表示缺少可用的证明项。':'')+'当前接线由游戏检查。Lean 离线核验仅覆盖内置参考答案。</p>'+actionBar(textBtn('copy','复制代码','copy','btn aux'),primary('close','回到工作台')),'reading')
}
function submit(){
  closed=false
  trayOpen=phoneTermsOpen=false
  termFocus=''
  port=sel=moveTarget=null
  if(phone){mission();shelf()}
  paintTerms();refresh()
  const blocked=unavailable(board)
  if(blocked){controls();return toast('「'+labels.get(blocked.id)+'」尚未解锁，请先移除或解锁。')}
  if(busy){finish();return}
  if(checked&&report.pass){controls();summary();return}
  checked=false
  const steps=trace()
  let step=0
  function advance(){
    all('.tracing').forEach(el=>el.classList.remove('tracing'))
    const item=steps[step++]
    if(!item){finish();return}
    $('node-'+item.id)?.classList.add('tracing')
    busy=setTimeout(advance,clamp(1350/steps.length,85,225))
  }
  busy=setTimeout(advance,50);controls()
}
function finish(){
  stopRun()
  checked=true
  if(!report.pass){
    render()
    const err=report.first
    $('node-'+err.id)?.classList.add('error')
    $('announcement').textContent='验证未通过，可打开 Lean 代码查看详情。'
    cue('miss')
  }else{
    recordTask(data,lessons[at],at,lesson,board,slot().reference?null:slot().name)
    save();render(true);cue('win');summary()
  }
}

function dialog(title,content,cls=''){
  hideTooltip()
  const d=document.createElement('dialog')
  d.className='play-dialog '+cls
  d.setAttribute('aria-label',title)
  d.innerHTML='<div><header><h2>'+title+'</h2>'+btn('close','关闭','close','dialog-back')+'</header><section>'+content+'</section></div>'
  document.body.append(d)
  d.addEventListener('click',e=>{if(e.target===d)d.close()})
  d.addEventListener('close',()=>d.remove())
  d.showModal()
  return d
}
const topDialog=()=>all('dialog[open]').at(-1)
const close=()=>{const d=topDialog();if(d&&!d.matches('.update-notice'))d.close()}
function closeAll(){all('dialog[open]:not(.update-notice)').reverse().forEach(d=>d.close())}
const actionBar=(...btns)=>'<div class="dialog-actions">'+btns.join('')+'</div>'
const primary=(act,s,i='')=>textBtn(act,s,i,'btn is-primary')
function pathPanel(res){
  const {given,steps}=proofPath(res)
  const goals=res.ir.goals.map(g=>code(g.statement)).join('、')
  const facts=given.map(g=>code(g.term+' : '+g.type)).join('')
  const rows=steps.map(({title,text,refs},i)=>{
    const body=text.map(fragment=>typeof fragment==='string'?esc(fragment):code(fragment.math)).join('')
    return '<li><span class="proof-ordinal" aria-hidden="true">'+(i+1)+'</span><div><strong>'+esc(title)+'</strong>'+
      (refs.length?'<small>由第 '+refs.join('、')+' 步</small>':'')+'<p>'+body+'</p></div></li>'
  }).join('')
  return '<div class="proof-path">'+
    '<div class="proof-statement"><div><b>目标</b><div>'+goals+'</div></div>'+
    (facts?'<div><b>已知</b><div class="proof-givens">'+facts+'</div></div>':'')+'</div>'+
    '<ol class="proof-steps">'+rows+'</ol>'+
    (res.ir.behavior?'<p class="behavior-ok">构造的函数也通过了计算检查。</p>':'')+
    (res.judgments?'':'<details class="origin"><summary>查看 Lean 表达式预览'+icon('down',17)+'</summary><pre tabindex="0">'+esc(formatLean(res.code))+'</pre></details>')+'</div>'
}
function summaryAdvance(){
  if(hasNextTask())return primary('nextTask','下一任务','taskNext')
  if(!data.done.includes(at))return primary('prevTask','上一任务','taskBack')
  // Replaying a solved level follows the map, including optional challenges.
  const next=lessons[at+1]
  if(!next||!unlocked(at+1))return primary('fullmap','完整地图')
  const title=next.config.series.id!==lesson.config.series.id?'下一系列':next.chapterIndex!==lesson.chapterIndex?'下一章':'下一关'
  return primary('level:'+(at+1),title)
}
function summary(){
  const series=lesson.config.series
  const cleared=lessons.every((l,i)=>l.config.series.id!==series.id||l.optional||data.done.includes(i))
  const earned=lessons[at].rewards
  const prize=earned.length&&!hasNextTask()&&data.done.includes(at)?
    '<div class="earned">后续关卡可用 · '+earned.map(k=>esc(parts[k][0])).join('、')+'</div>':''
  const partial=!!report.judgments
  const heading=partial?'子目标推导':(task.behavior||lesson.presentation.mode!=='proof')?'构造过程':'证明过程'
  const title=partial?'已找到全部子目标':hasNextTask()?taskLabel()+'通过':lesson.optional?'挑战通过':cleared?series.title+' · 主线通关':'验证通过'
  dialog(title,'<div class="won">'+airship()+'<h3>'+number(at)+(lesson.optional?star:'')+'　'+esc(lesson.name)+'</h3>'+
    (lesson.outro?'<p>'+esc(lesson.outro)+'</p>':'')+'</div>'+
    prize+'<div class="proof-heading"><h3>'+heading+'</h3></div>'+pathPanel(report)+
    actionBar(textBtn('close','留在本关'),summaryAdvance()),'success bottom-sheet')
}
function progress(start=0,n=lessons.length){
  const slice=lessons.slice(start,start+n)
  const required=slice.filter(l=>!l.optional).length,extra=n-required
  const won=data.done.filter(i=>i>=start&&i<start+n)
  const stars=won.filter(i=>lessons[i].optional).length,main=won.length-stars
  return '<span class="route-count"><span aria-label="普通关 '+main+'/'+required+'">'+circle+main+'/'+required+'</span>'+
    (extra?'<span aria-label="挑战关 '+stars+'/'+extra+'">'+star+stars+'/'+extra+'</span>':'')+'</span>'
}
function taskMarks(l,i){
  const labels={locked:'未解锁',ready:'已解锁',done:'已通过'}
  return '<span class="task-marks">'+l.tasks.map((t,j)=>{
    const status=taskStatus(data,l,j,unlocked(i))
    return '<i class="'+status+'" data-mark="任务'+(j+1)+' '+labels[status]+'">'+(status==='locked'?icon('lock',16):status==='done'?icon('check',14):'')+'</i>'
  }).join('')+'</span>'
}
function mapRows(j,expanded){
  const {start,count,title}=chapters[j]
  return '<details class="chapter" '+(expanded?'open':'')+'><summary><span class="ordinal">'+chapters[j].id+'</span><strong>'+esc(title)+'</strong>'+progress(start,count)+icon('down',17)+'</summary><div class="maplist">'+
    lessons.slice(start,start+count).map((l,k)=>{
      const i=start+k
      return navBtn(i,'maprow'+(data.done.includes(i)?' solved':''),mapBadge(i)+'<span>'+esc(l.name)+'</span>'+taskMarks(l,i))
    }).join('')+'</div></details>'
}
function showMap(full=false){
  const hero=full?'<div class="hero">'+scenery('detach')+'<div><h3>证明完毕</h3><p>从数学基础到算术 · Lean 风格形式化证明</p>'+primary('continue','继续游玩','flag')+'</div></div>':''
  const series=[...new Set(chapters.map(c=>c.series.id))].map(id=>{
    const cs=chapters.filter(c=>c.series.id===id),start=cs[0].start,n=cs.reduce((acc,c)=>acc+c.count,0)
    const required=lessons.slice(start,start+n).filter(l=>!l.optional).length
    const passed=data.done.filter(i=>i>=start&&i<start+n&&!lessons[i].optional).length
    return '<div class="series"><b>'+String(id).padStart(2,'0')+'　'+esc(cs[0].series.title)+'</b>'+progress(start,n)+'</div><progress max="'+required+'" value="'+passed+'"></progress>'+
      '<div class="chapters">'+cs.map(c=>mapRows(chapters.indexOf(c),full||c===chapters[lesson.chapterIndex])).join('')+'</div>'
  }).join('')
  const d=dialog(full?'完整地图':'关卡地图',hero+(!full?textBtn('fullmap','完整地图','map','btn overview'):'')+'<p class="route-key"><span>'+circle+'普通关</span><span>'+star+'挑战关可跳过</span><span>✓ 已通关</span></p>'+series+
    actionBar(data.developer?textBtn('unlock','关卡解锁','code','btn dev-control'):'',textBtn('profiles','游玩档案','file')),(full?'atlas':'drawer'))
  if(!full)d.querySelector('[aria-current]')?.scrollIntoView({block:'nearest'})
}
function configButton(){
  return data.developer?textBtn('config','导出本关配置','code','btn dev-control'):''
}
function developerLinks(){
  return data.developer?textBtn('curriculum','开发纲要','book','btn dev-control')+textBtn('lean-report','Lean 核验','check','btn dev-control')+configButton():''
}
async function showVerification(){
  if(!data.developer)return
  const d=dialog('Lean 离线核验','正在读取本版报告…','reading')
  const section=d.querySelector('section')
  try{
    const response=await fetch('./verification.json',{cache:'no-store'})
    if(!response.ok)throw Error()
    const r=await response.json()
    if(!d.open||!data.developer)return
    const expected=lessons.flatMap(l=>l.tasks.flatMap(t=>t.cases.map((_,i)=>[l.id,t.taskId,i+1])))
    if(r.rows.length!==expected.length||r.rows.some((row,i)=>[row.level,row.task,row.case].some((v,j)=>v!==expected[i][j])))throw Error()
    const detail=l=>r.rows.filter(row=>row.level===l.id).map(row=>{
      const deps=[...new Set(row.checks.flatMap(n=>r.axioms[n]))]
      const n=l.tasks.findIndex(t=>t.taskId===row.task)+1
      return '<details class="origin"><summary>'+esc(l.number+' '+l.name)+' · 任务 '+n+' · 案例 '+row.case+'</summary><p>'+
        (row.kind==='subgoals'?'已核对局部假设与剩余目标，由后续任务补全。':'参考答案已通过 Lean 核验。')+
        '</p><p>公理依赖　'+esc(deps.join('、')||'无')+'</p><pre>'+esc(row.checks.join('\n'))+'</pre></details>'
    }).join('')
    const blocks=chapters.map(c=>{
      const levels=lessons.slice(c.start,c.start+c.count)
      return '<details class="origin"><summary>'+esc(c.series.title+' · '+c.title)+'　'+c.count+' 关</summary>'+levels.map(detail).join('')+'</details>'
    }).join('')
    section.innerHTML='<h3>'+r.levels+' 关 · '+r.tasks+' 个任务 · '+r.cases+' 个案例</h3><p>'+esc(r.version.split(',')[0].replace(' (version',''))+
      ' 已离线检查 '+(r.cases-r.subgoals)+' 个完整案例和 '+r.subgoals+' 个子目标练习。玩家接线仍由游戏本地判定。</p>'+
      actionBar('<a class="btn dev-control" href="./References.lean" download>Lean 源码</a>','<a class="btn dev-control" href="./verification.json" download>核验报告</a>')+
      '<h3>本关参考答案</h3>'+detail(lessons[at])+'<h3>全部章节</h3>'+blocks+
      '<p class="sub">使用报告中的 Lean 版本，在源码所在目录运行</p><pre>lean References.lean</pre><p class="sub">源码 SHA-256</p><pre>'+esc(r.sourceSHA256)+'</pre>'
  }catch{section.textContent='未能获取与当前课程匹配的核验报告，请刷新后重试。'}
}
async function showCurriculum(){
  if(!data.developer)return
  const d=dialog('开发纲要','正在读取纲要…','plan')
  try{
    const {mountPlan}=await import('./curriculum.js')
    if(d.open&&data.developer)mountPlan(d,lessons)
  }catch{d.querySelector('section').textContent='读取失败，请关闭后重试。'}
}
function syncDeveloper(){
  document.documentElement.toggleAttribute('data-developer',data.developer)
  for(const links of all('.settings-links')){
    links.querySelectorAll('.dev-control').forEach(b=>b.remove())
    if(data.developer)links.insertAdjacentHTML('afterbegin',developerLinks())
  }
}
syncDeveloper()
function setDeveloper(enabled){
  if(data.developer===enabled)return
  data.developer=enabled
  syncDeveloper()
  save()
  render(true)
}
const gameVersion=document.documentElement.dataset.version
function logButton(){
  return btn('changelog','更新日志 · 测试版 '+gameVersion,null,'log-link','aria-haspopup="dialog"',
    icon('scroll',19)+'<span>更新日志</span><b>测试版 '+esc(gameVersion)+'</b>'+icon('taskNext',16))
}
function changeItem(change){
  const sep=change.indexOf('｜')
  if(sep<1)return '<li>'+esc(change)+'</li>'
  return '<li><strong>'+esc(change.slice(0,sep))+'</strong> '+esc(change.slice(sep+1))+'</li>'
}
async function showChangelog(){
  const d=dialog('更新日志','正在读取更新日志…','reading changelog bottom-sheet')
  const section=d.querySelector('section')
  try{
    const response=await fetch(new URL('./changelog.json',import.meta.url),{cache:'no-store'})
    if(!response.ok)throw Error()
    const {entries}=await response.json()
    if(!d.open)return
    section.innerHTML=entries.map(({version,date,changes,pending})=>{
      const badge=pending?'未推送':version===gameVersion?'当前版本':''
      return '<article><h3>v'+esc(version)+(badge?'<span>'+badge+'</span>':'')+
        '<time datetime="'+esc(date)+'">'+esc(date)+'</time></h3><ul>'+
        changes.map(changeItem).join('')+'</ul></article>'
    }).join('')
  }catch{
    section.textContent='暂时无法读取更新日志，请稍后重试。'
  }
}
function showAbout(){
  const sequence=aboutGesture()
  const d=dialog('证明完毕','<div class="about">'+btn('emblem','证明完毕图标',null,'about-icon','data-silent',art)+'<h3>项与类型</h3></div>'+logButton()+'<p>用线路拼出证明项。游戏在浏览器内检查本课程涵盖的类型规则，支持的表达式限于关卡元件。玩家接线由游戏本地检查。内置参考答案已另行通过 Lean 离线核验。</p><p>工作台、场景与音效改编自 DravaMmonk 的 <a href="https://github.com/DravaMmonk/games" target="_blank" rel="noopener">games</a>。本版重新编写了关卡和类型检查逻辑。</p><a href="./LICENSE.txt" target="_blank">查看许可说明</a>')
  let closedAt
  d.addEventListener('click',e=>{
    if(e.target.closest('.about-icon'))sequence.tap(performance.now())
    else if(e.target!==d&&!e.target.closest('[data-do=close]'))sequence.interrupt()
  },true)
  d.addEventListener('beforetoggle',e=>{
    if(e.newState==='closed')closedAt=performance.now()
  })
  d.addEventListener('close',()=>{
    if(!sequence.close(closedAt??performance.now()))return
    setDeveloper(!data.developer)
    if(!unlocked(at))go(nextOpen())
    else if(taskStatus(data,lessons[at],taskIndex,true)==='locked')go(at,false,0)
  },{once:true})
}
function manageProfiles(){
  save()
  const rows=archive.profiles.map(({id,name,play})=>{
    const current=id===profileId
    const done=new Set(play.done||[])
    const wins=lessons.filter(l=>done.has(l.id))
    const stars=wins.filter(l=>l.optional).length
    const last=lessons[locate(play.at)]||lessons[0]
    return '<article class="profile-row'+(current?' current':'')+'"><h3>'+esc(name)+(current?' <small>当前档案</small>':'')+'</h3>'+
      '<p>'+circle+' '+(wins.length-stars)+'　★ '+stars+'　·　'+last.number+(last.optional?star:'')+' '+esc(last.name)+'</p><div>'+
      (current?'':textBtn('switchProfile:'+id,'切换','flag'))+textBtn('renameProfile:'+id,'重命名')+
      (current?'':textBtn('deleteProfile:'+id,'删除','','btn danger'))+'</div></article>'
  }).join('')
  dialog('游玩档案','<p>每个档案单独保存通关进度、元件和拼装方案。新档案从第一关开始。</p>'+
    actionBar(primary('newProfile','新建档案','plus'))+'<p class="form-error" role="alert"></p><div class="stack">'+rows+'</div>','bottom-sheet')
}
function editProfile(id){
  const entry=archive.profiles.find(p=>p.id===id)
  let n=archive.serial+1
  while(archive.profiles.some(p=>p.name==='档案 '+n))n++
  const d=dialog(entry?'重命名档案':'新建档案','<label>档案名称<input id="name" maxlength="20" value="'+esc(entry?.name??'档案 '+n)+'"></label>'+
    '<p class="form-error" role="alert"></p>'+actionBar(textBtn('close','取消'),primary(entry?'saveProfile:'+id:'createProfile',entry?'保存':'创建并开始')),'bottom-sheet')
  d.querySelector('input').select()
}
function updateProfile(action,id,name){
  try{
    persist([action,id,name])
  }catch(e){
    topDialog().querySelector('.form-error').textContent=e.name==='Error'?e.message:'无法保存档案，请检查浏览器存储空间。'
    return
  }
  if(action==='create'||action==='switch'){
    profileId=archive.active
    data=loadPlayer(archive)
    resumePlayer()
    document.documentElement.dataset.theme=data.theme
    syncDeveloper()
    const index=locate(data.at)
    go(unlocked(index)?index:nextOpen())
  }else{
    close();close();manageProfiles()
  }
}
function manageProgress(){
  const chapter=lesson.chapter.title,series=lesson.config.series?.title||'数学基础'
  const options=actions.map(([key,label])=>{
    const batch=targets(lessons,lesson,key),count=batch.length,n=batch.reduce((sum,l)=>sum+l.tasks.length,0)
    const scope=key==='unlockAll'?'全部系列':key.endsWith('Chapter')?chapter:series
    return '<label><input type="radio" name="progress-action" value="'+key+'"><span>'+label+
      '<small>'+esc(scope)+' · '+count+' 关 · '+n+' 个任务</small></span></label>'
  }).join('')
  const d=dialog('关卡解锁','<div class="progress-options">'+options+'</div>'+
    '<p class="sub">解锁仅开放全部所选任务，当前方案保持不变。通关会逐任务填入参考答案并标记通过，原有方案保留。</p>'+
    '<p class="form-error" role="alert"></p>'+actionBar(textBtn('close','取消'),textBtn('apply-progress','确认','code','btn dev-control','disabled')),'bottom-sheet')
  d.addEventListener('change',e=>{
    const button=d.querySelector('[data-do=apply-progress]')
    button.disabled=false
    const label=e.target.value.startsWith('finish')?'确认通关':'确认解锁'
    button.querySelector('span').textContent=label
    button.title=label
    button.setAttribute('aria-label',label)
  })
}
function confirmProgress(){
  const d=topDialog(),choice=d.querySelector('input:checked')?.value
  if(!choice)return
  const full=!!document.querySelector('dialog.atlas[open]')
  try{
    const count=applyProgress(data,lessons,lesson,choice)
    if(choice.startsWith('finish'))go(at,true)
    else{closeAll();save();render(true)}
    showMap(full)
    const note=document.createElement('p')
    note.className='progress-note'
    note.setAttribute('role','status')
    note.textContent=(choice.startsWith('finish')?'已填入参考答案并通关 ':'已解锁 ')+count+' 关'
    topDialog().querySelector('section').prepend(note)
    topDialog().querySelector('section').scrollTop=0
  }catch(e){d.querySelector('.form-error').textContent=e.message}
}
function locked(i){
  const previous=lessons[i].ancestors.find(j=>!data.done.includes(j))??i-1
  dialog('关卡尚未解锁','<p>进入「'+esc(lessons[i].name)+'」之前，先通过 '+number(previous)+'「'+esc(lessons[previous].name)+'」。</p>'+
    actionBar(textBtn('close','返回'),primary('continue','继续挑战')))
}
function settings(){
  const audio=soundSettings.read()
  dialog('设置','<div class="quick-tools">'+(lesson.hints.length?textBtn('hint','提示','hint'):'')+textBtn('book','百科','book')+textBtn('guide','操作指南','guide')+textBtn('fullmap','完整地图','map')+'</div><h3>主题</h3><div class="play-themes">'+['cartoon','paper','night'].map((id,i)=>
    btn('theme:'+id,['卡通','简约','夜间'][i],null,'','aria-pressed="'+(data.theme===id)+'"','<i class="theme-swatch swatch-'+id+'"></i>'+['卡通','简约','夜间'][i])).join('')+
    '</div><h3>公式字体</h3><div class="play-themes math-fonts">'+['qed','mono'].map((id,i)=>
      btn('math-font:'+id,i?'原版等宽':'QED Math',null,'','aria-pressed="'+((data.mathFont||'qed')===id)+'"','<b aria-hidden="true">∀ x : A₂, P x → Q</b>'+(i?'原版等宽':'QED Math'))).join('')+
    '</div><h3>音效</h3><div class="volume">'+btn('restoreSound','音效',audible(audio)?'sound':'mute','volume-btn','data-silent')+
    '<input aria-label="音量" id="volume" type="range" min="0" max="100" value="'+audio.volume+'"><output id="vol">'+audio.volume+'%</output></div>'+
    '<div class="settings-links">'+developerLinks()+textBtn('profiles','游玩档案','file')+textBtn('about','关于证明完毕','info')+'</div>'+logButton()+'<p class="sub">当前档案 · '+esc(archive.profiles.find(p=>p.id===profileId).name)+'，自动保存在此浏览器。</p>')
}
function introduction(){
  dialog('操作指南','<div class="guide-list">'+[
    ['wire','接线','先点一个圆形端口，再点另一端。也可以直接拖线。一个输出能接多处。点已连接的输入端可断开这一支。'],
    ['arrange','整理画布','画布上有两个或更多元件时，点工具栏的分层图标，按现有接线整理元件。手机从上往下读，桌面从左往右读。整理可以撤销。选中元件时，与它相接的线会加亮。'],
    ['wire','接线','接线从元件上方经过，端口始终显示在接线上方。'],
    ['tray','取用元件','托盘展示本关推荐元件。点「＋」查看本关和前置关卡已引入的元件。特殊限制会写在任务里。长按托盘或全部元件中的元件可查看详情，点其他元件切换，点灰色背景退出。长按画布上的元件也可查看详情。'],
    ['fit','移动画布','可以直接拖动元件，也可以选中元件，点「移动」再点空白处放置。未开启移动时，点空白处取消选中。拖动空白处平移，用双指或电脑滚轮缩放。紧凑视图下，双指捏合可缩回最小比例。'+(phone?'用底部按钮切换浮窗，再点一次收起。':'左侧栏显示任务和已解锁的类型检查。拖动底部托盘的顶部把手可以移动托盘，双击把手归位。')],
    ['scroll','查看前言',(phone?'点任务旁的卷轴':'点右上角的「前言」')+'重读概念和例子。需要解题线索时，点灯泡查看提示。在设置中打开百科，可以按系列和章节浏览，也可以搜索词条或公式。'],
    ['code','查看证明','点 Lean 查看当前接线的推导步骤和表达式。问号表示缺少输入或类型仍待确定。'],
    ...(lesson.known.includes('subst')?[['replace','等量代换','先给出等式和原证明。同一个项出现多次时，可以选中元件，点“替换位置”指定一处或多处。默认由接线推断。']]:[]),
    ...(lesson.features.backward?[['wire','从目标出发','连接目标和元件的输出端，空端口会显示待补的项及其类型。在'+(phone?'类型速查':'类型检查')+'中点「待证」可以逐项查看局部条件并定位到对应端口。']]:[]),
    ...(lesson.features.abstraction&&!lesson.features.scope?[['tray','函数抽象','把函数抽象接到需要函数的端口。与抽象元件同色的卡片代表函数的输入。']]:[]),
    ...(lesson.features.scope?[['tray','局部作用域','抽象元件与它生成的局部变量使用同色实线框。依赖局部变量的元件用同色虚线框，同时依赖多个变量时，边框上的颜色交替出现。局部变量只能用于对应抽象的函数体。删除抽象时，与局部变量有关的接线也会移除。']]:[]),
    ['flag','提交验证','点旗子验证当前任务。点任务左侧的圆形编号切换已解锁的任务。通过后，点 ✓ 重看通关小结。完成本关全部任务后解锁下一关。'],
    ['book','我的证明','在「我的方案」或「全部元件」中打开。可以检索自己的通关证明，把内部结构放入后续关卡。再次接入当前题目的条件和目标即可重新检查。'],
    ['slots','保存方案','点方案名展开下拉栏，可切换、重命名、另存和导入导出。方案按关卡和任务分别保存，另存为会复制当前接线。'],
    ['code','键盘操作','Tab 选择端口，回车或空格确认。方向键移动聚焦的元件。Ctrl / ⌘ + Z 撤销，加 Shift 重做。Ctrl / ⌘ + 回车提交。Esc 取消。']
  ].map(([i,h,s])=>'<article>'+icon(i,23)+'<div><b>'+h+'</b><p>'+s+'</p></div></article>').join('')+'</div>','reading')
}
function illustration(figure){
  if(!figure)return ''
  const tiles=figure.items.map(({icon:key,label,description},i)=>{
    const art=Object.hasOwn(parts,key)?partArt(parts[key]):picture(key)
    const link=i?'<em>'+esc(figure.links[i-1])+'</em>':''
    return link+'<div>'+art+'<strong>'+esc(label)+'</strong><small>'+esc(description)+'</small></div>'
  })
  return '<figure class="preface-figure"><div>'+tiles.join('')+'</div><figcaption>'+esc(figure.caption)+'</figcaption></figure>'
}
function preface(){
  const pages=lesson.config.introPages||[]
  const d=dialog(number(at)+' '+esc(lesson.name)+(lessons[at].tasks.length>1?' · '+taskLabel():''),'','reading preface bottom-sheet')
  const section=d.querySelector('section')
  section.innerHTML='<div class="intro-body" tabindex="0" aria-live="polite"></div><footer class="intro-nav"></footer>'
  const body=section.firstChild,nav=section.lastChild
  let index=0
  function show(i,focus=false){
    index=clamp(i,0,pages.length)
    const page=pages[index]
    if(page){
      const image=Object.hasOwn(parts,page.icon)?partArt(parts[page.icon]):picture(page.icon)
      body.innerHTML='<h3>'+esc(page.title)+'</h3><figure class="intro-example"><div>'+image+code(page.formula.replace(/([∀∃]) /g,'$1\u00a0'))+'</div><figcaption>'+esc(page.caption)+'</figcaption></figure><p>'+esc(page.body)+'</p>'
    }else{
      const heading=lesson.config.introHeading
      body.innerHTML=(heading?'<h3>'+esc(heading)+'</h3>':'')+
        illustration(lesson.config.introFigure)+'<p>'+esc(lesson.text).replace(/`([^`]+)`/g,'<b>$1</b>')+'</p>'
    }
    nav.innerHTML=textBtn('book','百科','book','btn aux')+
      (pages.length?'<span class="page-count" aria-label="第 '+(index+1)+' 页，共 '+(pages.length+1)+' 页">'+(index+1)+' / '+(pages.length+1)+'</span>':'')+
      (index?textBtn('intro-back','上一页'):'')+
      (page?primary('intro-next','下一页'):primary('close','开始拼装'))
    body.scrollTop=0
    if(focus)body.focus({preventScroll:true})
  }
  nav.addEventListener('click',e=>{
    const action=e.target.closest('button')?.dataset.do
    if(action==='intro-back'||action==='intro-next'){
      e.stopPropagation()
      show(index+(action==='intro-back'?-1:1),true)
    }
  })
  d.addEventListener('keydown',e=>{
    if(e.key==='ArrowRight'||e.key==='ArrowLeft'){
      e.preventDefault();show(index+(e.key==='ArrowRight'?1:-1),true)
    }
  })
  show(0)
}
function book(){
  const d=dialog('百科','<div class="book-search">'+icon('search')+
    '<input type="search" placeholder="搜索词条、公式或释义" aria-label="搜索百科" autocomplete="off" spellcheck="false">'+
    btn('clear-search','清空搜索','close','','hidden')+'</div>'+
    '<div class="book-count" role="status"></div><div class="gloss" tabindex="0"></div>','reading library')
  const input=d.querySelector('input'),clear=d.querySelector('[data-do=clear-search]')
  const list=d.querySelector('.gloss'),status=d.querySelector('.book-count')
  function renderGlossary(){
    const {groups,total,searching}=findEntries(lessons,input.value)
    clear.hidden=!input.value
    status.textContent=searching?'找到 '+total+' 个词条':''
    if(!total){
      list.innerHTML='<p class="book-empty">没有匹配的词条。试试「合取」或「Eq」。</p>'
      return
    }
    list.innerHTML=groups.map(series=>'<details class="book-series" open><summary>'+icon('book',20)+
      '<span>系列 '+String(series.id).padStart(2,'0')+'</span><strong>'+esc(series.title)+'</strong>'+icon('down',17)+'</summary>'+
      series.chapters.map(chapter=>{
        const here=chapter.entries.includes(lesson)
        return '<details class="book-chapter" '+(here||searching?'open':'')+'><summary><span>第 '+esc(chapter.id)+' 章</span><strong>'+
          esc(chapter.title)+'</strong><small>'+chapter.entries.length+' 条</small>'+icon('down',17)+'</summary>'+
          chapter.entries.map(l=>{
            const {title,formula,definition}=l.config.encyclopedia
            const active=lesson.id===l.id
            return '<details class="book-entry" '+((searching?total<=4:active)?'open':'')+'><summary>'+
              '<span>'+esc(l.number)+'</span><strong>'+esc(title)+'</strong>'+(active?'<small>本关</small>':'')+icon('down',16)+
              '</summary>'+code(formula)+'<p>'+esc(definition)+'</p></details>'
          }).join('')+'</details>'
      }).join('')+'</details>').join('')+
      '<p class="sub">延伸阅读　<a href="https://lean-lang.org/theorem_proving_in_lean4/" target="_blank" rel="noopener">Theorem Proving in Lean 4</a></p>'
    list.scrollTop=0
    if(!searching)list.querySelector('.book-entry[open]')?.scrollIntoView({block:'nearest'})
  }
  input.addEventListener('input',renderGlossary)
  clear.addEventListener('click',()=>{input.value='';renderGlossary();input.focus()})
  renderGlossary()
}
function hint(){
  dialog('提示','<ol>'+lesson.hints.slice(0,tipCount).map(h=>'<li><div>'+esc(h.replace('所有案例共用一套接线。',''))+'</div></li>').join('')+'</ol>'+
    actionBar(textBtn('book','查看百科','book','btn aux'),tipCount<lesson.hints.length?primary('more','下一条提示'):primary('close','继续拼装')),'play-hints')
}
function partPicker(tray=false){
  const d=document.createElement('dialog')
  d.className='play-dialog picker'+(tray?' tray-browser':'')
  d.setAttribute('aria-label',tray?'元件托盘详情':'全部元件')
  d.innerHTML='<div class="picker-main wb-toolbar"></div><div class="part-sheet" hidden aria-live="polite"></div>'
  d.addEventListener('click',e=>{
    if(e.target===d&&performance.now()>=ignoreClick)d.close()
  })
  d.addEventListener('close',()=>d.remove(),{once:true})
  $('level').append(d)
  return d
}
function catalog(compact=false){
  const d=partPicker()
  d.querySelector('.picker-main').innerHTML='<header><h2>全部元件</h2>'+
    btn('notebook','我的证明','book','proof-open')+btn('view-mode','切换显示方式',null,'view-mode')+btn('close','关闭','close','dialog-back')+'</header>'+
    '<p class="picker-tip"></p><div class="part-grid"></div>'
  drawCatalog(d,compact)
  d.showModal()
}
function drawCatalog(d,compact){
  const grid=d.querySelector('.part-grid'),toggle=d.querySelector('.view-mode')
  d.classList.toggle('compact',compact)
  const label=compact?'画布视图':'简略视图'
  toggle.innerHTML=icon(compact?'grid':'tray',18)+label
  toggle.title=label
  toggle.setAttribute('aria-label',label)
  grid.classList.toggle('assembly-tray-scroll',compact)
  grid.innerHTML=available().map(({kind,reason})=>{
    const def=component(kind,task)
    const content=compact?trayFace(def):gateFace(def,def[0],null,'?')
    const item=btn('browse:'+kind,def[0],null,compact?'tray-item':'node is-part',
      'data-choice="'+kind+'" data-assembly-part="'+(compact?'tray':'gate')+'"'+(reason?' aria-description="'+esc(reason)+'"':''),content)
    return '<div class="sample">'+item+(reason?'<small>'+esc(reason)+'</small>':'')+'</div>'
  }).join('')
  d.querySelector('.picker-tip').innerHTML='点击放置，长按查看详情。'+restriction()
  if(d.currentKind)inspectPart(d,d.currentKind)
}
function origin(kind,limit=at){
  const k=kind.replace(/^bind\d+$/,'bind')
  const i=lessons.findIndex((l,j)=>j<=limit&&(l.rewards.includes(k)||l.unlock.includes(k)))
  if(i<0)return ''
  const level=lessons[i],derived=level.rewards.includes(k)
  const category=['leChain','leAnti','strong','predNat'].includes(k)?'算术规则':k==='em'?'经典原则':k==='dne'?'已证定理 · 依赖排中律':derived?'已证定理':['bind','app'].includes(k)?'语言规则':['split','subst','either','unpack','absurd','choose','recur','induction'].includes(k)?'消去规则':'构造器'
  const source=level.number+' '+esc(level.name)
  if(!derived)return '<div class="origin">'+category+' · '+source+'</div>'
  if(!data.done.includes(i))return '<div class="origin">开发者预览 · 待证明于 '+source+'</div>'
  const t=playableTask(level.tasks[level.rewards.indexOf(k)]||level.tasks[0],data.done)
  const key=taskKey(level,t)
  const c=t.cases[0]
  const saved=data.proofs?.[key]||data.sets[key]?.saves.find(s=>validate(s.board,t)&&assess(s.board,c).pass)?.board
  const b=saved&&validate(saved,t)&&assess(saved,c).pass?saved:t.config.referenceAnswer
  const result=assess(b,c),names=componentLabels(b.nodes,c)
  const steps=[],used=new Set(),visited=new Set()
  function follow(id){
    if(!id||visited.has(id))return
    visited.add(id)
    const n=b.nodes.find(x=>x.id===id)
    if(!n)return
    const inputs=component(n.kind,c)[3].map((_,a)=>b.links[id+'.'+a])
    inputs.forEach(follow)
    const label=x=>esc(names.get(x)||result.values[x]?.term||'')
    steps.push('<li>'+inputs.map(label).join('、')+' → <b>'+label(id)+'</b> · '+code(result.values[id].type)+'</li>')
    used.add(n.kind.replace(/^bind\d+$/,'bind'))
  }
  c.goals.forEach((_,j)=>follow(b.links['t'+j+'.0']))
  return '<details class="origin"><summary>'+category+' · '+source+'</summary>'+
    '<small>'+(b===saved?'通关线路':'参考线路')+'</small><ol>'+steps.join('')+'</ol>'+code(result.code)+
    [...used].map(u=>'<div class="dependency"><strong>'+esc(parts[u][0])+'</strong>'+origin(u,i-1)+'</div>').join('')+'</details>'
}
const partDescription=def=>def[4].replace('紫色卡片','与抽象元件同色的卡片')
function inspectPart(d,k){
  const def=component(k,task),reason=available().find(x=>x.kind===k)?.reason
  d.currentKind=k
  const panel=d.querySelector('.part-sheet')
  panel.hidden=false
  panel.innerHTML='<header>'+partArt(def)+'<h2>'+esc(def[0])+'</h2>'+btn('close','关闭详情','close','dialog-back')+
    '</header><div class="part-copy">'+code(def[5])+'<p>'+esc(partDescription(def))+'</p>'+
    origin(k)+(reason?'<p class="part-reason">'+esc(reason)+'</p>':'')+'</div>'
  panel.scrollTop=0
  const tip=d.querySelector('.picker-tip')
  if(tip)tip.innerHTML='点击其他元件切换详情。'+restriction()
  for(const el of all('[data-choice]',d))el.setAttribute('aria-pressed',String(el.dataset.choice===k))
  if(d.open)revealPart(d)
}
function revealPart(d){
  const item=d.querySelector('[aria-pressed=true][data-choice]')
  if(!item)return
  const view=d.querySelector('.part-grid,.palette'),box=view.getBoundingClientRect(),rect=item.getBoundingClientRect()
  if(rect.top<box.top+14)view.scrollTop+=rect.top-box.top-16
  else if(rect.bottom>box.bottom-14)view.scrollTop+=rect.bottom-box.bottom+16
  if(rect.left<box.left+4)view.scrollLeft+=rect.left-box.left-6
  else if(rect.right>box.right-4)view.scrollLeft+=rect.right-box.right+6
}
function inspectTray(k){
  const d=partPicker(true)
  const source=$('shelf').querySelector('.palette'),row=source.cloneNode(true)
  row.removeAttribute('id')
  for(const el of all('[data-piece]',row)){
    el.dataset.choice=el.dataset.piece
    el.dataset.do='browse:'+el.dataset.piece
    delete el.dataset.piece
  }
  d.querySelector('.picker-main').append(row)
  inspectPart(d,k)
  d.showModal()
  row.scrollLeft=source.scrollLeft
  revealPart(d)
}
function browsePart(el,k){
  const d=el.closest('.picker')
  if(d.currentKind||!canPlace(k))inspectPart(d,k)
  else{d.close();add(k)}
}
function choosePositions(){
  const id=sel,sites=report.values[id].sites
  const chosen=new Set(sites?.selected?.filter(i=>i<sites.count)||[])
  const tokens=sites?.template.split(/§(\d+)§/)||[]
  const d=dialog('替换位置',sites?'<p>点选要把 '+code(sites.from)+' 换成 '+code(sites.to)+' 的位置，可多选。</p>'+
    '<div class="replace-line">'+tokens.map((v,i)=>i%2?'<button class="btn" data-occurrence="'+v+'" aria-label="第 '+(+v+1)+' 处 '+esc(sites.from)+'">'+esc(sites.from)+'</button>':esc(v)).join('')+'</div>'+
    '<p class="replacement">代换后 <output aria-live="polite"></output></p>':'<p>请先接好等式和原证明，或恢复自动推断。</p>','bottom-sheet')
  const body=d.querySelector('section')
  body.insertAdjacentHTML('beforeend','<div class="dialog-actions"><button class="btn" data-auto>自动推断</button><button class="btn is-primary" data-accept>应用</button></div>')
  const ok=body.querySelector('[data-accept]')
  function update(){
    ok.disabled=!chosen.size
    if(!sites)return
    for(const el of body.querySelectorAll('[data-occurrence]'))el.setAttribute('aria-pressed',String(chosen.has(+el.dataset.occurrence)))
    body.querySelector('output').textContent=tokens.map((v,i)=>i%2?(chosen.has(+v)?sites.to:sites.from):v).join('')
  }
  function commit(auto){
    const next=structuredClone(board),node=next.nodes.find(n=>n.id===id)
    if(auto)delete node.positions
    else node.positions=[...chosen].sort((a,b)=>a-b)
    d.close();edit(next,false,id)
  }
  body.querySelector('[data-auto]').onclick=()=>commit(true)
  ok.onclick=()=>commit(false)
  for(const el of body.querySelectorAll('[data-occurrence]'))el.onclick=()=>{
    const i=+el.dataset.occurrence
    if(!chosen.delete(i))chosen.add(i)
    update()
  }
  update()
}
function detail(k){
  const d=component(k,task),v=report.values[sel]
  const local=report.locals[localId(sel)]
  const reading=local?.role==='assumption'?'暂时假设 '+local.type+' 成立。在这条假设下得到结论，就能证明对应的条件句。':
    local?.role==='arbitrary'?'任取一个 '+local.type+' 类型的对象。论证必须适用于这个类型的每一个对象。':
    v.rule==='应用条件'?'前提成立时，可以使用条件句得到结论。这与函数应用共用一个元件。':
    v.rule==='代入特例'?'把一个具体对象代入已知的全称命题，得到关于它的结论。':d[4]
  const premises=lesson.features.named?d[3].map((_,i)=>{
    const p=report.ports[sel+'.'+i]
    return '<p>'+(p.filled?'已有':'待满足')+' '+code(lesson.features.backward?p.name+' : '+p.type:p.type)+'</p>'
  }).join(''):''
  dialog(esc(labels.get(sel)),'<div class="form-part">'+partArt(d)+code(d[5])+'</div><p>'+esc(reading)+'</p>'+
    origin(k)+premises+(v&&!v.msg?'<pre>'+esc(v.term+' : '+v.type)+'</pre>':'')+actionBar(primary('close','知道了')),'part-detail'+(phone?' bottom-sheet':''))
}
function notebook(){
  const list=entries(data,lessons,at)
  const d=dialog('我的证明','<p class="sub">本档案中亲自通过的证明可以在后续关卡复用。放入时保留内部接线，输入、目标和代换位置由新题决定。</p>'+
    '<input type="search" aria-label="搜索我的证明" placeholder="搜关卡、结论或元件"><div class="proof-list"></div>','reading notebook')
  d.proofEntries=list
  const input=d.querySelector('input'),root=d.querySelector('.proof-list')
  function drawList(){
    const query=input.value.trim().toLowerCase()
    root.innerHTML=list.map((e,i)=>{
      const {level:l,t,shape,check}=e,c=t.cases[0]
      const name=l.number+'　'+l.name+(l.tasks.length>1?' · 任务 '+(e.i+1):'')
      const rules=[...new Set(shape.nodes.map(n=>parts[n.kind]?.[0]||'函数抽象'))]
      if(![name,e.name,...rules,...c.goals].join(' ').toLowerCase().includes(query))return ''
      const {reason}=insertSketch(board,lesson,e,at)
      return '<details class="origin"><summary>'+esc(name)+'<code>'+esc(c.goals.join('，'))+'</code></summary>'+
        '<p>'+esc(e.name)+' · '+shape.nodes.length+' 个元件</p><p>'+esc(rules.join(' · '))+'</p>'+
        actionBar(reason?'<small>'+esc(reason)+'</small>':primary('reuse:'+i,'放入工作台','tray'))+
        '<details><summary>展开原证明</summary><pre>'+esc(formatLean(check.code))+'</pre></details></details>'
    }).join('')||'<p class="sub">'+(list.length?'没有匹配的证明。':'完成一次包含元件的证明后，就能在这里找到它。')+'</p>'
  }
  input.addEventListener('input',drawList);drawList()
}
function closeSlots(focus=false){
  const menu=$('slot-menu')
  if(!menu||menu.hidden)return
  menu.hidden=true
  const trigger=menu.previousElementSibling
  trigger.setAttribute('aria-expanded','false')
  if(focus)trigger.focus({preventScroll:true})
}
function slots(trigger){
  const menu=$('slot-menu')
  if(!menu.hidden)return closeSlots(true)
  menu.innerHTML='<div class="slot-list">'+group.saves.map((s,i)=>
    textBtn('slot:'+i,s.name,i===group.index?'check':'file','slot-choice','aria-pressed="'+(i===group.index)+'"')).join('')+'</div>'+
    '<div class="slot-actions">'+textBtn('duplicate','另存为','copy')+textBtn('rename','重命名','edit')+
    textBtn('import','导入电路','file')+textBtn('export','导出电路','save')+'</div>'+
    textBtn('notebook','我的证明','book')+configButton()
  menu.hidden=false
  trigger.setAttribute('aria-expanded','true')
  const bounds=menu.getBoundingClientRect()
  menu.style.maxHeight=innerHeight-bounds.top-14+'px'
  menu.scrollTop=0
  const selected=menu.querySelector('[aria-pressed=true]')
  selected.scrollIntoView({block:'nearest'})
}
document.addEventListener('focusin',e=>{
  if(!e.target.closest('.board-corner'))closeSlots()
})
function naming(dup){
  const d=dialog(dup?'另存为':'重命名','<label>方案名称<input id="name" maxlength="20" value="'+esc(dup?'方案 '+(group.saves.length+1):slot().name)+'"></label><p class="form-error"></p>'+actionBar(textBtn('close','取消'),primary(dup?'savecopy':'savename','保存')))
  d.querySelector('input').select()
}
function exportConfig(){
  if(!data.developer)return
  const src=JSON.stringify(lessons[at].config,null,2)+'\n'
  const filename=lesson.id+'.json'
  dialog('导出本关配置','<h3>'+number(at)+'　'+esc(lesson.name)+'</h3><p>包含本关全部任务的题面、案例、元件规则、初始接线、参考答案、提示和通关结语。个人方案与进度另行保存。</p>'+
    '<a class="all-configs btn dev-control" href="./proof-levels-v2.zip" download>'+icon('code',17)+'下载全部关卡配置（含参考答案）</a>'+
    textBtn('get-proof','导出当前任务证明图','save','btn dev-control')+
    '<p class="sub">证明图 JSON 包含当前接线在所有案例中的推断结果，保留未完成的输入。仅供开发检查，不包含个人档案。</p>'+
    '<pre class="config-preview" tabindex="0">'+esc(src)+'</pre>'+
    actionBar(textBtn('copy','复制 JSON','copy','btn dev-control'),textBtn('get-config','下载 '+filename,'save','btn dev-control')),'reading')
}
function downloadJSON(contents,filename){
  const u=URL.createObjectURL(new Blob([contents],{type:'application/json;charset=utf-8'}))
  const a=document.createElement('a')
  a.href=u;a.download=filename;document.body.append(a);a.click();a.remove()
  setTimeout(()=>URL.revokeObjectURL(u),5000)
}
function transfer(out){
  dialog(out?'导出电路':'导入电路','<p>'+(out?'可复制接线文本，或下载为 JSON 文件。':'粘贴或选取当前任务的接线文件。导入后将新建方案。')+'</p>'+
    (out?'':'<input type="file" id="upload" accept=".json,application/json">')+
    '<textarea id="transfer" spellcheck="false" aria-label="电路文本" '+(out?'readonly':'')+'>'+(out?esc(JSON.stringify({version:1,level:lesson.id,taskId:lesson.taskId,board})): '')+'</textarea><p class="form-error"></p>'+
    actionBar(...(out?[textBtn('copy','复制','copy'),primary('download','下载文件')]:[textBtn('close','取消'),primary('load','导入')])))
}
function addSlot(name,b){
  delete group.returnIndex
  group.index=group.saves.push({name,board:b})-1
  go(at,true)
}
async function copyText(){
  const el=topDialog().querySelector('pre,textarea'),v=el.value||el.textContent
  try{await navigator.clipboard.writeText(v)}
  catch{
    const area=document.createElement('textarea')
    area.value=v;topDialog().append(area);area.select()
    const ok=document.execCommand('copy')
    area.remove()
    if(!ok){el.focus();el.select?.();return}
  }
  topDialog()?.querySelector('[data-do="copy"] span')?.replaceChildren('已复制')
}
function action(act,el){
  const [cmd,k]=act.split(':'),i=+k
  if(cmd==='task'&&i===taskIndex)return
  if(busy&&!['submit','terms','highlightTerm'].includes(cmd)){stopRun();controls()}
  if(el.closest('#slot-menu'))closeSlots(true)
  if(el.closest('.quick-tools'))close()
  switch(cmd){
    case 'close':close();break
    case 'map':showMap();break
    case 'level':go(i);break
    case 'task':
      if(lessons[at].tasks[i]&&taskStatus(data,lessons[at],i,true)!=='locked')go(at,false,i)
      break
    case 'fullmap':closeAll();showMap(true);break
    case 'continue':{const next=nextMain(data,lessons);go(next<0?at:next);break}
    case 'prevTask':if(taskIndex)go(at,false,taskIndex-1);break
    case 'nextTask':if(canAdvance())go(at,false,taskIndex+1);break
    case 'unlock':if(data.developer)manageProgress();break
    case 'apply-progress':if(data.developer)confirmProgress();break
    case 'emblem':break
    case 'profiles':manageProfiles();break
    case 'newProfile':editProfile();break
    case 'renameProfile':editProfile(i);break
    case 'switchProfile':updateProfile('switch',i);break
    case 'saveProfile':updateProfile('rename',i,topDialog().querySelector('input').value);break
    case 'createProfile':updateProfile('create',null,topDialog().querySelector('input').value);break
    case 'deleteProfile':{
      const entry=archive.profiles.find(p=>p.id===i)
      if(entry&&i!==profileId)dialog('删除档案？','<p>「'+esc(entry.name)+'」的进度和全部拼装方案将永久删除，无法恢复。</p><p class="form-error" role="alert"></p>'+
        actionBar(textBtn('close','取消'),textBtn('removeProfile:'+i,'确认删除','','btn danger')),'bottom-sheet')
      break}
    case 'removeProfile':updateProfile('delete',i);break
    case 'settings':settings();break
    case 'preface':preface();break
    case 'guide':introduction();break
    case 'about':showAbout();break
    case 'changelog':showChangelog();break
    case 'restoreSound':restoreAudio();break
    case 'sound':toggleAudio();break
    case 'math-font':
      data.mathFont=k
      document.documentElement.dataset.mathFont=k
      all('.math-fonts button').forEach(b=>b.setAttribute('aria-pressed',b===el))
      save();renderBoard();break
    case 'theme':data.theme=k;document.documentElement.dataset.theme=k;save();all('.play-themes:not(.math-fonts) button').forEach(b=>b.setAttribute('aria-pressed',b===el));renderBoard();break
    case 'book':book();break
    case 'hint':hint();break
    case 'more':close();tipCount++;hint();break
    case 'terms':
      phoneTermsOpen=!phoneTermsOpen
      termFocus=''
      paintTerms()
      el.setAttribute('aria-pressed',phoneTermsOpen)
      el.setAttribute('aria-expanded',phoneTermsOpen)
      break
    case 'highlightTerm':{
      const r=terms.rows[i],key=JSON.stringify([r.term,r.type])
      termFocus=termFocus===key?'':key
      highlightTerms()
      break
    }
    case 'tray':
      trayOpen=!trayOpen
      $('shelf').classList.toggle('open',trayOpen);controls()
      break
    case 'fold':closed=!closed;mission();controls();break
    case 'lean':viewLean();break
    case 'copy':copyText();break
    case 'summary':summary();break
    case 'submit':submit();break
    case 'confirm-restart':
      dialog('恢复开局？','<p>当前方案的元件、位置和连线将恢复到本关的初始状态。恢复后可以撤销。</p>'+
        actionBar(textBtn('close','取消'),primary('restart','恢复开局')))
      break
    case 'restart':close();edit(starter(lesson),true);break
    case 'undo':history(true);break
    case 'redo':history(false);break
    case 'arrange':arrange();break
    case 'fit':fit(true);break
    case 'minus':case 'plus':zoom(cmd==='minus'?.85:1/.85);break
    case 'add':add(k);break
    case 'obligations':showObligations();break
    case 'find-hole':{
      const hole=obligations(report)[i]
      if(!hole)return
      close();port=hole.port;sel=moveTarget=null
      if(phone){phoneTermsOpen=false;paintTerms();controls()}
      locateNode(nodeOf(port))
      break
    }
    case 'notebook':notebook();break
    case 'reuse':{
      const e=topDialog()?.proofEntries?.[i]
      if(!e)return
      const {next,reason,focus}=insertSketch(board,lesson,e,at)
      if(reason||unavailable(next))return toast(reason||'本关未解锁相应元件')
      closeAll();spot=null;edit(next,true,focus);locateNode(focus);cue('place')
      toast('已放入 '+e.shape.nodes.length+' 个元件，原题的输入和目标已断开。')
      break
    }
    case 'parts':if(el.closest('.picker'))close();catalog();break
    case 'view-mode':{const d=el.closest('.picker');drawCatalog(d,!d.classList.contains('compact'));break}
    case 'browse':browsePart(el,k);break
    case 'inspect':moveTarget=null;refresh();detail(board.nodes.find(n=>n.id===sel).kind);break
    case 'positions':choosePositions();break
    case 'move':
      moveTarget=moveTarget?null:sel
      refresh()
      $('announcement').textContent=moveTarget?'点击画布放置元件':'已退出移动模式'
      if(el.matches(':focus-visible'))$('selection').querySelector('[data-do=move]').focus()
      break
    case 'remove':remove(sel);break
    case 'ports':{
      const list=all('.port',$('ports')).filter(e=>isIn(port)!==isIn(e.dataset.port)&&nodeOf(port)!==nodeOf(e.dataset.port))
      dialog('选择另一端','<div class="stack">'+list.map(e=>textBtn('join:'+e.dataset.port,e.getAttribute('aria-label'),'wire')).join('')+'</div>');break}
    case 'join':close();pick(k);break
    case 'slots':slots(el);break
    case 'slot':
      if(i!==group.index){group.index=i;delete group.returnIndex;go(at,true)}
      $('tools').querySelector('.slots-toggle').focus({preventScroll:true})
      break
    case 'duplicate':case 'rename':naming(cmd==='duplicate');break
    case 'savecopy':case 'savename':{
      const name=$('name').value.trim()
      if(!name||group.saves.some((s,i)=>s.name===name&&(cmd==='savecopy'||i!==group.index)))return topDialog().querySelector('.form-error').textContent='请填写未使用的名称。'
      if(cmd==='savecopy')addSlot(name,structuredClone(board))
      else{slot().name=name;save();closeAll();tools()}
      break}
    case 'export':case 'import':transfer(cmd==='export');break
    case 'lean-report':showVerification();break
    case 'curriculum':showCurriculum();break
    case 'config':exportConfig();break
    case 'get-proof':
      if(data.developer)downloadJSON(JSON.stringify(proofPackage(lessons,lesson,board),null,2)+'\n',lesson.id+'-'+lesson.taskId+'.proof.json')
      break
    case 'get-config':if(data.developer)downloadJSON(JSON.stringify(lessons[at].config,null,2)+'\n',lesson.id+'.json');break
    case 'download':downloadJSON($('transfer').value,'QED-'+number(at)+'.json');break
    case 'load':{
      try{
        if($('transfer').value.length>80000)throw Error()
        const obj=JSON.parse($('transfer').value)
        obj.board=migrateCircuit(obj.board,lesson)
        if(obj.version!==1||obj.level!==lesson.id||(obj.taskId??'1')!==lesson.taskId||!validate(obj.board,lesson))throw Error()
        if(unavailable(obj.board)){topDialog().querySelector('.form-error').textContent='方案含有尚未解锁的元件。';return}
        const {nodes,links,pos,uid}=obj.board
        addSlot('导入方案 '+(group.saves.length+1),{nodes:nodes.map(({id,kind,positions})=>positions?{id,kind,positions}:{id,kind}),links,pos,uid})
      }catch{topDialog().querySelector('.form-error').textContent='文件无效。请使用本关导出的完整电路文本。'}
      break}
  }
}

const localXY=(x,y)=>{
  const r=$('board').getBoundingClientRect()
  return [(x-r.left-size.cx-camera.x)/camera.z,(y-r.top-size.cy-camera.y)/camera.z]
}
function zoom(factor,dx=0,dy=0){
  const z=clamp(camera.z*factor,minZoom,maxZoom())
  if(z===camera.z)return
  camera.x=dx+(camera.x-dx)*z/camera.z
  camera.y=dy+(camera.y-dy)*z/camera.z
  camera.z=z
  applyView()
}
function near(x,y){
  let best=phone?37:26,target
  for(const el of all('.port',$('ports'))){
    if(isIn(el.dataset.port)===isIn(port))continue
    const r=el.getBoundingClientRect(),d=Math.hypot(x-r.left-r.width/2,y-r.top-r.height/2)
    if(d<best){best=d;target=el.dataset.port}
  }
  return target
}
const points=new Map()
function pinchState(){
  const [[x,y],[u,v]]=points.values(),r=$('board').getBoundingClientRect()
  return {distance:Math.max(1,Math.hypot(x-u,y-v)),cx:(x+u)/2-r.left-size.cx,cy:(y+v)/2-r.top-size.cy}
}
// Outside the chapter fade mask, but inside the active modal when viewing the map.
const tooltip=document.createElement('span')
tooltip.className='icon-tooltip'
tooltip.setAttribute('role','tooltip')
let tipTarget,tipTimer
function tooltipTarget(target){
  const mark=target.closest?.('.task-marks [data-mark],.course-switch .brief-id')
  if(mark)return mark
  const button=target.closest?.('#game button[data-do][aria-label]:not([data-piece])')
  if(!button||button.closest('dialog'))return
  if(button.closest('.play-stops,.task-switcher')||!button.innerText.trim())return button
}
function hideTooltip(){
  clearTimeout(tipTimer)
  tooltip.remove()
  tipTarget=null
}
function showTooltip(el){
  hideTooltip()
  if(!el.isConnected||!el.getClientRects().length)return
  const button=el.closest('button')
  const name=button.getAttribute('aria-label')
  // The button keeps its accessible name without a second browser tooltip.
  button.removeAttribute('title')
  tipTarget=el
  const showTask=el.dataset.mark&&(el.parentElement.childElementCount>1||!el.classList.contains('done'))
  const detail=showTask?el.dataset.mark:button.dataset.objective
  tooltip.textContent=detail?name+' · '+detail:name
  const rect=el.getBoundingClientRect()
  const host=el.closest('dialog')||document.body
  host.append(tooltip)
  const w=tooltip.offsetWidth,h=tooltip.offsetHeight
  tooltip.style.left=clamp(rect.left+(rect.width-w)/2,8,innerWidth-w-8)+'px'
  tooltip.style.top=(rect.top>=h+20?rect.top-h-12:rect.bottom+12)+'px'
}
document.addEventListener('pointerover',e=>{
  if(e.pointerType!=='mouse'||e.buttons||gesture)return
  const el=tooltipTarget(e.target)
  if(!el||el.contains(e.relatedTarget))return
  hideTooltip()
  tipTarget=el
  tipTimer=setTimeout(()=>showTooltip(el),220)
})
document.addEventListener('pointerout',e=>{
  if(e.pointerType==='mouse'&&tipTarget?.contains(e.target)&&!tipTarget.contains(e.relatedTarget))hideTooltip()
})
document.addEventListener('focusin',e=>{
  const el=tooltipTarget(e.target)
  if(el&&el.matches(':focus-visible'))showTooltip(el)
})
document.addEventListener('focusout',e=>{if(e.target===tipTarget)hideTooltip()})
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'&&tipTarget){
    if(tooltip.isConnected){e.preventDefault();e.stopImmediatePropagation()}
    hideTooltip()
  }
})
for(const event of ['scroll','resize','blur','pointercancel','close'])window.addEventListener(event,hideTooltip,true)

// Waiting for a hold never captures the pointer, so a normal drag or scroll can win.
let hold
function clearHold(){
  clearTimeout(hold?.timer)
  hold=null
}
const holdSelector='#board .node.is-part,[data-piece],[data-choice]'
const partSelector='.node,[data-piece],[data-choice],#floating,#selection .choice,.part-detail,.part-copy code,h1,h2,h3,h4,h5,h6,summary,.course-switch,.objective b,.intro-target b,.maprow,.wb-strip-head b,[role=heading]'
for(const event of ['contextmenu','selectstart','dragstart']){
  document.addEventListener(event,e=>{
    const target=e.target.nodeType===Node.TEXT_NODE?e.target.parentElement:e.target
    if(target?.closest?.(partSelector)||event==='contextmenu'&&tooltipTarget(target))e.preventDefault()
  },true)
}
function openHeld(el){
  if(el.matches('#board .node.is-part')){
    sel=el.dataset.id
    port=null
    action('inspect',el)
    return
  }
  const picker=el.closest('.picker')
  if(picker)inspectPart(picker,el.dataset.choice)
  else inspectTray(el.dataset.piece)
}
document.addEventListener('pointerdown',e=>{
  clearHold()
  hideTooltip()
  if(!e.target.closest('.board-corner'))closeSlots()
  if(!e.isPrimary||e.button!==0||points.size)return
  const tip=e.pointerType!=='mouse'&&tooltipTarget(e.target)
  const el=tip||(e.target.closest('.port')?null:e.target.closest(holdSelector))
  if(!el)return
  hold={pointer:e.pointerId,x:e.clientX,y:e.clientY,timer:setTimeout(()=>{
    clearHold()
    if(!el.isConnected||gesture?.moved||(topDialog()&&topDialog()!==el.closest('dialog')))return
    if(!tip)stopDrag()
    ignoreClick=Infinity
    if(tip){showTooltip(el);return}
    openHeld(el)
  },460)}
},true)
document.addEventListener('pointermove',e=>{
  if(hold&&hold.pointer===e.pointerId&&Math.hypot(e.clientX-hold.x,e.clientY-hold.y)>=6)clearHold()
},true)
for(const type of ['pointerup','pointercancel'])window.addEventListener(type,clearHold,true)
window.addEventListener('pointerup',e=>{
  if(e.pointerType!=='mouse'&&tooltip.isConnected)tipTimer=setTimeout(hideTooltip,1600)
},true)
document.addEventListener('keydown',e=>{
  const el=e.target.closest('.port')?null:e.target.closest(holdSelector)
  if(el&&e.shiftKey&&e.key==='Enter'){
    e.stopImmediatePropagation()
    e.preventDefault()
    if(!e.repeat)openHeld(el)
  }
})

let ignoreClick=0
function stopDrag(){
  clearHold()
  if(gesture?.type==='tray'){
    $('shelf').classList.remove('dragging')
    positionTray(gesture.previous)
    alignSelection()
  }else if(gesture?.moved){
    ignoreClick=performance.now()+300
    if(gesture.type==='wire')port=null
    if(!$('screen-notice').open)renderBoard()
  }
  gesture=null;points.clear();$('shelf').classList.remove('drop');$('floating')?.remove()
}
document.addEventListener('pointerdown',e=>{
  ignoreClick=0
  if(topDialog()||e.button>0)return
  const t=e.target,card=t.closest('.node'),jack=t.closest('.port'),tray=t.closest('[data-piece]'),inside=t.closest('#board')
  if(gesture?.type==='tray')return
  const handle=t.closest('.tray-handle')
  if(handle){
    if(points.size)return
    const shelf=$('shelf')
    handle.setPointerCapture(e.pointerId)
    points.set(e.pointerId,[e.clientX,e.clientY])
    gesture={type:'tray',pointer:e.pointerId,x:e.clientX,y:e.clientY,previous:trayPosition,
      left:shelf.offsetLeft,top:shelf.offsetTop,target:handle}
    return
  }
  const type=jack?'wire':tray?'add':card?'move':inside&&!t.closest('button')?'pan':null
  if(!type)return
  const x=e.clientX,y=e.clientY
  points.set(e.pointerId,[x,y])
  if(points.size===2){
    gesture={type:'pinch',z:camera.z,...pinchState(),camera:{...camera},moved:true};port=null;renderBoard();return
  }
  if(points.size>2)return
  const id=card?.dataset.id
  gesture={type,x,y,id,camera:{...camera},loc:id?[parseFloat(card.style.left),parseFloat(card.style.top)]:null,jack:jack?.dataset.port,
    kind:tray?.dataset.piece,pointer:e.pointerId,target:t.closest('button,.node')||t}
})
document.addEventListener('pointermove',e=>{
  if(!gesture||!points.has(e.pointerId))return
  const g=gesture,x=e.clientX,y=e.clientY,dx=x-g.x,dy=y-g.y
  points.set(e.pointerId,[x,y])
  if(g.type==='pinch'){
    if(points.size===2){
      const p=pinchState(),z=clamp(g.z*p.distance/g.distance,minZoom,maxZoom())
      camera={x:p.cx+(g.camera.x-g.cx)*z/g.z,y:p.cy+(g.camera.y-g.cy)*z/g.z,z}
      applyView()
    }
    return
  }
  if(g.pointer!==e.pointerId||(!g.moved&&Math.hypot(dx,dy)<6))return
  if(g.type==='tray'){
    g.moved=true
    $('shelf').classList.add('dragging')
    positionTray({x:g.left+dx,y:g.top+dy})
    alignSelection()
    return
  }
  if(!g.moved){
    g.moved=true
    try{g.target.setPointerCapture(e.pointerId)}catch{}
    if(g.type==='wire'){port=g.jack;sel=null;refresh()}
    else if(g.type==='add'){
      const f=g.target.cloneNode(true)
      f.id='floating';f.style.pointerEvents='none';$('game').append(f)
    }
  }
  if(g.type==='pan'){
    camera.x=g.camera.x+dx;camera.y=g.camera.y+dy;applyView()
  }else if(g.type==='move'){
    const n=$('node-'+g.id)
    n.style.left=boundX(g.loc[0]+dx/camera.z,n.offsetWidth)+'px';n.style.top=boundY(g.loc[1]+dy/camera.z,n.offsetHeight)+'px'
    n.classList.add('moving')
    if(g.id.startsWith('p'))$('shelf').classList.toggle('drop',!!document.elementFromPoint(x,y)?.closest('#shelf'))
    draw()
  }else if(g.type==='add'){
    const margin=$('floating').offsetWidth/2+8
    const px=phone?clamp(x,margin,size.w-margin):x
    $('floating').style.cssText='pointer-events:none;left:'+px+'px;top:'+y+'px'
  }else if(g.type==='wire'){
    const k=near(x,y)
    draw(k?point(k):localXY(x,y),k)
  }
})
document.addEventListener('pointerup',e=>{
  const g=gesture
  if(!g||!points.has(e.pointerId))return
  if(g.type==='pinch'){stopDrag();return}
  points.delete(e.pointerId);gesture=null
  if(!g.moved)return
  ignoreClick=performance.now()+300
  if(g.type==='tray'){
    $('shelf').classList.remove('dragging')
    positionTray({x:g.left+e.clientX-g.x,y:g.top+e.clientY-g.y})
    alignSelection()
    return
  }
  const x=e.clientX,y=e.clientY,over=document.elementFromPoint(x,y)
  $('floating')?.remove();$('shelf').classList.remove('drop')
  if(g.type==='move'){
    if(!phone&&over?.closest('#sidebar'))return renderBoard()
    if(g.id.startsWith('p')&&over?.closest('#shelf'))return remove(g.id)
    const old=board
    board=structuredClone(old)
    setPosition(g.id,g.loc[0]+(x-g.x)/camera.z,g.loc[1]+(y-g.y)/camera.z)
    const next=board;board=old;edit(next,false,null,g.id)
  }else if(g.type==='wire'){
    const k=near(x,y)
    if(k)pick(k)
    else{port=null;refresh()}
  }else if(g.type==='add'&&!over?.closest('#shelf')&&over?.closest(phone?'.stage-pane, #mission':'.stage-pane'))add(g.kind,localXY(x,y))
})
document.addEventListener('pointercancel',stopDrag)
window.addEventListener('blur',stopDrag)
$('shelf').addEventListener('dblclick',e=>{
  if(e.target.closest('.tray-handle')){positionTray(null);alignSelection()}
})
document.addEventListener('click',e=>{
  if($('screen-notice').open||performance.now()<ignoreClick&&e.detail)return
  const t=e.target,el=t.closest('[data-do]'),jack=t.closest('.port'),card=t.closest('.node')
  if(el){action(el.dataset.do,el);return}
  if(topDialog())return
  if(jack){pick(jack.dataset.port);return}
  if(moveTarget&&sel===moveTarget&&t.closest('#board')){
    const id=sel,old=board
    board=structuredClone(old)
    setPosition(id,...localXY(e.clientX,e.clientY))
    const next=board;board=old;edit(next,false,null,id)
    return
  }
  if(card){
    const id=card.dataset.id
    if(!id.startsWith('p')){pick(id+(id[0]==='t'?'.0':''));return}
    if(sel===id)return
    port=null;sel=id;refresh()
  }else if(t.closest('#board')){port=sel=null;refresh()}
})
$('board').addEventListener('wheel',e=>{
  e.preventDefault()
  const r=$('board').getBoundingClientRect()
  if(phone&&!e.ctrlKey){camera.y-=e.deltaY;applyView();return}
  zoom(Math.exp(-clamp(e.deltaY,-180,180)*.0016),e.clientX-r.left-size.cx,e.clientY-r.top-size.cy)
},{passive:false})
$('board').addEventListener('pointerover',e=>{if(!gesture&&e.target.classList.contains('port'))draw(null,e.target.dataset.port)})
$('board').addEventListener('pointerout',e=>{if(!gesture&&e.target.classList.contains('port'))draw()})
$('board').addEventListener('focusin',e=>{if(e.target.dataset.port)draw(null,e.target.dataset.port)})
$('board').addEventListener('focusout',()=>{if(!gesture)draw()})
document.addEventListener('input',e=>{
  if(e.target.id==='volume')soundSettings.set({volume:+e.target.value,muted:false})
})
document.addEventListener('change',async e=>{
  if(e.target.id==='upload'){
    const f=e.target.files[0]
    if(!f)return
    if(f.size>80000)return topDialog().querySelector('.form-error').textContent='文件过大。'
    const value=await f.text()
    if($('transfer'))$('transfer').value=value
  }
  if(e.target.id==='volume')cue('connect')
})
document.addEventListener('keydown',e=>{
  if(topDialog()){
    if(e.target.id==='name'&&e.key==='Enter')topDialog().querySelector('.is-primary').click()
    return
  }
  const menu=$('slot-menu')
  if(menu&&!menu.hidden){
    if(e.key==='Escape'){e.preventDefault();closeSlots(true)}
    if(['ArrowDown','ArrowUp','Home','End'].includes(e.key)){
      e.preventDefault()
      const items=all('button',menu),i=items.indexOf(e.target)
      const index=e.key==='Home'?0:e.key==='End'?items.length-1:e.key==='ArrowUp'?(i<=0?items.length-1:i-1):(i+1)%items.length
      items[index].focus()
    }
    return
  }
  const mod=e.ctrlKey||e.metaKey
  if(e.key==='Escape'){stopDrag();port=sel=null;refresh();return}
  if(mod&&e.key.toLowerCase()==='z'){e.preventDefault();history(!e.shiftKey);return}
  if(mod&&e.key==='Enter'){e.preventDefault();submit();return}
  if(sel&&['Backspace','Delete'].includes(e.key)){e.preventDefault();remove(sel);return}
  const moves={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]},id=e.target.dataset.id
  if(e.target.closest('.tray-handle')&&(moves[e.key]||e.key==='Home')){
    e.preventDefault()
    const tray=$('shelf'),delta=moves[e.key],step=e.shiftKey?40:12
    positionTray(delta?{x:tray.offsetLeft+delta[0]*step,y:tray.offsetTop+delta[1]*step}:null)
    alignSelection()
    return
  }
  if(e.target.closest('.play-stops')&&moves[e.key]){
    const buttons=all('.play-stops button')
    buttons[clamp(buttons.indexOf(e.target)+moves[e.key].reduce((a,b)=>a+b),0,buttons.length-1)].focus()
  }
  if(id){
    if(['Enter',' '].includes(e.key)){e.preventDefault();e.target.click()}
    else if(moves[e.key]){
      e.preventDefault()
      const old=board,xy=position(id).map((v,i)=>v+moves[e.key][i]*(e.shiftKey?30:10))
      board=structuredClone(old);setPosition(id,...xy);const next=board;board=old;edit(next,false,null,id)
      $('node-'+id).focus({preventScroll:true})
    }
  }
})
soundSettings.subscribe(()=>{
  if(lesson)header()
  if($('vol')){
    const s=soundSettings.read()
    $('vol').textContent=s.volume+'%'
    $('volume').value=s.volume
    topDialog()?.querySelector('.volume-btn')?.replaceChildren()
    const b=document.querySelector('.volume-btn')
    if(b)b.innerHTML=icon(audible(s)?'sound':'mute')
  }
})
bindSound()
document.documentElement.dataset.mathFont=data.mathFont||'qed'
document.fonts.load('700 16px "QED Math"').then(()=>{
  if(lesson&&!gesture&&!busy&&!$('screen-notice').open&&data.mathFont!=='mono')renderBoard()
}).catch(()=>{document.documentElement.dataset.mathFont='mono'})
document.documentElement.dataset.theme=data.theme
// Do not enter a level, mark its preface as read, or measure a hidden board.
onLayout(layout=>{
  if($('screen-notice').open){
    stopDrag();stopRun()
    return
  }
  if(gesture)stopDrag()
  const sameLayout=phone===(layout==='phone')
  phone=layout==='phone'
  if(!sameLayout)layoutPanels()
  if(!lesson)go(at)
  else{
    const previous=size
    if(!sameLayout)resetPanels()
    render(true)
    if(!sameLayout||previous.w!==size.w||previous.h!==size.h)fit(true)
  }
})
new ResizeObserver(alignTools).observe($('mission'))
new ResizeObserver(()=>{
  if(!lesson||$('screen-notice').open)return
  if(size.w===$('board').clientWidth&&size.h===$('board').clientHeight)return
  fitTray();renderBoard();fit(true)
}).observe($('board'))

// Only check a small same-origin manifest. A failed check never interrupts play.
function watchRelease(){
  const current=document.documentElement.dataset.release
  let checking=false,skipped='',pending='',lastCheck=-Infinity
  const banner=document.createElement('dialog')
  banner.className='play-dialog update-notice bottom-sheet'
  banner.setAttribute('aria-labelledby','update-title')
  banner.setAttribute('closedby','none')
  banner.innerHTML='<div><header><h2 id="update-title">有新版本</h2></header><section><p>刷新后即可使用最新版本。</p><div class="dialog-actions"><button type="button" class="btn">忽略</button><button type="button" class="btn is-primary">刷新</button></div></section></div>'
  banner.addEventListener('cancel',e=>e.preventDefault())
  banner.addEventListener('keydown',e=>{if(e.key==='Escape'){e.preventDefault();e.stopPropagation()}})
  const [later,reload]=banner.querySelectorAll('button')
  later.onclick=()=>{skipped=pending;banner.close()}
  reload.onclick=()=>{
    // Edits are saved as they happen. Avoid overwriting a newer save from another tab.
    if(storeFailed&&!window.confirm('进度未能保存，刷新可能丢失当前方案。仍要刷新吗？'))return
    location.reload()
  }
  async function check(){
    if(document.hidden||checking||banner.open||performance.now()-lastCheck<5000)return
    checking=true
    lastCheck=performance.now()
    const controller=new AbortController()
    const timeout=setTimeout(()=>controller.abort(),10000)
    try{
      const res=await fetch(new URL('./release.json',import.meta.url),{cache:'no-store',signal:controller.signal})
      if(!res.ok)return
      const {release,version}=await res.json()
      if(typeof release!=='string'||!/^[0-9a-f]{20}$/.test(release))return
      if(release===current||release===skipped||busy||gesture||$('screen-notice').open)return
      pending=release
      banner.querySelector('h2').textContent=/^0\.\d+\.\d+$/.test(version)&&version!==gameVersion
        ?'发现新版本 v'+version:'有新版本'
      document.body.append(banner)
      banner.showModal()
    }catch{}finally{clearTimeout(timeout);checking=false}
  }
  setInterval(check,60000)
  document.addEventListener('visibilitychange',check)
  window.addEventListener('pageshow',check)
  window.addEventListener('online',check)
  check()
}
watchRelease()
