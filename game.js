import {scopeColors} from './scope-colors.js'
import {portDisplay} from './port-display.js'
import {termIndex} from './term-index.js'
import {flowLayout} from './flow.js'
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
let at=Math.max(0,locate(data.at)),lesson,group,board,tab,task,checked,report,sel,port,undo,redo
let phone,closed=false,moveTarget=null,fold=false,trayOpen=false,monitorOpen=false,camera={x:0,y:0,z:1},size,gesture,flashTimer,busy,tipCount=1,spot=null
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
const badge=i=>'<span class="brief-id'+(lessons[i].optional?' challenge':'')+'">'+number(i)+(lessons[i].optional?star:'')+'</span>'
const mapBadge=i=>'<span class="map-number"><span class="brief-id">'+number(i)+'</span>'+(lessons[i].optional?star:'')+'</span>'
const stopNumber=(i,n)=>lessons[i].optional?n+star:n
const art=emblem('detach')
const logo='<span class="course-seal">'+art+'</span>'
const navBtn=(i,style,content)=>btn('level:'+i,(lessons[i].optional?'可选挑战 · ':'')+number(i)+' '+lessons[i].name,null,style+(lessons[i].optional?' challenge':''),
  (i===at?'aria-current="step" ':'')+(unlocked(i)?'':'aria-disabled="true" data-blocked'),content)
function adjacentStops(offset){
  const chapter=chapters[lesson.chapterIndex+offset]
  if(!chapter)return ''
  const count=Math.min(2,chapter.count)
  const start=chapter.start+(offset<0?chapter.count-count:0)
  const side=offset<0?'previous':'next'
  return '<span class="adjacent '+side+'" role="group" aria-label="'+(offset<0?'上一章':'下一章')+' · '+esc(chapter.title)+'">'+
    Array.from({length:count},(_,j)=>{
      const i=start+j
      return navBtn(i,'ghost'+(offset<0&&count===2&&!j?' partial':''),stopNumber(i,i-chapter.start+1))
    }).join('')+'</span>'
}
function header(){
  const audio=audible(soundSettings.read())
  const chapter=chapters[lesson.chapterIndex]
  const start=Math.max(chapter.start,Math.min(at-3,chapter.start+chapter.count-7))
  $('header').innerHTML=btn('map','关卡地图 · '+number(at)+' '+lesson.name,null,'course-switch'+(lesson.name.length>7?' long-title':''),'aria-haspopup="dialog"',
    logo+badge(at)+'<strong>'+esc(lesson.name)+'</strong>'+icon('down',16))+
    (phone?'':'<nav class="play-stops" aria-label="关卡导航">'+adjacentStops(-1)+lessons.slice(start,Math.min(chapter.start+chapter.count,start+7)).map((_,j)=>{
      const i=start+j,done=data.done.includes(i)
      return navBtn(i,i===at?'here':done?'done':'',done&&!lessons[i].optional?icon('check'):stopNumber(i,i-chapter.start+1))
    }).join('')+adjacentStops(1)+'</nav>')+
    '<div class="head-tools">'+
    (lesson.hints.length?btn('hint','提示',null,'headbtn','',icon('hint',21,'var(--play-gold)')):'')+
    textBtn('book','百科','book','headbtn')+textBtn('guide','操作指南','guide','headbtn')+
    btn('sound',audio?'静音':'开启音效',audio?'sound':'mute','headbtn','data-silent')+
    btn('settings','设置','gear','headbtn')+'</div>'
  fitHeader()
}
function fitHeader(){
  const bar=$('header'),title=bar.querySelector('.course-switch'),tools=bar.querySelector('.head-tools')
  if(!tools||!bar.clientWidth)return
  const extras=all('button:not([data-do=settings])',tools)
  for(const b of extras)b.hidden=false
  tools.classList.remove('icons-only')
  const rightEdge=bar.querySelector('.adjacent.next')||bar.querySelector('.play-stops')
  const boundary=Math.max(title.getBoundingClientRect().right,rightEdge?.getBoundingClientRect().right||0)+10
  if(tools.getBoundingClientRect().left<boundary)tools.classList.add('icons-only')
  while(extras.length&&tools.getBoundingClientRect().left<boundary)extras.pop().hidden=true
}
new ResizeObserver(fitHeader).observe($('header'))
document.fonts.ready.then(fitHeader)
function mission(){
  const diagram=lesson.presentation.diagram&&task.given[0]
  const formula=task.goals.length===1?'⊢ '+task.goals[0]:task.goals.join('、')
  const bulb=phone||!lesson.hints.length?'':btn('hint','提示',null,'hint-toggle','',icon('hint',21,'var(--play-gold)')+'<span>提示</span>')
  $('mission').className='play-mission'+(phone?closed?' shut':'':fold?' is-folded':'')
  $('mission').innerHTML='<div class="mission-copy" id="brief"><div class="brief-head '+(lesson.name.length>=6?'long-title':'')+'">'+badge(at)+'<h1>'+(lessons[at].tasks.length>1?taskLabel():esc(lesson.name))+'</h1>'+bulb+'</div>'+
    '<div class="brief-text">'+(phone?'<b class="task-tag">'+taskLabel()+'</b>':'')+
    '<p class="objective">'+(!phone&&lessons[at].tasks.length===1?'<b>'+taskLabel()+'</b> ':'')+esc(lesson.task)+restriction()+'</p>'+
    (lesson.text?textBtn('preface','前言','scroll','preface-link'):'')+'</div>'+
    (diagram?'<div class="judgment"><span><b>'+esc(diagram.term)+'</b><small>项</small></span><em>:</em><span><b>'+esc(diagram.type)+'</b><small>类型</small></span></div>':
    '<div class="formula">'+code(formula)+'</div>')+
    '</div><div class="mission-illustration">'+missionScene('detach')+'</div>'+
    (phone?'':btn('fold',fold?'展开任务':'收起任务','down','mission-fold','aria-expanded="'+!fold+'"'))
  alignTools()
}
function alignTools(){
  if(!phone)return
  $('tools').style.setProperty('--task-height',closed?'0px':$('mission').offsetHeight+10+'px')
}
function trayFace(def){
  return '<span class="assembly-icon">'+partArt(def)+'</span><span class="assembly-label">'+esc(def[0])+'</span>'
}
function shelf(){
  $('shelf').innerHTML=hasCatalog()?'<div class="assembly-tray-scroll palette">'+lesson.tray.filter(canPlace).map(k=>{
    const d=component(k,task)
    return btn('add:'+k,d[0],null,'tray-item','data-assembly-part="tray" data-piece="'+k+'"',trayFace(d))
  }).join('')+btn('parts','全部元件','plus','catalog-slot','data-tray-slot','<span>全部元件</span>')+'</div>':''
  $('shelf').classList.toggle('open',trayOpen)
}
function tools(){
  $('tools').innerHTML='<div class="board-corner">'+btn('slots','切换方案',null,'slots-toggle','',icon('slots',18)+'<span>'+esc(slot().name)+'</span>'+icon('down',15))+'</div>'+
    '<div class="board-zoom">'+textBtn('confirm-restart','恢复开局','reset','')+'<i class="sep"></i>'+textBtn('undo','撤销','undo','',undo.length?'':'disabled')+
    textBtn('redo','重做','redo','',redo.length?'':'disabled')+
    (board.nodes.length>1?'<i class="sep"></i>'+btn('arrange','整理画布','arrange','arrange'):'')+
    '<i class="sep"></i>'+btn('minus','缩小','minus')+
    (phone?'':'<output id="zoom">'+Math.round(camera.z*100)+'%</output>')+btn('plus','放大','plus')+
    textBtn('fit',phone?'恢复最小比例并回到顶部':'适配画布','fit','')+'</div>'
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
function topLimit(initial=false){
  const toolbar=$('tools').querySelector('.board-zoom')
  const inset=toolbar.getBoundingClientRect().bottom-$('board').getBoundingClientRect().top+24
  // Keep pan bounds stable when only the floating task is toggled.
  const extra=closed&&!initial?$('mission').offsetHeight+10:0
  return inset+extra-size.cy-mobileTop*camera.z
}
function boundY(y,height){
  return phone?Math.max(y,mobileTop+Math.ceil(height/2)):y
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
    const top=topLimit()
    let bottom=mobileTop
    for(const node of all('.node',$('pieces'))){
      const id=node.dataset.id
      const [px,py]=position(id)
      const x=boundX(px,node.offsetWidth),y=boundY(py,node.offsetHeight)
      node.style.left=x+'px'
      node.style.top=y+'px'
      bottom=Math.max(bottom,y+node.offsetHeight/2)
    }
    // Allow panning past floating controls without resizing or refitting the board.
    const clearance=$('monitor').offsetHeight+$('shelf').offsetHeight+48
    const limit=size.h-size.cy-bottom*camera.z-clearance
    camera.y=clamp(camera.y,Math.min(top,limit),top)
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
  if(wasChecked){checked=true;renderBoard();monitor()}
  toast('已按接线整理，可撤销。')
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
  const z=clamp(Math.min((size.w-(phone?18:44))/(x2-x1),(size.h-(phone?100:112))/(y2-y1),reset?1:1.15),.22,2)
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
    camera.y=topLimit(true)
  }else camera={x:-(x1+x2)*z/2,y:-(y1+y2)*z/2,z}
  minZoom=camera.z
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
let terms,faces,termOpen=false,termFocus=''
function paintTerms(){
  const pane=$('term-panel')
  pane.hidden=!terms||!termOpen
  const top=pane.scrollTop
  pane.innerHTML=pane.hidden?'':terms.rows.map((r,i)=>
    '<button data-do="highlightTerm:'+i+'" class="term-line'+(r.local?' scoped':'')+'" title="'+esc(r.full+' : '+r.type)+'"><b>'+esc(r.term)+'</b><span>:</span><span>'+esc(r.type)+'</span></button>'
  ).join('')
  pane.scrollTop=top
  highlightTerms()
}
function highlightTerms(){
  for(const el of all('.term-lit',$('ports')))el.classList.remove('term-lit')
  if(!terms||!termOpen)return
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
    const id='t'+i,tag=intro?'类型':'目标',r=report[tab].results[i]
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
  for(const {id,kind} of board.nodes){
    if(kind==='bind')continue
    const colors=[...report[tab].values[id].scope].map(k=>scopePalette.byLocal.get(k)).filter(h=>h!=null)
    if(colors.length===1)mark(id,colors[0])
    if(colors.length>1){
      const node=$('node-'+id)
      node.classList.add('scope-shared')
      const dots=document.createElement('span')
      dots.className='scope-dots'
      dots.setAttribute('aria-hidden','true')
      for(const hue of colors){
        const dot=document.createElement('i')
        dot.style.setProperty('--scope-hue',hue)
        dots.append(dot)
      }
      node.append(dots)
    }
  }
}
function unit(node){
  const {id,kind}=node,d=component(kind,task),v=report[tab].values[id],bad=v.msg&&!v.empty
  const reverse=lesson.features.named
  const name=labels.get(id)
  const preview=bad?'×':terms?faces[id]:!reverse&&(v.empty||v.type?.includes('?'))?'?':v.type||'?'
  const scope=kind==='bind'?' scope-owner':reverse&&v.scope.size?' scope-body':''
  const wide=preview.length>7
  return tile(id,gateFace(d,name,id,preview,bad,v.msg?'':v.term+' : '+v.type),
    'data-assembly-part="gate" aria-label="'+esc(name)+'"','is-part'+scope+(reverse?' dynamic':'')+(wide||reverse?' long':'')+(d[3].length===2?' dual':''))
}
function gateFace(d,name,id,preview,bad=false,title=''){
  const portAt=(j,s)=>id?(s?socket(id+'.'+j,name+' · '+s+'输入',j,d[3].length):socket(id,name+' 的输出端口')):
    '<span aria-hidden="true" class="port '+(s?'in':'out')+'" style="--offset:'+((j+.5)/(s?d[3].length:1)*100)+'%"></span>'
  function premise(s,j){
    if(!id||!lesson.features.named)return '<span>'+esc(s)+portAt(j,s)+'</span>'
    const p=report[tab].ports[id+'.'+j]
    const short=faces[id+'.'+j],text=terms.names[id+'.'+j]+' : '+p.type
    return '<span class="premise '+(p.filled?'filled':'open')+'"><b title="'+esc(text)+'">'+portFormula(short)+'</b>'+portAt(j,text)+'</span>'
  }
  return '<span class="node-head">'+partArt(d)+'<b>'+esc(name)+'</b></span>'+
    '<span class="labels">'+d[3].map(premise).join('')+'</span>'+
    '<span class="readout '+(bad?'bad':'')+'" title="'+esc(title)+'">'+(id?portFormula(preview.length>70?preview.slice(0,67).replace(/\?[APBxfh]?[₀-₉]*$/u,'')+'…':preview||'?'):esc(preview||'?'))+'</span>'+portAt(0)
}
const localTag=l=>({parameter:'局部输入',assumption:'局部假设',arbitrary:'任取对象'})[l.role]
function renderBoard(){
  terms=lesson.features.named?termIndex(task,board,report[tab]):null
  faces=terms?portDisplay(report[tab],terms.names):null
  labels=componentLabels(board.nodes,task)
  layoutNodes=board.nodes.slice().sort((a,b)=>Number(a.kind==='bind')-Number(b.kind==='bind'))
  localEntries=Object.entries(report[tab].locals).filter(([key,l])=>!l.type.startsWith('?')||Object.values(board.links).includes(key))
  scopePalette=scopeColors(board.nodes,localEntries,scopePalette.byOwner)
  for(const [,l] of localEntries)labels.set(l.owner,({parameter:'函数抽象',assumption:'假设',arbitrary:'任取'})[l.role]+' '+l.name)
  const grouped=new Map()
  for(const {id,kind} of board.nodes)if(kind==='app'){
    const name=report[tab].values[id].rule||parts.app[0]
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
  markScopes()
  paintTerms()
  spaceRows()
  spaceTerminals()
  applyView()
  refresh()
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
    button.replaceWith(anchor)
    layer.append(button)
    return {anchor,button}
  })
}
function positionPorts(){
  const origin=$('world').getBoundingClientRect()
  const centers=new Map()
  for(const {anchor,button} of sockets){
    const r=anchor.getBoundingClientRect()
    centers.set(button.dataset.port,[(r.left+r.width/2-origin.left)/camera.z,(r.top+r.height/2-origin.top)/camera.z])
  }
  for(const {button} of sockets){
    const [x,y]=centers.get(button.dataset.port)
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
    const fail=checked&&input.startsWith('t')&&!report[tab].results[+input[1]].pass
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
    node?'<div class="choice inspect-choice">'+textBtn('inspect','详情','info','')+'</div><div class="choice"><b>'+esc(labels.get(sel))+'</b>'+(node.kind==='subst'&&(report[tab].values[sel].sites?.count>1||node.positions)?textBtn('positions','替换位置','replace',''):'')+textBtn('move','移动','move','','aria-pressed="'+!!moveTarget+'"')+(lesson.deletable?'<i class="sep"></i>'+textBtn('remove','删除','delete',''):'')+'</div>':''
}
// The workspace stays full-size. Measure only the overlays that sit below
// the selected component's actions, including safe-area padding and wrapping.
const selectionInsets=new ResizeObserver(()=>{
  if(!lesson||$('screen-notice').open)return
  const pane=$('selection').parentElement
  const work=pane.getBoundingClientRect()
  const run=$('monitor').querySelector('.task-controls')
  if(!run)return
  const anchor=run.getBoundingClientRect()
  let top=Math.min(work.bottom,anchor.top)
  if(phone)for(const el of [$('shelf'),$('monitor').querySelector('.wb-strip')]){
    const r=el.getBoundingClientRect()
    if(r.height)top=Math.min(top,r.top)
  }
  pane.style.setProperty('--action-inset',Math.max(8,work.right-anchor.right)+'px')
  pane.style.setProperty('--action-bottom',Math.ceil(work.bottom-top)+10+'px')
})
function monitor(){
  const res=report[tab],passed=report.filter(t=>t.pass).length,won=checked&&passed===report.length
  const label=busy?'快进':won?'通关小结':'提交验证'
  const open=phone?monitorOpen:!foldMonitor
  const head='<div class="wb-strip-head">'+(phone?'':btn('monitor',open?'收起监视窗':'展开监视窗','down','monitor-fold panel-toggle','aria-expanded="'+open+'"'))+
    '<b>'+icon('wave')+'监视</b><div class="tabs">'+report.map((r,i)=>textBtn('tab:'+i,'案例 '+(i+1),checked?r.pass?'check':'close':'','tab '+(checked?r.pass?'good':'bad':''),'aria-pressed="'+(tab===i)+'"')).join('')+
    '</div>'+btn('lean','查看 Lean 代码','code','code-key','','<span>Lean</span>')+
    '<div class="score">'+report.map(t=>'<i class="'+(checked?t.pass?'good':'bad':'')+'"></i>').join('')+'<strong>'+(checked?passed:'–')+'/'+report.length+'</strong></div></div>'
  const count=lesson.features.backward&&!res.pass?obligations(res).length:0
  const lines=(count?textBtn('obligations','待证 '+count,'wire','goal-list-btn'):'')+res.results.map(r=>r.judgment?'<span class="expression"><code>'+esc(r.judgment)+'</code></span>':'<span class="expression '+(checked?r.pass?'good':'bad':'')+'">'+(checked?icon(r.pass?'check':'close',16):'')+
    '<code>'+esc(r.pass?'已得到':r.msg&&!r.empty?'待检查':'待完成')+' <b>'+esc(r.pass?r.type:r.goal)+'</b></code></span>').join('')
  $('monitor').innerHTML='<div class="wb-strip '+(!open?'is-stowed':'')+'">'+(open&&!phone?'<div class="resize" role="separator" aria-label="拖动调整监视窗高度，双击恢复" tabindex="0"></div>':'')+
    head+(open?'<div class="readings">'+lines+'</div>':'')+'</div><div class="play-dock wb-rail">'+
    (phone?textBtn('fold',closed?'展开任务':'收起任务','file','mobile-key','aria-controls="mission" aria-expanded="'+!closed+'" aria-pressed="'+!closed+'"')+(hasCatalog()?textBtn('tray','元件托盘','tray','mobile-key','aria-pressed="'+trayOpen+'"'):'')+
    textBtn('monitor','监视','wave','mobile-key','aria-pressed="'+open+'"'):'')+
    (lesson.features.named?textBtn('terms','类型速查','terms',phone?'mobile-key':'term-key','aria-controls="term-panel" aria-pressed="'+termOpen+'"'):'')+
    '<div class="task-controls">'+(taskIndex?btn('prevTask','上一任务','taskBack','play-action run-go task-back'):'')+
    btn(won&&!busy?'summary':'submit',label,busy?'fast':won?'check':'flag','play-action run-go '+(busy?'is-busy':won?'is-pass':checked?'is-fail':''),'','<span>'+label+'</span>')+
    (canAdvance()?btn('nextTask','下一任务','taskNext','play-action run-go task-skip'+(solved(data,lessons[at],lesson)?'':' dev-control')):'')+'</div></div>'
  const strip=$('monitor').querySelector('.wb-strip')
  selectionInsets.disconnect()
  for(const el of [$('shelf'),strip,$('monitor').querySelector('.task-controls'),$('board')])selectionInsets.observe(el)
}
let foldMonitor=false
function render(full=false,reset=false){
  blockedWire=false
  const changed=task!==lesson.cases[tab]
  task=lesson.cases[tab]
  if(changed){termFocus='';if(!lesson.features.named)termOpen=false}
  if(changed&&!full)mission()
  report=lesson.cases.map(t=>assess(board,t))
  $('level').className='level '+(phone?'play-phone cl-phone':'play-desk cl-level')
  if(full){header();mission()}
  shelf();tools();monitor();renderBoard()
  if(reset)fit(true)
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
  at=i
  lesson={...level,...playableTask(level.tasks[taskIndex],data.done)}
  if(level.id==='s2-2-frame')lesson.tray=lesson.tray.concat(['addEq','mulEq'].filter(k=>lesson.tools.includes(k)))
  data.taskAt[level.id]=lesson.taskId
  group=data.sets[taskKey(level,lesson)]??={index:0,saves:[newSlot()]}
  restoreBoard(slot(),lesson)
  board=slot().board
  undo=[];redo=[];checked=false;tab=0;sel=port=null;spot=null
  checked=solved(data,level,lesson)&&lesson.cases.every(t=>assess(board,t).pass)
  if(!keep){closed=fold=foldMonitor=false;tipCount=1;trayOpen=lesson.tray.length>0;monitorOpen=false}
  toast('');render(true,true)
  if(!keep&&lesson.text&&!data.done.includes(i))preface()
  save()
}
function edit(next,refit=false,chosen=null){
  undo.push(board)
  if(undo.length>100)undo.shift()
  redo=[];board=next;sel=chosen;port=null;checked=false;stopRun();toast('');render(false,refit);save()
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
  if(busy){stopRun();monitor()}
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
    positions[id]=(xy||spot).map(n=>Math.round(clamp(n,-4800,4800)))
  }
  spot=null
  edit(next,!manual,manual?id:null)
  cue('place')
}
function remove(id){
  if(!lesson.deletable)return toast('本关元件不可删除。')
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
function trace(index){
  const steps=[],visited=new Set()
  const t=lesson.cases[index],r=report[index]
  if(r.judgments)return r.results.map((result,i)=>({
    id:board.links['t'+i+'.0']||'t'+i,label:'局部目标',
    expr:result.judgment||result.msg,issue:!result.pass
  }))
  function visit(id){
    if(!id||visited.has(id))return
    visited.add(id)
    const j=board.nodes.findIndex(n=>n.id===id)
    const val=r.values[id]
    if(!val)return
    let label=r.locals[id]?localTag(r.locals[id]):'已知'
    if(j>=0){
      const def=component(board.nodes[j].kind,t)
      label=labels.get(id)
      def[3].forEach((_,i)=>visit(board.links[id+'.'+i]))
    }
    const source=id.startsWith('s')&&t.given[+id.slice(1)]
    if(!val.msg||val.id===id)steps.push({id,label,expr:val.msg||(j<0?(source?.label||val.term)+' : ':'')+val.type,issue:!!val.msg})
  }
  r.results.forEach((result,i)=>{
    visit(board.links['t'+i+'.0'])
    if(result.msg&&!steps.some(s=>s.expr===result.msg))steps.push({id:'t'+i,label:'目标',expr:result.msg,issue:true})
  })
  return steps
}
function locateNode(id){
  const el=$('node-'+id)
  if(!el)return
  const [x,y]=position(id)
  camera.x=-x*camera.z
  camera.y=-y*camera.z-(phone?size.h*.09:0)
  applyView();refresh()
}
function showObligations(){
  const r=report[tab],items=obligations(r)
  const html=items.map(({port,type,locals},i)=>{
    const id=nodeOf(port),n=+port.split('.')[1]
    const name=labels.get(id)
    const header=name?name+' · 输入 '+(n+1):'目标 '+(+id.slice(1)+1)
    const context=locals.map(k=>r.values[k].term+' : '+r.values[k].type)
    return '<button class="goal-card" data-do="find-hole:'+i+'"><strong>'+esc(header)+'</strong>'+
      (context.length?'<small>可用局部条件</small><code>'+esc(context.join('，'))+'</code>':'')+
      '<code class="goal-target">⊢ '+portFormula(type)+'</code></button>'
  }).join('')
  dialog('待证目标 · 案例 '+(tab+1),'<p class="sub">点选目标定位到空端口。问号表示类型仍待确定。</p>'+html,'reading goal-sheet')
}
function viewLean(){
  const steps=trace(tab)
  if(blockedWire)steps.unshift({label:'接线',expr:typeof blockedWire==='string'?blockedWire:'不能把输出接回它自己的输入。',issue:true})
  // Disconnected components do not participate in validation, but can still have errors.
  board.nodes.forEach(({id})=>{
    const v=report[tab].values[id]
    if(report[tab].judgments&&steps.some(s=>s.id===id))return
    if(v?.msg&&v.id===id&&!steps.some(s=>s.id===id)){
      steps.push({label:'未接入目标 · '+labels.get(id),expr:v.msg,issue:true})
    }
  })
  const log=steps.map(s=>'<li class="'+(s.issue?'bad':'')+'"><span>'+s.label+'</span><code>'+esc(s.expr)+'</code></li>').join('')
  dialog('Lean 预览 · 案例 '+(tab+1),'<h3>构造过程</h3><ol class="trace">'+log+'</ol><h3>由接线生成的代码</h3><pre tabindex="0">'+esc(report[tab].code)+'</pre><p class="sub">'+(report[tab].ir.goals.some(g=>!g.root||!report[tab].ir.facts[g.root].valid)?'下划线表示缺少可用的证明项。':'')+'当前接线由游戏检查。Lean 离线核验仅覆盖内置参考答案。</p>'+actionBar(textBtn('copy','复制代码','copy','btn aux'),primary('close','回到工作台')),'reading')
}
function submit(){
  const blocked=unavailable(board)
  if(blocked)return toast('「'+labels.get(blocked.id)+'」尚未解锁，请先移除或解锁。')
  if(busy){finish();return}
  if(checked&&report.every(t=>t.pass)){summary();return}
  port=sel=null;foldMonitor=false;monitorOpen=true;checked=false
  const steps=trace(tab)
  let step=0
  function advance(){
    all('.tracing').forEach(el=>el.classList.remove('tracing'))
    const item=steps[step++]
    if(!item){finish();return}
    $('node-'+item.id)?.classList.add('tracing')
    const panel=document.querySelector('.readings')
    if(panel)panel.innerHTML='<span class="trace-now">'+icon('wave',17)+esc(item.label)+'</span>'+(item.issue?icon('close',18):code(item.expr))
    busy=setTimeout(advance,clamp(1350/steps.length,85,225))
  }
  busy=setTimeout(advance,50);monitor();refresh()
}
function finish(){
  stopRun()
  checked=true
  const first=report[tab].pass?report.findIndex(r=>!r.pass):tab
  if(first!==-1){
    tab=first;render()
    const err=report[first].first
    $('node-'+err.id)?.classList.add('error')
    $('announcement').textContent='验证未通过，可打开 Lean 代码查看详情。'
    cue('miss')
  }else{
    recordTask(data,lessons[at],at,lesson,board,slot().reference?null:slot().name)
    save();render(true);cue('win');summary()
  }
}

function dialog(title,content,cls=''){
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
function summary(){
  const next=nextMain(data,lessons,at),series=lesson.config.series
  const groupLevels=lessons.map((l,i)=>({l,i})).filter(({l})=>l.config.series.id===series.id)
  const cleared=groupLevels.every(({l,i})=>l.optional||data.done.includes(i))
  const res=report[tab]
  const earned=lessons[at].rewards
  const prize=earned.length&&!hasNextTask()&&data.done.includes(at)?
    '<div class="earned">后续关卡可用 · '+earned.map(k=>esc(parts[k][0])).join('、')+'</div>':''
  const steps=trace(tab).filter(s=>s.id.startsWith('p')||!board.nodes.length)
  const codeBlock=res.judgments?'<pre>'+esc(res.judgments.join('\n'))+'</pre>':
    '<ol class="trace math-steps">'+steps.map(s=>'<li><span>'+esc(s.label)+'</span>'+code(s.expr)+'</li>').join('')+'</ol>'+
    '<details class="origin"><summary>查看 Lean 表达式预览</summary><pre>'+esc(res.code)+'</pre></details>'
  dialog(res.judgments?'已找到全部子目标':hasNextTask()?taskLabel()+'通过':lesson.optional?'挑战通过':cleared?series.title+' · 主线通关':'验证通过','<div class="won">'+airship()+'<h3>'+number(at)+(lesson.optional?star:'')+'　'+esc(lesson.name)+'</h3>'+(lesson.outro?'<p>'+esc(lesson.outro)+'</p>':'')+'<div class="case-count">'+icon('check',17)+report.length+' / '+report.length+' 个案例通过</div></div>'+
    prize+codeBlock+actionBar(textBtn('close','留在本关'),hasNextTask()?primary('nextTask','下一任务','taskNext'):!data.done.includes(at)?primary('prevTask','上一任务','taskBack'):primary(next<0?'fullmap':'next',next<0?'完整地图':lesson.optional||next<at?'继续主线':lessons[next].config.series.id!==series.id?'下一系列':lessons[next].chapterIndex!==lesson.chapterIndex?'下一章':'下一关')), 'success bottom-sheet')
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
    return '<i class="'+status+'" title="任务'+(j+1)+' '+labels[status]+'">'+(status==='locked'?icon('lock',16):status==='done'?icon('check',14):'')+'</i>'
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
function showAbout(){
  const sequence=aboutGesture()
  const d=dialog('证明完毕','<div class="about">'+btn('emblem','证明完毕图标',null,'about-icon','data-silent',art)+'<h3>项与类型</h3></div><p>用线路拼出证明项。游戏在浏览器内检查本课程涵盖的类型规则，支持的表达式限于关卡元件。玩家接线由游戏本地检查。内置参考答案已另行通过 Lean 离线核验。</p><p>工作台、场景与音效改编自 DravaMmonk 的 <a href="https://github.com/DravaMmonk/games" target="_blank" rel="noopener">games</a>。本版重新编写了关卡和类型检查逻辑。</p><a href="./LICENSE.txt" target="_blank">查看许可说明</a>')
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
    '<div class="settings-links">'+developerLinks()+textBtn('profiles','游玩档案','file')+textBtn('about','关于证明完毕','info')+'</div><p class="sub">当前档案 · '+esc(archive.profiles.find(p=>p.id===profileId).name)+'，自动保存在此浏览器。</p>')
}
function introduction(){
  dialog('操作指南','<div class="guide-list">'+[
    ['wire','接线','先点一个圆形端口，再点另一端。也可以直接拖线。一个输出能接多处。点已连接的输入端可断开这一支。'],
    ['arrange','整理画布','画布上有两个或更多元件时，点工具栏的分层图标，按现有接线整理元件。手机从上往下读，桌面从左往右读。整理可以撤销。选中元件时，与它相接的线会加亮。'],
    ['wire','接线','接线从元件上方经过，端口始终显示在接线上方。'],
    ['tray','取用元件','托盘展示本关推荐元件。点「＋」查看本关和前置关卡已引入的元件。特殊限制会写在任务里。长按托盘或全部元件中的元件可查看详情，点其他元件切换，点灰色背景退出。长按画布上的元件也可查看详情。'],
    ['fit','移动画布','可以直接拖动元件，也可以选中元件，点「移动」再点空白处放置。未开启移动时，点空白处取消选中。拖动空白处平移，用双指或电脑滚轮缩放。紧凑视图下，双指捏合可缩回最小比例。竖屏用底部按钮切换浮窗，再点一次收起。'],
    ['scroll','查看前言','点任务旁的卷轴重读概念和例子。需要解题线索时，点灯泡查看提示。在设置中打开百科，可以按系列和章节浏览，也可以搜索词条或公式。'],
    ['wave','查看案例','所有案例使用同一套接线。点案例切换已知条件，点 Lean 查看该线路对应的表达式。问号表示缺少输入。'+(lesson.features.named?'带名字的问号表示尚待确定的内容。':'')],
    ...(lesson.known.includes('subst')?[['replace','等量代换','先给出等式和原证明。同一个项出现多次时，可以选中元件，点“替换位置”指定一处或多处。默认由接线推断。']]:[]),
    ...(lesson.features.backward?[['wire','从目标出发','连接目标和元件的输出端，空端口会显示待补的项及其类型。点监视窗中的「待证」可以逐项查看局部条件并定位到对应端口。']]:[]),
    ...(lesson.features.abstraction&&!lesson.features.scope?[['tray','函数抽象','把函数抽象接到需要函数的端口。与抽象元件同色的卡片代表函数的输入。']]:[]),
    ...(lesson.features.scope?[['tray','局部作用域','抽象元件与它生成的局部变量使用同色实线框。虚线框表示依赖局部变量的元件。局部变量只能用于对应抽象的函数体。删除抽象时，与局部变量有关的接线也会移除。']]:[]),
    ['flag','提交验证','点旗子检查所有案例。通过后，点 ✓ 重看通关小结，点 ＞ 进入下一任务，点 ＜ 回到上一任务。完成本关全部任务后解锁下一关。'],
    ['book','我的证明','在「我的方案」或「全部元件」中打开。可以检索自己的通关证明，把内部结构放入后续关卡。再次接入当前题目的条件和目标即可重新检查。'],
    ['slots','保存方案','工作台左上角可以另存、导出、导入接线。导入时会保留原方案。'],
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
  dialog('提示','<ol>'+lesson.hints.slice(0,tipCount).map(h=>'<li><div>'+esc(h)+'</div></li>').join('')+'</ol>'+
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
  const saved=data.proofs?.[key]||data.sets[key]?.saves.find(s=>validate(s.board,t)&&t.cases.every(c=>assess(s.board,c).pass))?.board
  const b=saved&&validate(saved,t)&&t.cases.every(c=>assess(saved,c).pass)?saved:t.config.referenceAnswer
  const c=t.cases[0],result=assess(b,c),names=componentLabels(b.nodes,c)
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
  const id=sel,sites=report[tab].values[id].sites
  const chosen=new Set(sites?.selected?.filter(i=>i<sites.count)||[])
  const tokens=sites?.template.split(/§(\d+)§/)||[]
  const d=dialog('替换位置',sites?'<p>点选要把 '+code(sites.from)+' 换成 '+code(sites.to)+' 的位置，可多选。所有案例共用相同的位置。</p>'+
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
  const d=component(k,task),v=report[tab].values[sel]
  const local=report[tab].locals[localId(sel)]
  const reading=local?.role==='assumption'?'暂时假设 '+local.type+' 成立。在这条假设下得到结论，就能证明对应的条件句。':
    local?.role==='arbitrary'?'任取一个 '+local.type+' 类型的对象。论证必须适用于这个类型的每一个对象。':
    v.rule==='应用条件'?'前提成立时，可以使用条件句得到结论。这与函数应用共用一个元件。':
    v.rule==='代入特例'?'把一个具体对象代入已知的全称命题，得到关于它的结论。':d[4]
  const premises=lesson.features.named?d[3].map((_,i)=>{
    const p=report[tab].ports[sel+'.'+i]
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
      const {level:l,t,shape,checks}=e,c=t.cases[0]
      const name=l.number+'　'+l.name+(l.tasks.length>1?' · 任务 '+(e.i+1):'')
      const rules=[...new Set(shape.nodes.map(n=>parts[n.kind]?.[0]||'函数抽象'))]
      if(![name,e.name,...rules,...t.cases.flatMap(c=>c.goals)].join(' ').toLowerCase().includes(query))return ''
      const {reason}=insertSketch(board,lesson,e,at)
      return '<details class="origin"><summary>'+esc(name)+'<code>'+esc(c.goals.join('，'))+'</code></summary>'+
        '<p>'+esc(e.name)+' · '+shape.nodes.length+' 个元件</p><p>'+esc(rules.join(' · '))+'</p>'+
        actionBar(reason?'<small>'+esc(reason)+'</small>':primary('reuse:'+i,'放入工作台','tray'))+
        '<details><summary>展开原证明</summary>'+checks.map(r=>'<pre>'+esc(r.code)+'</pre>').join('')+'</details></details>'
    }).join('')||'<p class="sub">'+(list.length?'没有匹配的证明。':'完成一次包含元件的证明后，就能在这里找到它。')+'</p>'
  }
  input.addEventListener('input',drawList);drawList()
}
function slots(){
  dialog('我的方案',textBtn('notebook','我的证明','book','btn full-proof')+'<div class="stack">'+group.saves.map((s,i)=>textBtn('slot:'+i,s.name,i===group.index?'check':'file','btn','aria-pressed="'+(i===group.index)+'"')).join('')+
    '</div>'+actionBar(textBtn('rename','重命名'),primary('duplicate','另存为','copy'))+
    '<hr>'+actionBar(textBtn('import','导入电路','file'),textBtn('export','导出电路','save'))+'<p class="sub">方案按关卡和任务分别保存，另存为会复制当前接线。</p>'+(data.developer?'<hr>'+configButton():''))
}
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
  if(busy&&!['submit','terms','highlightTerm'].includes(cmd)){stopRun();monitor()}
  if(el.closest('.quick-tools'))close()
  switch(cmd){
    case 'close':close();break
    case 'map':showMap();break
    case 'level':go(i);break
    case 'fullmap':closeAll();showMap(true);break
    case 'continue':{const next=nextMain(data,lessons);go(next<0?at:next);break}
    case 'next':go(nextMain(data,lessons,at));break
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
      termOpen=!termOpen
      termFocus=''
      el.setAttribute('aria-pressed',termOpen)
      paintTerms()
      break
    case 'highlightTerm':{
      const r=terms.rows[i],key=JSON.stringify([r.term,r.type])
      termFocus=termFocus===key?'':key
      highlightTerms()
      break
    }
    case 'tray':trayOpen=!trayOpen;$('shelf').classList.toggle('open',trayOpen);monitor();break
    case 'fold':if(phone){closed=!closed;monitor()}else fold=!fold;mission();break
    case 'monitor':if(phone)monitorOpen=!monitorOpen;else foldMonitor=!foldMonitor;monitor();break
    case 'tab':tab=i;render();break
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
      const hole=obligations(report[tab])[i]
      if(!hole)return
      close();port=hole.port;sel=moveTarget=null
      if(phone){monitorOpen=false;monitor()}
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
      $('announcement').textContent=moveTarget?'点击画布空白处放置元件':'已退出移动模式'
      if(el.matches(':focus-visible'))$('selection').querySelector('[data-do=move]').focus()
      break
    case 'remove':remove(sel);break
    case 'ports':{
      const list=all('.port',$('ports')).filter(e=>isIn(port)!==isIn(e.dataset.port)&&nodeOf(port)!==nodeOf(e.dataset.port))
      dialog('选择另一端','<div class="stack">'+list.map(e=>textBtn('join:'+e.dataset.port,e.getAttribute('aria-label'),'wire')).join('')+'</div>');break}
    case 'join':close();pick(k);break
    case 'slots':slots();break
    case 'slot':group.index=i;delete group.returnIndex;go(at,true);break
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
    if(target?.closest?.(partSelector))e.preventDefault()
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
  const el=e.target.closest('.port')?null:e.target.closest(holdSelector)
  if(!el||!e.isPrimary||e.button!==0||points.size)return
  hold={pointer:e.pointerId,x:e.clientX,y:e.clientY,timer:setTimeout(()=>{
    clearHold()
    if(!el.isConnected||gesture?.moved||(topDialog()&&topDialog()!==el.closest('dialog')))return
    stopDrag()
    ignoreClick=Infinity
    openHeld(el)
  },460)}
},true)
document.addEventListener('pointermove',e=>{
  if(hold&&hold.pointer===e.pointerId&&Math.hypot(e.clientX-hold.x,e.clientY-hold.y)>=6)clearHold()
},true)
for(const type of ['pointerup','pointercancel'])window.addEventListener(type,clearHold,true)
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
  if(gesture?.moved){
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
  const type=jack?'wire':tray?'add':card?'move':t.closest('.resize')?'resize':inside&&!t.closest('button')?'pan':null
  if(!type)return
  const x=e.clientX,y=e.clientY
  points.set(e.pointerId,[x,y])
  if(points.size===2){
    gesture={type:'pinch',z:camera.z,...pinchState(),camera:{...camera},moved:true};port=null;renderBoard();return
  }
  if(points.size>2)return
  const id=card?.dataset.id
  gesture={type,x,y,id,camera:{...camera},loc:id?[parseFloat(card.style.left),parseFloat(card.style.top)]:null,jack:jack?.dataset.port,
    kind:tray?.dataset.piece,h:$('monitor').clientHeight,pointer:e.pointerId,target:t.closest('button,.node')||t}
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
  }else if(g.type==='resize'){
    $('monitor').style.setProperty('--mh',clamp(g.h-dy,92,innerHeight*.52)+'px')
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
  const x=e.clientX,y=e.clientY,over=document.elementFromPoint(x,y)
  $('floating')?.remove();$('shelf').classList.remove('drop')
  if(g.type==='move'){
    if(g.id.startsWith('p')&&over?.closest('#shelf'))return remove(g.id)
    const old=board
    board=structuredClone(old)
    setPosition(g.id,g.loc[0]+(x-g.x)/camera.z,g.loc[1]+(y-g.y)/camera.z)
    const next=board;board=old;edit(next)
  }else if(g.type==='wire'){
    const k=near(x,y)
    if(k)pick(k)
    else{port=null;refresh()}
  }else if(g.type==='add'&&over?.closest('.stage-pane'))add(g.kind,localXY(x,y))
})
document.addEventListener('pointercancel',stopDrag)
window.addEventListener('blur',stopDrag)
document.addEventListener('click',e=>{
  if($('screen-notice').open||performance.now()<ignoreClick&&e.detail)return
  const t=e.target,el=t.closest('[data-do]'),jack=t.closest('.port'),card=t.closest('.node')
  if(el){action(el.dataset.do,el);return}
  if(topDialog())return
  if(jack){pick(jack.dataset.port);return}
  if(card){
    const id=card.dataset.id
    if(!id.startsWith('p')){pick(id+(id[0]==='t'?'.0':''));return}
    if(sel===id)return
    port=null;sel=id;refresh()
  }else if(t.closest('#board')){
    if(sel&&moveTarget===sel){
      const id=sel,old=board
      board=structuredClone(old);setPosition(id,...localXY(e.clientX,e.clientY));const next=board;board=old;edit(next)
    }else{port=sel=null;refresh()}
  }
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
$('monitor').addEventListener('dblclick',e=>{if(e.target.closest('.resize'))$('monitor').style.removeProperty('--mh')})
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
  const mod=e.ctrlKey||e.metaKey
  if(e.key==='Escape'){stopDrag();port=sel=null;refresh();return}
  if(mod&&e.key.toLowerCase()==='z'){e.preventDefault();history(!e.shiftKey);return}
  if(mod&&e.key==='Enter'){e.preventDefault();submit();return}
  if(sel&&['Backspace','Delete'].includes(e.key)){e.preventDefault();remove(sel);return}
  const moves={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]},id=e.target.dataset.id
  if(e.target.classList.contains('resize')&&moves[e.key]){
    e.preventDefault();$('monitor').style.setProperty('--mh',clamp($('monitor').clientHeight-30*moves[e.key][1],92,innerHeight*.52)+'px')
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
      board=structuredClone(old);setPosition(id,...xy);const next=board;board=old;edit(next)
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
  if(!lesson)go(at)
  else{
    const previous=size
    render(true)
    if(!sameLayout||previous.w!==size.w||previous.h!==size.h)fit(true)
  }
})
new ResizeObserver(alignTools).observe($('mission'))
new ResizeObserver(()=>{
  if(!lesson||$('screen-notice').open)return
  if(size.w===$('board').clientWidth&&size.h===$('board').clientHeight)return
  renderBoard();fit(true)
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
      const {release}=await res.json()
      if(typeof release!=='string'||!/^[0-9a-f]{20}$/.test(release))return
      if(release===current||release===skipped||busy||gesture||$('screen-notice').open)return
      pending=release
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
