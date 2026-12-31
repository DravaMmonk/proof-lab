import {trayLocation} from '../board/flow.js'
import {origin} from './origins.js'
import {component} from '../core/components.js'
import {icon,partArt} from '../assets/art.js'
import {$,all,esc,slotFormula,btn,clamp} from './dom.js'
import {session,hardMode,lessons,available,canPlace,hasCatalog,hasTray} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {restriction} from './mission.js'
import {catalogEntries,catalogGroups,topics,fitsPort} from './part-catalog.js'
import {gateFace,ruleFormula} from '../board/render.js'

function trayFace(def){
  return '<span class="assembly-icon">'+partArt(def)+'</span><span class="assembly-label">'+esc(def[0])+'</span>'
}
function shelf(){
  const tray=$('shelf')
  const availableHere=hasTray()
  tray.classList.toggle('fixed-tray',session.lesson.fixedTray)
  tray.classList.toggle('open',availableHere&&workspace.phone&&workspace.trayOpen)
  if(!availableHere){tray.replaceChildren();return}
  const items=session.lesson.tray.filter(canPlace).map(k=>{
    const d=component(k,session.task)
    return btn('add:'+k,d[0],null,'tray-item','data-assembly-part="tray" data-piece="'+k+'"',trayFace(d))
  }).join('')
  const more=hasCatalog()?btn('parts','全部元件',null,'tray-item','data-assembly-part="tray" aria-haspopup="dialog"',
    '<span class="assembly-icon">'+icon('plus',22)+'</span><span class="assembly-label">全部元件</span>'):''
  const handle=workspace.phone?'':'<button type="button" class="tray-handle" aria-label="移动元件托盘" title="拖动或用方向键移动，双击或按 Home 归位" data-silent></button>'
  const offset=tray.dataset.task===session.lesson.id+'@'+session.lesson.taskId?$('palette')?.scrollLeft||0:0
  tray.dataset.task=session.lesson.id+'@'+session.lesson.taskId
  tray.innerHTML=handle+'<div id="palette" class="assembly-tray-scroll palette">'+items+more+'</div>'
  $('palette').scrollLeft=offset
}
function trayArea(){
  const work=$('board').getBoundingClientRect(),run=$('dock').getBoundingClientRect()
  const actions=$('selection').getBoundingClientRect()
  return {w:work.width,h:work.height,top:$('tools').getBoundingClientRect().bottom-work.top+12,
    runLeft:run.left-work.left,runTop:run.top-work.top,
    actions:actions.width?{left:actions.left-work.left,top:actions.top-work.top}:null}
}
function positionTray(target,area=trayArea()){
  const tray=$('shelf')
  // Stacking the actions and a docked tray can hide an entire row of ports.
  if(area.actions&&!target)tray.style.setProperty('--selection-limit',Math.floor(area.actions.left-28)+'px')
  else tray.style.removeProperty('--selection-limit')
  const {x,y}=trayLocation(area,tray.offsetWidth,tray.offsetHeight,target)
  workspace.trayPosition=target?{x,y}:null
  tray.style.setProperty('--tray-x',x+'px')
  tray.style.setProperty('--tray-y',y+'px')
}
function fitTray(){
  if(workspace.phone||!$('palette'))return
  const tray=$('shelf'),items=$('palette'),area=trayArea()
  tray.style.removeProperty('--selection-limit')
  tray.style.setProperty('--tray-limit',Math.floor(area.runLeft-28)+'px')
  tray.classList.remove('compact-parts')
  if(items.scrollWidth>items.clientWidth)tray.classList.add('compact-parts')
  positionTray(workspace.trayPosition,area)
}
function partPicker(tray=false){
  const d=document.createElement('dialog')
  d.className='play-dialog picker'+(tray?' tray-browser':'')
  d.setAttribute('aria-label',tray?'元件托盘详情':'全部元件')
  d.innerHTML=(tray?'':'<div class="picker-main wb-toolbar"></div>')+
    '<div class="part-sheet" hidden aria-live="polite"></div>'
  d.addEventListener('click',e=>{
    if(e.target===d&&performance.now()>=workspace.ignoreClick)d.close()
  })
  d.addEventListener('close',()=>d.remove(),{once:true})
  $('level').append(d)
  return d
}
function catalog(compact=true){
  if(!hasCatalog())return
  const d=partPicker()
  const dataOnly=session.task.workshop||session.lesson.config.components.dataOnly
  const items=available().filter(item=>!dataOnly||item.reason!=='本关限制使用')
  d.entries=catalogEntries(items,session.task,session.library,lessons)
  const selected=!hardMode()&&!session.task.independent&&workspace.port
  d.querySelector('.picker-main').innerHTML='<header><h2>全部元件</h2>'+
    btn('notebook','我的解法','book','proof-open')+btn('view-mode','切换显示方式',null,'view-mode')+btn('close','关闭','close','dialog-back')+'</header>'+
    '<div class="part-filter"><input type="search" aria-label="搜索元件" placeholder="名称、公式或关键词" autocomplete="off">'+
    '<label><input type="checkbox">仅看可用</label>'+
    '<select class="part-topic" aria-label="筛选专题"></select>'+
    '<select class="part-source" aria-label="筛选来源"><option value="all">全部来源</option><option value="earned">我的元件</option>'+
    (session.task.laws?'<option value="local">本题限定</option>':'')+
    '<option value="construction">构造</option><option value="definition">定义</option><option value="proof">定理</option>'+
    '<option value="basic">基础规则</option></select></div>'+
    '<div class="catalog-body"><nav aria-label="元件专题"></nav><div class="catalog-results">'+
    '<div class="catalog-status"><span role="status"></span>'+
    (selected?'<button type="button" class="port-filter" aria-pressed="false">可接选中端口</button>':'')+
    '<button type="button" class="clear-filter">重置筛选</button></div>'+
    '<div class="part-grid"></div></div></div>'
  const filters=d.querySelector('.part-filter'),topic=filters.querySelector('.part-topic')
  function filter(){
    d.currentKind=null
    d.querySelector('.part-sheet').hidden=true
    drawCatalog(d,d.classList.contains('compact'))
    d.querySelector('.part-grid').scrollTop=0
  }
  filters.addEventListener('input',filter)
  const port=d.querySelector('.port-filter'),search=filters.querySelector('[type=search]')
  port?.addEventListener('click',()=>{
    port.setAttribute('aria-pressed',String(port.getAttribute('aria-pressed')!=='true'))
    d.compatible??=d.entries.filter(e=>fitsPort(session.board,session.task,selected,e))
    filter()
  })
  search.addEventListener('keydown',event=>{
    if(event.key!=='Enter'||event.isComposing||!search.value.trim())return
    const found=d.querySelectorAll('[data-choice]')
    if(found.length===1)found[0].click()
    else found[0]?.focus()
  })
  d.querySelector('nav').addEventListener('click',e=>{
    const el=e.target.closest('[data-topic]')
    if(!el)return
    topic.value=el.dataset.topic
    filter()
    d.querySelector('nav [aria-pressed=true]').focus({preventScroll:true})
  })
  d.querySelector('.clear-filter').addEventListener('click',()=>{
    port?.setAttribute('aria-pressed','false')
    filters.querySelector('input').value=''
    filters.querySelector('[type=checkbox]').checked=false
    filters.querySelector('.part-source').value='all'
    topic.value=''
    filter()
  })
  drawCatalog(d,compact)
  d.showModal()
  if(!workspace.phone)search.focus()
}
function sample({kind,def,note,reason,statement},compact){
  const content=compact?trayFace(def):gateFace(kind,def[0],null)
  const item=btn('browse:'+kind,def[0],null,compact?'tray-item':'node is-part',
    'data-choice="'+kind+'" data-assembly-part="'+(compact?'tray':'gate')+'"'+(reason?' aria-description="'+esc(reason)+'"':''),content)
  const detail=statement&&compact?'<span class="part-statement">'+slotFormula(statement)+'</span>':''
  return '<div class="sample">'+item+detail+(note?'<small>'+esc(note)+'</small>':'')+'</div>'
}
function drawCatalog(d,compact){
  const grid=d.querySelector('.part-grid'),toggle=d.querySelector('.view-mode')
  d.classList.toggle('compact',compact)
  const label=compact?'画布视图':'简略视图'
  toggle.innerHTML=icon(compact?'grid':'tray',18)+label
  toggle.title=label
  toggle.setAttribute('aria-label',label)
  const query=d.querySelector('[type=search]').value,source=d.querySelector('.part-source').value
  const usable=d.querySelector('[type=checkbox]').checked,select=d.querySelector('.part-topic')
  const topic=select.value
  const port=d.querySelector('.port-filter'),matching=port?.getAttribute('aria-pressed')==='true'
  const groups=catalogGroups(matching?d.compatible:d.entries,{query,source,usable})
  const counts=new Map(groups.map(([name,items])=>[name,items.length]))
  const names=new Set(d.entries.map(e=>e.topic))
  const options=[['','全部专题',groups.reduce((sum,[,items])=>sum+items.length,0)],
    ...Object.keys(topics).filter(t=>names.has(t)).map(t=>[t,t,counts.get(t)||0])]
  select.innerHTML=options.map(([id,name,n])=>'<option value="'+id+'">'+name+' ('+n+')</option>').join('')
  select.value=topic
  d.querySelector('nav').innerHTML=options.map(([id,name,n])=>
    '<button type="button" data-topic="'+id+'" aria-pressed="'+(id===topic)+'">'+name+'<span>'+n+'</span></button>').join('')
  const shown=groups.filter(([name])=>!topic||name===topic)
  const count=topic?counts.get(topic)||0:options[0][2]
  const verb=workspace.selectedPart?'替换':'放置'
  d.querySelector('[role=status]').textContent=count+' 个元件'+(count&&!port?' · 点击'+verb+'，长按查看详情':'')
  d.querySelector('.clear-filter').hidden=!(matching||query||usable||topic||source!=='all')
  const sections=shown.map(([name,items])=>'<section class="part-group"><h3>'+name+'<small>'+items.length+'</small></h3>'+
    '<div class="part-items'+(compact?' assembly-tray-scroll':'')+(items.some(e=>e.statement||e.def[0].length>5)?' wide-parts':'')+'">'+items.map(item=>sample(item,compact)).join('')+'</div></section>').join('')||
    '<p class="sub">没有符合条件的元件，试试其他关键词或重置筛选。</p>'
  grid.innerHTML=restriction()+sections
  if(d.currentKind)inspectPart(d,d.currentKind)
}
const partDescription=def=>def[4].replace('紫色卡片','与抽象元件同色的卡片')
function inspectPart(d,k){
  const def=component(k,session.task),reason=available().find(x=>x.kind===k)?.reason
  d.currentKind=k
  const panel=d.querySelector('.part-sheet')
  const verb=workspace.selectedPart?'替换':'放置'
  panel.hidden=false
  panel.innerHTML='<header>'+partArt(def)+'<h2>'+esc(def[0])+'</h2>'+
    (reason?'':btn('place-part:'+k,verb+def[0],workspace.selectedPart?'replace':'plus','view-mode','',verb))+
    btn('hide-part','关闭详情','close','dialog-back')+
    '</header><div class="part-copy">'+ruleFormula(k)+'<p>'+slotFormula(partDescription(def))+'</p>'+
    origin(k)+(reason?'<p class="part-reason">'+esc(reason)+'</p>':'')+'</div>'
  panel.scrollTop=0
  if(d.classList.contains('tray-browser')){
    for(const el of all('[data-piece]',$('shelf')))el.setAttribute('aria-pressed',String(el.dataset.piece===k))
    return
  }
  d.querySelector('[role=status]').textContent='点击其他元件切换详情'
  for(const el of all('[data-choice]',d))el.setAttribute('aria-pressed',String(el.dataset.choice===k))
  if(d.open)revealPart(d)
}
function revealPart(d){
  const item=d.querySelector('[aria-pressed=true][data-choice]')
  if(!item)return
  const view=d.querySelector('.part-grid'),box=view.getBoundingClientRect(),rect=item.getBoundingClientRect()
  if(rect.top<box.top+14)view.scrollTop+=rect.top-box.top-16
  else if(rect.bottom>box.bottom-14)view.scrollTop+=rect.bottom-box.bottom+16
  if(rect.left<box.left+4)view.scrollLeft+=rect.left-box.left-6
  else if(rect.right>box.right-4)view.scrollLeft+=rect.right-box.right+6
}
// Keep the actual tray interactive. A modal would make it inert and require
// a second row with different geometry and scroll position.
function inspectTray(k){
  const open=$('level').querySelector('dialog.tray-browser[open]')
  if(open)return inspectPart(open,k)
  const d=partPicker(true),tray=$('shelf')
  function anchor(){
    const rect=tray.getBoundingClientRect()
    if(!rect.height){d.close();return}
    const width=Math.min(420,window.innerWidth-24)
    d.style.width=width+'px'
    d.style.left=clamp(rect.left+(rect.width-width)/2,12,window.innerWidth-width-12)+'px'
    d.style.bottom=document.body.clientHeight-rect.top+10+'px'
    d.style.maxHeight=Math.max(0,rect.top-22)+'px'
  }
  inspectPart(d,k)
  anchor()
  d.show()
  const observer=new ResizeObserver(anchor)
  observer.observe(tray)
  window.addEventListener('resize',anchor)
  d.addEventListener('close',()=>{
    observer.disconnect()
    window.removeEventListener('resize',anchor)
    for(const el of all('[data-piece]',tray))el.removeAttribute('aria-pressed')
  },{once:true})
}

export {shelf,positionTray,fitTray,catalog,drawCatalog,inspectPart,inspectTray}
