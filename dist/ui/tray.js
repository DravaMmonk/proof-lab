import {trayLocation} from '../board/flow.js'
import {origin} from './origins.js'
import {component,primitives} from '../core/components.js'
import {icon,partArt} from '../assets/art.js'
import {$,all,esc,slotFormula,btn,textBtn} from './dom.js'
import {session,available,canPlace,hasCatalog} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {restriction} from './mission.js'
import {gateFace,ruleFormula} from '../board/render.js'

function trayFace(def){
  return '<span class="assembly-icon">'+partArt(def)+'</span><span class="assembly-label">'+esc(def[0])+'</span>'
}
function shelf(){
  const tray=$('shelf')
  const availableHere=hasCatalog()
  tray.classList.toggle('open',availableHere&&workspace.phone&&workspace.trayOpen)
  if(!availableHere){tray.replaceChildren();return}
  const items=session.lesson.tray.filter(canPlace).map(k=>{
    const d=component(k,session.task)
    return btn('add:'+k,d[0],null,'tray-item','data-assembly-part="tray" data-piece="'+k+'"',trayFace(d))
  }).join('')
  const more=textBtn('parts','全部元件','plus','catalog-slot','data-tray-slot')
  const handle=workspace.phone?'':'<button type="button" class="tray-handle" aria-label="移动元件托盘" title="拖动或用方向键移动，双击或按 Home 归位" data-silent></button>'
  const offset=tray.dataset.task===session.lesson.id+'@'+session.lesson.taskId?$('palette')?.scrollLeft||0:0
  tray.dataset.task=session.lesson.id+'@'+session.lesson.taskId
  tray.innerHTML=handle+'<div id="palette" class="assembly-tray-scroll palette">'+items+'</div>'+more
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
  const {x,y}=trayLocation(area,tray.offsetWidth,tray.offsetHeight,target)
  workspace.trayPosition=target?{x,y}:null
  tray.style.setProperty('--tray-x',x+'px')
  tray.style.setProperty('--tray-y',y+'px')
}
function fitTray(){
  if(workspace.phone||!$('palette'))return
  const tray=$('shelf'),items=$('palette'),area=trayArea()
  tray.style.setProperty('--tray-limit',Math.floor(area.runLeft-28)+'px')
  tray.classList.remove('compact-parts')
  if(items.scrollWidth>items.clientWidth)tray.classList.add('compact-parts')
  positionTray(workspace.trayPosition,area)
}
function partPicker(tray=false){
  const d=document.createElement('dialog')
  d.className='play-dialog picker'+(tray?' tray-browser':'')
  d.setAttribute('aria-label',tray?'元件托盘详情':'全部元件')
  d.innerHTML='<div class="picker-main wb-toolbar"></div><div class="part-sheet" hidden aria-live="polite"></div>'
  d.addEventListener('click',e=>{
    if(e.target===d&&performance.now()>=workspace.ignoreClick)d.close()
  })
  d.addEventListener('close',()=>d.remove(),{once:true})
  $('level').append(d)
  return d
}
function catalog(compact=false){
  const d=partPicker()
  d.querySelector('.picker-main').innerHTML='<header><h2>全部元件</h2>'+
    btn('notebook','我的解法','book','proof-open')+btn('view-mode','切换显示方式',null,'view-mode')+btn('close','关闭','close','dialog-back')+'</header>'+
    '<div class="part-filter"><input type="search" aria-label="搜索元件" placeholder="搜索元件">'+
    '<select aria-label="筛选来源"><option value="all">全部来源</option><option value="earned">我的元件</option>'+
    '<option value="construction">构造</option><option value="definition">定义</option><option value="proof">定理</option>'+
    '<option value="basic">基础规则</option></select></div><p class="picker-tip"></p><div class="part-grid"></div>'
  d.querySelector('.part-filter').addEventListener('input',()=>{
    d.currentKind=null
    d.querySelector('.part-sheet').hidden=true
    drawCatalog(d,d.classList.contains('compact'))
  })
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
  const query=d.querySelector('input').value.trim().toLowerCase(),filter=d.querySelector('select').value
  const dataOnly=session.task.workshop||session.lesson.config.components.dataOnly
  grid.innerHTML=available().map(({kind,reason})=>{
    if(dataOnly&&reason==='本关限制使用')return ''
    const def=component(kind,session.task),entry=session.library.parts.get(kind)
    const key=kind.replace(/^bind\d+$/,'bind')
    const category=primitives[key]?'basic':entry?.task.taskKind
    if(filter==='earned'?!entry||entry.reference:filter!=='all'&&filter!==category)return ''
    if(![kind,def[0],def[5],def[1],entry?.level.name,entry?.level.number].join(' ').toLowerCase().includes(query))return ''
    const content=compact?trayFace(def):gateFace(kind,def[0],null)
    const item=btn('browse:'+kind,def[0],null,compact?'tray-item':'node is-part',
      'data-choice="'+kind+'" data-assembly-part="'+(compact?'tray':'gate')+'"'+(reason?' aria-description="'+esc(reason)+'"':''),content)
    const note=reason||(entry?.reference?'开发者参考':entry?'我的'+({proof:'定理',construction:'构造',definition:'定义'}[category]):'')
    return '<div class="sample">'+item+(note?'<small>'+esc(note)+'</small>':'')+'</div>'
  }).join('')||'<p class="sub">没有符合条件的元件。</p>'
  d.querySelector('.picker-tip').innerHTML='点击放置，长按查看详情。'+restriction()
  if(d.currentKind)inspectPart(d,d.currentKind)
}
const partDescription=def=>def[4].replace('紫色卡片','与抽象元件同色的卡片')
function inspectPart(d,k){
  const def=component(k,session.task),reason=available().find(x=>x.kind===k)?.reason
  d.currentKind=k
  const panel=d.querySelector('.part-sheet')
  panel.hidden=false
  panel.innerHTML='<header>'+partArt(def)+'<h2>'+esc(def[0])+'</h2>'+btn('close','关闭详情','close','dialog-back')+
    '</header><div class="part-copy">'+ruleFormula(k)+'<p>'+slotFormula(partDescription(def))+'</p>'+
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

export {shelf,positionTray,fitTray,catalog,drawCatalog,inspectPart,inspectTray}
