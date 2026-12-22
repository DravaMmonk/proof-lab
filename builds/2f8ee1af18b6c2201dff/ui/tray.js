import {trayLocation} from '../board/flow.js'
import {taskKey} from '../course/progress.js'
import {playableTask,componentLabels} from '../course/lessons.js'
import {component,parts} from '../core/components.js'
import {displayType,assess,validate} from '../core/proof.js'
import {icon,partArt} from '../assets/art.js'
import {$,all,esc,slotFormula,btn,textBtn,code} from './dom.js'
import {lessons,data,session,available,canPlace,hasCatalog} from '../course/session.js'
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
  tray.innerHTML=handle+'<div id="palette" class="assembly-tray-scroll palette">'+items+(workspace.phone?more:'')+'</div>'+(workspace.phone?'':more)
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
    const def=component(kind,session.task)
    const content=compact?trayFace(def):gateFace(kind,def[0],null)
    const item=btn('browse:'+kind,def[0],null,compact?'tray-item':'node is-part',
      'data-choice="'+kind+'" data-assembly-part="'+(compact?'tray':'gate')+'"'+(reason?' aria-description="'+esc(reason)+'"':''),content)
    return '<div class="sample">'+item+(reason?'<small>'+esc(reason)+'</small>':'')+'</div>'
  }).join('')
  d.querySelector('.picker-tip').innerHTML='点击放置，长按查看详情。'+restriction()
  if(d.currentKind)inspectPart(d,d.currentKind)
}
function origin(kind,limit=session.at){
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
    steps.push('<li>'+inputs.map(label).join('、')+' → <b>'+label(id)+'</b> · '+code(displayType(result.values[id].type))+'</li>')
    used.add(n.kind.replace(/^bind\d+$/,'bind'))
  }
  c.goals.forEach((_,j)=>follow(b.links['t'+j+'.0']))
  return '<details class="origin"><summary>'+category+' · '+source+'</summary>'+
    '<small>'+(b===saved?'通关线路':'参考线路')+'</small><ol>'+steps.join('')+'</ol>'+
    [...used].map(u=>'<div class="dependency"><strong>'+esc(parts[u][0])+'</strong>'+origin(u,i-1)+'</div>').join('')+'</details>'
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

export {shelf,positionTray,fitTray,catalog,drawCatalog,origin,inspectPart,inspectTray}
