import {notationKey} from './notation-key.js'
import {replacementRows} from './replacements.js'
import {mathText} from './math-text.js'
import {portGlyph} from './port-pattern.js'
import {drawPortFormulas} from './port-glyphs.js'
import {notation,compact} from './notation.js'
import {scopeColors} from './scope-colors.js'
import {markCase} from '../ui/case-picker.js'
import {stopReplay} from '../ui/case-replay.js'
import {readings,constructionReports} from '../ui/experiment.js'
import {portSymbols,inputLabel,portDetail,joinChoices,socketLabels,pendingTerm} from './port-display.js'
import {portState,matchingPorts,stateLabels} from './port-state.js'
import {visibleLocals,termIndex,slotIndex} from './term-index.js'
import {component,parts} from '../core/components.js'
import {componentLabels} from '../course/lessons.js'
import {displayType,negationArrow} from '../core/proof.js'
import {icon,termArt,partArt} from '../assets/art.js'
import {$,all,esc,formulaMarkup,rewriteMarkup,slotFormula,clamp,textBtn,sidebarHeading} from '../ui/dom.js'
import {session,hardMode} from '../course/session.js'
import {showTooltip,hideTooltip,setFormulaTip} from '../ui/tooltip.js'
import {workspace} from './workspace.js'
import {terminalColumns} from './flow.js'
import {cable} from './wire-shape.js'
import {measure,mobileTop,minZoom,overlayHeight,settleBoard,cards,applyView,deskSpace,maxZoom,boardBounds,shareGeometry} from './layout.js'

function fit(reset=false){
  if(workspace.phone){
    const z=minZoom()
    workspace.camera={x:0,y:overlayHeight()-workspace.size.cy-mobileTop*z,z}
    settleBoard()
  }else{
    let {left:x1,right:x2,top:y1,bottom:y2,hasSource}=boardBounds()
    const {width,top,bottom}=deskSpace()
    // Without premises, keep the empty input side in the fitted frame.
    if(!hasSource)x1=Math.min(x1,-Math.min(width/2,x2))
    const z=clamp(Math.min(width/(x2-x1),(bottom-top)/(y2-y1),reset?1:1.15),.08,2)
    workspace.camera={x:-(x1+x2)*z/2,y:(top+bottom)/2-workspace.size.cy-(y1+y2)*z/2,z}
  }
  applyView()
  workspace.map.fitted(workspace.camera.z)
  draw()
}
// Wheel and pinch all use the same bounds and reflow the same rows.
export function zoom(factor,dx=0,dy=0,base=workspace.camera,startX=dx,startY=dy){
  const z=clamp(base.z*factor,minZoom(),maxZoom())
  const previous=workspace.camera
  const reflow=workspace.phone&&z!==previous.z
  workspace.camera={x:dx+(base.x-startX)*z/base.z,y:dy+(base.y-startY)*z/base.z,z}
  if(reflow&&!settleBoard()){
    workspace.camera=previous
    settleBoard()
  }
  applyView()
  if(reflow)draw()
  workspace.map.zoom(base.z,factor)
}
const isIn=k=>k.includes('.')
const nodeOf=k=>k.split('.')[0]
const portEl=k=>$('port-'+k)
const portName=k=>portEl(k)?.getAttribute('aria-label')
function boardFormula(value,plain=false,key){
  value=view.full(value,key)
  return slotFormula(terms?terms.slots(value):value,plain)
}
function socket(k,title,i=0,n=1){
  const input=isIn(k)
  const pos=(i+.5)/n*100
  if(terms)title=terms.slots(title)
  const plain=slotFormula(title,true)
  return '<button class="port '+(input?'in':'out')+'" data-label="'+esc(title)+'" aria-label="'+plain+'" data-port="'+k+'" id="port-'+k+'" style="--offset:'+pos+'%" title="'+plain+'"></button>'
}
function tile(id,html,attr='',cls=''){
  return '<div class="node '+cls+'" id="node-'+id+'" data-id="'+id+'" tabindex="0" '+attr+'>'+html+'</div>'
}
function shownSymbols(kind){
  const symbols=portSymbols(kind,session.task)
  return session.task.laws?.[kind]?symbols.map(s=>view.full(s)):symbols
}
export function ruleFormula(kind){
  const [out,...inputs]=shownSymbols(kind)
  return '<code>'+slotFormula((inputs.length?inputs.join('，')+' ⊢ ':'')+out)+'</code>'
}
const chinese={Nat:'自然数',Int:'整数',String:'字符串',Bool:'布尔值',Type:'类型宇宙','Type 1':'更高的宇宙',Prop:'命题'}
function portFormula(value){
  value=compact(value)
  if(/^[A-Za-zα-ω][₀-₉0-9]*$/u.test(value))return '<span class="port-symbol">'+slotFormula(value)+'</span>'
  return slotFormula(value)
}
let terms,faces,choices,view
function paintTerms(){
  const pane=$('term-panel')
  pane.hidden=!terms||(workspace.phone&&!workspace.phoneTermsOpen)
  pane.setAttribute('aria-label',workspace.phone?'类型速查':'类型检查')
  const top=(pane.querySelector('.term-list')||pane).scrollTop
  const rows=!pane.hidden?terms.rows.map((r,i)=>{
    const key=r.ports.values().next().value
    // Reuse the unfinished expression shown on the card, including its argument numbers.
    const face=faces[key]
    const pending=r.term.startsWith('?')&&pendingTerm(face,view.full(displayType(r.type),key))
    // Generated proof numbers already refer to this board's sources.
    // Renaming them again could confuse an h₂ with a local Lean binder.
    const proof=view.proofs.get(key)===r.term
    const term=pending?slotFormula(pending):proof?esc(r.term):boardFormula(r.term)
    const title=pending?slotFormula(face,true):proof?r.term+' : '+boardFormula(r.type,true,key):boardFormula(r.full+' : '+r.type,true,key)
    const wide=!pending&&!proof&&[...view.full(r.term)].length>12
    return '<button data-do="highlightTerm:'+i+'" class="term-line'+(wide?' long-name':'')+(r.local?' scoped':'')+'" title="'+title+'"><b>'+term+'</b><span>:</span><span>'+boardFormula(r.type,false,key)+'</span></button>'
  }).join(''):''
  const key=terms&&!pane.hidden?notationKey(session.task):[]
  const reference=rows+(key.length?'<div class="notation-key">'+key.map(t=>'<code>'+slotFormula(t)+'</code>').join('')+'</div>':'')
  pane.innerHTML=workspace.phone||!terms?reference:
    sidebarHeading('类型检查','terms')+
    '<div id="term-list" class="term-list">'+reference+'</div>'
  const list=pane.querySelector('.term-list')||pane
  list.scrollTop=top
  highlightTerms()
}
function highlightTerms(){
  for(const el of all('.term-lit',$('ports')))el.classList.remove('term-lit')
  if($('term-panel').hidden)return
  all('.term-line',$('term-panel')).forEach((el,i)=>{
    const row=terms.rows[i],active=workspace.termFocus===JSON.stringify([row.term,row.type])
    el.setAttribute('aria-pressed',active)
    if(active)for(const k of row.ports)portEl(k)?.classList.add('term-lit')
  })
}
// Reserve one grid cell for all sample values. On a short screen, reclaim
// the row while the case panel is closed. Switching samples stays stable.
const compactReadings=()=>workspace.phone&&innerHeight<610
export function syncReadings(){
  if(compactReadings()){
    renderBoard()
    applyView()
  }else paintReadings()
}
function prepareReadings(report){
  if(compactReadings()&&!workspace.casesOpen)return
  const samples=readings(session.lesson,report)
  if(!samples.length)return
  for(const card of all('.node',$('pieces'))){
    const values=new Set(samples.map(s=>s.current.get(card.dataset.id)))
    values.delete(undefined)
    if(!values.size)continue
    const field=card.querySelector('.terminal-text,.readout')
    const stack=document.createElement('span')
    stack.className='reading-space'
    stack.innerHTML=[...values].map(v=>'<span data-value="'+esc(v)+'">'+formulaMarkup(v)+'</span>').join('')
    field.append(stack)
  }
  // Center the formula in the space shared with the hidden reading.
  const shifts=all('.reading-space',$('pieces')).map(el=>[el.parentElement,el.offsetHeight/2])
  for(const [field,shift] of shifts)field.style.setProperty('--reading-shift',shift+'px')
  paintReadings()
}
export function paintReadings(){
  const {lesson,task,report,caseIndex}=session
  const index=task.workshop||lesson.taskKind==='definition'?caseIndex:0
  const active=workspace.casesOpen?readings(lesson,report)[index]?.current:null
  for(const stack of all('.reading-space',$('pieces'))){
    const value=active?.get(stack.closest('.node').dataset.id)
    for(const item of stack.children)item.classList.toggle('card-reading',item.dataset.value===value)
  }
}
function terminals(task,report){
  const intro=session.lesson.presentation.mode==='match'
  return task.given.map(({term,type,local,label,trial,constant,origins,blocked,reference},i)=>{
    term=mathText(label||term)
    const id='s'+i,role=trial?'可检验':local?'局部':intro?'项':origins?(blocked?'待补':reference?'参考':'成果'):task.symbols&&!constant?'前提':'已知'
    labels.set(id,task.given.length>1?'输入 '+(i+1):'输入')
    const desc=intro?term:view.givenLabel(i,faces[id])
    const hint=task.symbols&&label?'<span class="fact-label">'+esc(label)+'</span>':''
    const description=hint&&!intro?label+' '+desc:desc
    const face=intro?'<b>'+esc(term)+'</b>':hint+'<b>'+portFormula(desc)+'</b>'
    return tile(id,'<span class="io-badge">'+role+'</span>'+
      (intro?termArt(task.given[i].term,type,task.given):'')+'<div class="terminal-text">'+face+'</div>'+
      socket(id,role+' '+description+' 的输出端口'),'data-io="in" aria-label="'+esc(mathText(description))+'"','is-source'+(local?' local':''))
  }).join('')+task.goals.map((_,i)=>{
    const g=view.goalLabel(i)
    const id='t'+i,tag=intro?'类型':'目标',r=report.results[i]
    labels.set(id,task.goals.length>1?'输出 '+(i+1):'输出')
    const showResult=session.checked&&(!hardMode()||session.report.pass)&&(r.pass||!workspace.wiring.invalid.size)
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text"><b>'+(intro?esc(mathText(g)):portFormula(g))+'</b>'+
      (intro&&chinese[g]?'<small>'+chinese[g]+'</small>':'')+'</div>'+
      socket(id+'.0',tag+' '+(terms?.names[id+'.0']&&!task.goalTerms[i]?(view.proofs.get(session.board.links[id+'.0'])??view.full(terms.names[id+'.0']))+' : ':'')+g+' 的输入端口')+(showResult?'<i class="mark">'+icon(r.pass?'check':'close')+'</i>':''),
      'data-io="out" aria-label="'+tag+' '+esc(mathText(g))+'"','is-sink'+(showResult?(r.pass?' pass':' fail'):''))
  }).join('')
}
let labels,scopePalette={byOwner:new Map(),byLocal:new Map()}
function markScopes(){
  const mark=(id,hue)=>{
    const node=$('node-'+id)
    node.style.setProperty('--scope-hue',hue)
    node.classList.add('scope-colored')
  }
  for(const [id,l] of cards.localEntries){
    const hue=scopePalette.byLocal.get(id)
    mark(id,hue)
    mark(l.owner,hue)
  }
  for(const node of all('.scope-body',$('pieces'))){
    const {scope}=session.report.values[node.dataset.id]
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
  const {id,kind}=node,v=workspace.wiring.expected.values[id]
  const reverse=session.lesson.features.named
  const name=labels.get(id)
  const scope=kind==='bind'?' scope-owner':reverse&&v.scope.size?' scope-body':''
  return tile(id,gateFace(kind,name,id,faces[id]),
    'data-assembly-part="gate" aria-label="'+esc(name)+'"','is-part'+scope+' dynamic long')
}
export function alternatives(items){
  return joinChoices(items,item=>'<span class="formula-choice">'+item+'</span>','<span class="choice-slash">/</span>')
}
export function choiceFormula(key,text=faces[key],format=slotFormula){
  return key&&choices[key]?alternatives(choices[key].map(item=>format(item))):format(text)
}
function gateFace(kind,name,id,preview,draft=false){
  const d=component(kind,session.task)
  const symbols=(!id||draft)&&shownSymbols(kind)
  preview??=symbols[0]
  const portAt=(j,s)=>id&&!draft?(s?socket(id+'.'+j,name+' · '+s+'输入',j,d[3].length):socket(id,name+' 的输出端口')):
    '<span aria-hidden="true" class="port '+(s?'in':'out')+'" style="--offset:'+((j+.5)/(s?d[3].length:1)*100)+'%"></span>'
  function premise(s,j){
    if(!id)return '<span>'+portFormula(symbols[j+1])+portAt(j,s)+'</span>'
    const key=id+'.'+j
    const expanded=!draft&&kind==='app'&&j===0&&workspace.wiring.expected.values[id].rule==='导出矛盾'
    const short=draft?symbols[j+1]:expanded?view.full(negationArrow(workspace.wiring.expected.ports[key].type)):faces[key]
    const text=s+' · '+(!draft&&choices[key]?choices[key].join(' 或 '):short)
    const branch=kind==='choose'?'<small>'+(j?'𝟙':'𝟘')+' 时</small>':''
    return '<span class="premise">'+branch+'<b>'+choiceFormula(!draft&&key,short,portFormula)+'</b>'+portAt(j,text)+'</span>'
  }
  let content=choiceFormula(!draft&&id,preview,portFormula)
  if(id&&!draft&&kind==='probe'){
    const detail=workspace.wiring.expected.values[id].detail
    if(detail)content+='<span class="trial-detail">'+esc(detail)+'</span>'
  }
  let rewrite=''
  if(id&&!draft&&kind==='subst'){
    const {expected,links}=workspace.wiring,connected=Object.values(links).includes(id)
    const value=expected.values[id]
    const rows=replacementRows(expected,id,connected,view.full)
    if(rows.length){
      content=alternatives(rows.map(rewriteMarkup))
      rewrite=rows.map(row=>row.map(t=>t.text).join('')).join(' 或 ')
    }
    else if((!connected||value.sites?.pending)&&value.sites?.count>3)content='点「替换位置」查看全部结果'
    else if(value.empty&&value.id!==id&&expected.values[value.id]?.sites?.pending)
      content+='<span class="trial-detail">待上一步确定替换位置</span>'
  }
  const output='<span class="readout"'+(rewrite?' data-rewrite="'+esc(rewrite)+'"':'')+'>'+content+'</span>'+portAt(0)
  return '<span class="node-head">'+partArt(d)+'<b>'+esc(name)+'</b></span>'+
    '<span class="labels">'+d[3].map(premise).join('')+'</span>'+
    (id?'<span class="gate-output">'+output+'</span>':output)
}
export function draftGate(kind,id){
  const name=componentLabels([...session.board.nodes,{kind,id}],session.task).get(id)
  const el=document.createElement('div')
  el.className='node is-part dynamic long'
  el.id='floating'
  el.dataset.assemblyPart='gate'
  el.setAttribute('aria-hidden','true')
  el.style.setProperty('--wire',wireColor(id))
  el.innerHTML=gateFace(kind,name,id,undefined,true)
  $('board').append(el)
  if(!workspace.phone)drawPortFormulas(el)
  return el
}
const localTag=l=>({parameter:'局部输入',assumption:'假设',arbitrary:'任取对象'})[l.role]
function renderFaces(task,report){
  workspace.wiring=portState(session.board,task,report,hardMode())
  const {expected,links}=workspace.wiring
  view=notation(task,expected)
  cards.localEntries=visibleLocals(expected,session.board.links)
  terms=session.lesson.features.named?termIndex(task,{...session.board,links},expected,view.visible,cards.localEntries,view):null
  choices={}
  faces=socketLabels(expected,view.full,view.visible,terms?.names,choices)
  for(const [key,port] of Object.entries(expected.ports)){
    if(task.showTerms||port.itemIndex&&portGlyph(expected.ir,...key.split('.'))==='◎')
      faces[key]=inputLabel(expected,key,faces[key],view.full)
  }
  labels=componentLabels(session.board.nodes,task)
  for(const [,l] of cards.localEntries){
    if(l.role!=='parameter')labels.set(l.owner,(l.role==='assumption'?'假设 ':'任取 ')+view.full(l.name))
  }
  const grouped=new Map()
  for(const {id,kind} of session.board.nodes)if(kind==='app'){
    const name=workspace.wiring.expected.values[id].rule||parts.app[0]
    if(!grouped.has(name))grouped.set(name,[])
    grouped.get(name).push(id)
  }
  for(const [name,ids] of grouped)ids.forEach((id,i)=>labels.set(id,ids.length>1?name+' '+(i+1):name))
  const {inputs,outputs}=terminalColumns(expected.ir)
  $('board').style.setProperty('--inputs',inputs)
  $('board').style.setProperty('--outputs',outputs)
  const localCards=cards.localEntries.map(([id,l])=>{
    const desc=slotIndex()(view.full(l.name+' : '+displayType(l.type))),tag=localTag(l)
    labels.set(id,tag+' '+view.full(l.name))
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text">'+portFormula(l.role==='parameter'?faces[id]:desc)+'</div>'+
      socket(id,tag+' '+desc+' 的输出端口'),'data-io="in" aria-label="'+esc(mathText(desc))+'"','is-source local scope-local')
  }).join('')
  $('pieces').innerHTML=terminals(task,report||expected)+localCards+session.board.nodes.map(unit).join('')
  prepareReadings(report||expected)
}
// Different construction examples can put longer labels on the same cards.
// Measure each version before painting, leaving the selected example mounted.
function renderExamples(){
  const {lesson,task,report}=session
  if(lesson.taskKind!=='construction'||lesson.cases.length===1)return renderFaces(task,report)
  const sizes=new Map()
  const reports=constructionReports(lesson,session.board,task,report)
  for(const other of [...lesson.cases.filter(c=>c!==task),task]){
    renderFaces(other,reports.get(other))
    for(const el of $('pieces').children){
      const id=el.dataset.id,old=sizes.get(id),style=getComputedStyle(el)
      sizes.set(id,{
        w:Math.max(old?.w||0,Math.ceil(parseFloat(style.width))),
        h:Math.max(old?.h||0,Math.ceil(parseFloat(style.height)))
      })
    }
  }
  for(const el of $('pieces').children){
    const {w,h}=sizes.get(el.dataset.id)
    el.style.width=w+'px'
    el.style.minHeight=h+'px'
  }
}
function renderBoard(priority){
  const previousSize=workspace.size
  measure()
  $('board').className='kit-board'+(session.lesson.presentation.mode==='match'?' intro':'')
  renderExamples()
  scopePalette=scopeColors(session.board.nodes,cards.localEntries,scopePalette.byOwner)
  const {expected,invalid}=workspace.wiring
  mountPorts(expected,invalid)
  if(!workspace.phone)drawPortFormulas($('pieces'))
  for(const key of invalid)portEl(key)?.setAttribute('aria-invalid','true')
  markScopes()
  paintTerms()
  if(!settleBoard(priority))return false
  workspace.map.invalidate()
  // Refit on a new viewport width. A retracting mobile browser bar must
  // preserve the reading position within a long vertical circuit.
  if(previousSize&&previousSize.w!==workspace.size.w&&!workspace.gesture)fit(true)
  else if(previousSize?.h!==workspace.size.h)applyView()
  refresh()
  return true
}
// A transformed card creates its own stacking context. Keep the responsive
// layout anchors on the cards, with interactive sockets in a separate layer.
let sockets=[]
function mountPorts(expected,invalid){
  const slots=terms?.slots||slotIndex()
  const layer=$('ports')
  layer.replaceChildren()
  sockets=all('button.port',$('pieces')).map(button=>{
    if(!workspace.phone&&session.board.links[button.dataset.port]){
      button.removeAttribute('title')
      button.classList.add('detachable')
      button.innerHTML=icon('detach',19)
    }
    const key=button.dataset.port
    const state=workspace.wiring.states[key]
    if(state==='awaiting')button.classList.add('awaiting')
    if(session.lesson.presentation.mode!=='match'||!key.startsWith('s')){
      const port=isIn(key)?expected.ports[key]:expected.values[key]
      const type=key.startsWith('t')?session.task.goals[+nodeOf(key).slice(1)]:port.type
      const src=isIn(key)?session.board.links[key]:key
      const value=invalid.has(key)?null:expected.values[src]
      const {text,negation}=portDetail(value,type,expected.ports[key],text=>text===value?.term&&view.proofs.has(src)?view.proofs.get(src):view.full(text,key),slots,faces[key],portGlyph(expected.ir,...key.split('.')))
      const status=stateLabels[state]||(port?.suggestions?'代换预览':'')
      const prefix=status?status+' · ':''
      const explanation=prefix+text
      const label=button.parentElement.querySelector('.terminal-text,.readout,.premise > b')
      const rewrite=label.querySelector('u')
      const tip=rewrite?label.dataset.rewrite:choices[key]?prefix+choices[key].join(' 或 '):explanation
      setFormulaTip(label,tip,rewrite?label.innerHTML:choices[key]?esc(prefix)+choiceFormula(key):null)
      if(negation){
        button.dataset.negation='true'
        button.dataset.typeTip=explanation
        button.removeAttribute('title')
      }
      button.setAttribute('aria-description',slotFormula(tip,true))
    }
    const anchor=document.createElement('span')
    anchor.className=button.className+' port-anchor'
    anchor.dataset.socket=key
    anchor.style.cssText=button.style.cssText
    anchor.setAttribute('aria-hidden','true')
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
    centers.set(button.dataset.port,[(r.left+r.width/2-origin.left)/workspace.camera.z,(r.top+r.height/2-origin.top)/workspace.camera.z])
  }
  for(const {button,owner} of sockets){
    const [x,y]=centers.get(button.dataset.port)
    button.classList.toggle('moving',owner.classList.contains('moving'))
    button.style.left=x+'px'
    button.style.top=y+'px'
  }
  shareGeometry(centers)
  return centers
}
function point(k){
  const el=portEl(k).getBoundingClientRect(),origin=$('world').getBoundingClientRect()
  return [(el.left+el.width/2-origin.left)/workspace.camera.z,(el.top+el.height/2-origin.top)/workspace.camera.z]
}
function curve(a,b,boxes=[]){
  const segments=cable(a,b,workspace.phone,boxes)
  const d='M'+a.join(' ')+' C'+segments.map(c=>c.join(' ')).join(' ')
  // Bound the full control polygon and the halo, including reverse leads.
  let left=a[0]-6,right=a[0]+6,top=a[1]-6,bottom=a[1]+6
  for(const c of segments)for(let i=0;i<6;i+=2){
    left=Math.min(left,c[i]-6);right=Math.max(right,c[i]+6)
    top=Math.min(top,c[i+1]-6);bottom=Math.max(bottom,c[i+1]+6)
  }
  const bounds=`x="${left}" y="${top}" width="${right-left}" height="${bottom-top}"`
  return {d,bounds}
}
const tone=id=>id[0]==='s'?(+id.slice(1)%6):(+id.slice(1)+3)%6
function wireColor(id){
  const hue=scopePalette.byLocal.get(id)
  return hue==null?'var(--w'+tone(id)+')':'hsl('+hue+' 55% var(--scope-light))'
}
// Cut out only the 22px sockets this wire actually connects to.
function maskedWire(index,[x,y],[u,v],bounds,content,snapped=true){
  const id='wire-mask-'+index
  const hole=(cx,cy)=>`<circle cx="${cx}" cy="${cy}" r="11" fill="black"/>`
  return `<mask id="${id}" maskUnits="userSpaceOnUse" ${bounds}><rect ${bounds} fill="white"/>${hole(x,y)}${snapped?hole(u,v):''}</mask>`+
    `<g mask="url(#${id})">${content}</g>`
}
function draw(ghost=null,hover=''){
  const boxes=Array.from($('pieces').children,el=>({x:parseFloat(el.style.left),
    y:parseFloat(el.style.top),w:el.offsetWidth,h:el.offsetHeight}))
  const centers=positionPorts()
  const svg=[],focus=[]
  const lit=new Set()
  const pairs=Object.entries(session.board.links)
  for(const [input,output] of pairs){
    const active=(!workspace.port&&workspace.sel&&(workspace.sel===output||workspace.sel===nodeOf(input)))||hover===output||hover===input||workspace.port===output||workspace.port===input
    if(active){lit.add(input);lit.add(output)}
    const start=centers.get(output),end=centers.get(input),{d,bounds}=curve(start,end,boxes)
    const c=wireColor(output)
    const line=`<g class="wire ${active?'lit':''}" style="color:${c}"><path class="halo" d="${d}"/><path class="lead" d="${d}"/></g>`
    svg.push(maskedWire(svg.length,start,end,bounds,line))
    if(active)focus.push(maskedWire('focus-'+focus.length,start,end,bounds,line))
  }
  if(ghost&&workspace.port){
    const start=centers.get(workspace.port)
    const {d,bounds}=isIn(workspace.port)?curve(ghost,start,boxes):curve(start,ghost,boxes)
    focus.push(maskedWire('ghost',start,ghost,bounds,`<path class="ghost" d="${d}"/>`,!!hover))
  }
  $('wires').classList.toggle('focus-wires',lit.size>0)
  $('wires').innerHTML=svg.join('')
  $('wire-focus').innerHTML=focus.join('')
  for(const el of all('.port',$('ports'))){
    const k=el.dataset.port,src=isIn(k)?session.board.links[k]:k
    el.style.setProperty('--wire',src?wireColor(src):'var(--w0)')
    el.classList.toggle('connected',isIn(k)?!!src:pairs.some(([,s])=>s===k))
    el.classList.toggle('armed',k===workspace.port)
    el.classList.toggle('lit',lit.has(k)&&!el.classList.contains('unmatched'))
    el.setAttribute('aria-pressed',String(k===workspace.port))
  }
}
// Only the rim and letter receive pointer events. The middle of the
// frame belongs to the card, so selection and dragging remain available.
function watchFrame(card,name){
  if(card.dataset.watch===name)return
  card.querySelector('.watch-frame')?.remove()
  if(!name){delete card.dataset.watch;return}
  card.dataset.watch=name
  const frame=document.createElement('button')
  frame.type='button'
  frame.className='watch-frame'
  frame.dataset.do='unwatch:'+card.dataset.id
  frame.setAttribute('aria-label','取消观察 '+name)
  frame.innerHTML='<span class="watch-label">'+esc(name)+'</span>'
  card.append(frame)
}
function refresh(){
  if(workspace.port&&!portEl(workspace.port))workspace.port=null
  stopReplay()
  if(workspace.selectedCase){
    if(!workspace.casesOpen)workspace.sel=null
  }else if(workspace.sel&&!$('node-'+workspace.sel))workspace.sel=null
  if(workspace.casesOpen)markCase($('case-panel'),workspace.selectedCase)
  for(const n of all('.node',$('pieces'))){
    n.classList.toggle('selected',n.dataset.id===workspace.sel)
    watchFrame(n,workspace.casesOpen?workspace.watched.get(n.dataset.id):undefined)
  }
  // Resolve candidates once per selection, outside pointer-move redraws.
  const selected=workspace.port
  const source=selected&&portEl(selected)
  if(source?.dataset.negation)showTooltip(source)
  else hideTooltip()
  const matches=selected
    ?new Set(matchingPorts(session.board,session.task,selected,sockets.map(({button})=>button.dataset.port),hardMode()))
    :null
  for(const {button} of sockets){
    const k=button.dataset.port
    const possible=matches?matches.has(k):!!selected&&isIn(k)!==isIn(selected)&&nodeOf(k)!==nodeOf(selected)
    button.classList.toggle('possible',possible)
    button.classList.toggle('unmatched',!!matches&&k!==selected&&!possible)
  }
  draw()
  const id=workspace.sel
  if(workspace.moveTarget!==id)workspace.moveTarget=null
  $('board').classList.toggle('placing',!!workspace.moveTarget)
  const selection=$('selection')
  if(workspace.phone&&workspace.port){
    selection.innerHTML='<div class="choice"><span>'+slotFormula(portEl(workspace.port).dataset.label)+'</span>'+textBtn('ports','选择另一端','wire','')+'</div>'
  }else if(workspace.selectedCase){
    selection.innerHTML='<div class="choice"><b>案例 '+(session.caseIndex+1)+'</b>'+
      textBtn('case-detail','详情','info','')+textBtn('case-replay','观察','eye','','aria-pressed="false"')+'</div>'
  }else if(id){
    const node=session.board.nodes.find(n=>n.id===id)
    const inspect=textBtn('inspect','详情','info','')
    const observe=session.lesson.taskKind==='proof'&&!session.task.workshop?'':
      textBtn('observe','观察','eye','','aria-controls="case-panel" aria-pressed="'+workspace.watched.has(id)+'"')
    const replace=node?.kind==='subst'&&(session.report.values[node.id].sites?.count>1||node.positions)
    selection.innerHTML='<div class="choice"><b>'+esc(labels.get(id))+'</b>'+inspect+observe+
      (replace?textBtn('positions','替换位置','replace',''):'')+
      textBtn('move','移动','move','','aria-pressed="'+!!workspace.moveTarget+'"')+
      (node&&session.lesson.deletable?'<i class="sep"></i>'+textBtn('remove','删除','delete',''):'')+'</div>'
  }else selection.replaceChildren()
}

export {fit,isIn,nodeOf,portName,boardFormula,portFormula,terms,paintTerms,highlightTerms,labels,scopePalette,gateFace,renderBoard,point,draw,refresh}
