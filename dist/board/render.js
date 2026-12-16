import {notation,compact} from './notation.js'
import {scopeColors} from './scope-colors.js'
import {portSymbols,inputLabel,socketLabels,invalidInputs,matchingPorts} from './port-display.js'
import {termIndex} from './term-index.js'
import {obligations} from '../ui/notebook.js'
import {component,parts} from '../core/components.js'
import {componentLabels} from '../course/lessons.js'
import {displayType,negationArrow,assess} from '../core/proof.js'
import {icon,termArt,partArt} from '../assets/art.js'
import {$,all,esc,slotFormula,clamp,textBtn,sidebarHeading} from '../ui/dom.js'
import {session} from '../course/session.js'
import {showTooltip,hideTooltip} from '../ui/tooltip.js'
import {workspace} from './workspace.js'
import {measure,mobileTop,inputRows,overlayHeight,settled,settleBoard,rowOffsets,cards,spaceRows,spaceTerminals,position,applyView,deskSpace} from './layout.js'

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
  const {top,bottom}=workspace.phone?{top:0,bottom:workspace.size.h-100}:deskSpace()
  const width=workspace.size.w-(workspace.phone?18:84)
  const z=clamp(Math.min(width/(x2-x1),(bottom-top)/(y2-y1),reset?1:1.15),.22,2)
  if(workspace.phone){
    workspace.camera.z=clamp(Math.min(z,(workspace.size.h-104)/(y2-mobileTop)),.9,1)
    // Keep a prearranged circuit visible above the bottom controls.
    const preset=session.lesson.start.pos.phone
    if(preset&&nodes.every(el=>preset[el.dataset.id])){
      const available=workspace.size.h-$('controls').offsetHeight-overlayHeight()-14
      workspace.camera.z=Math.min(workspace.camera.z,Math.max(.7,available/(y2-mobileTop)))
    }
    // Fit a single starter row above the tray on short screens.
    if(workspace.trayOpen&&session.board.nodes.length===1&&!Object.keys(session.board.pos.phone||{}).length){
      const trayTop=$('shelf').getBoundingClientRect().top
      const start=$('tools').querySelector('.board-zoom').getBoundingClientRect().bottom+24
      const available=trayTop-start-10
      if(available>0)workspace.camera.z=Math.min(workspace.camera.z,Math.max(.8,available/(y2-mobileTop+13)))
    }
    workspace.camera.y=overlayHeight()-workspace.size.cy-mobileTop*workspace.camera.z
  }else{
    workspace.camera={x:-(x1+x2)*z/2,y:(top+bottom)/2-workspace.size.cy-(y1+y2)*z/2,z}
  }
  workspace.minZoom=workspace.camera.z
  if(workspace.phone)settleBoard()
  applyView()
  draw()
}
const isIn=k=>k.includes('.')
const nodeOf=k=>k.split('.')[0]
const portEl=k=>$('port-'+k)
const portName=k=>portEl(k)?.getAttribute('aria-label')
function boardFormula(value,plain=false){
  value=view.full(value)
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
  const [x,y]=position(id)
  return '<div class="node '+cls+'" id="node-'+id+'" data-id="'+id+'" tabindex="0" style="left:'+x+'px;top:'+y+'px" '+attr+'>'+html+'</div>'
}
const chinese={Nat:'自然数',Bool:'布尔值',Type:'类型宇宙','Type 1':'更高的宇宙',Prop:'命题'}
function portFormula(value){
  value=compact(value)
  if(/^[A-Za-zα-ω][₀-₉0-9]*$/u.test(value))return '<span class="port-symbol">'+esc(value)+'</span>'
  return slotFormula(value)
}
let terms,faces,view
function paintTerms(){
  const pane=$('term-panel')
  pane.hidden=!terms||(workspace.phone&&!workspace.phoneTermsOpen)
  pane.setAttribute('aria-label',workspace.phone?'类型速查':'类型检查')
  const top=(pane.querySelector('.term-list')||pane).scrollTop
  const rows=!pane.hidden?terms.rows.map((r,i)=>
    '<button data-do="highlightTerm:'+i+'" class="term-line'+(r.local?' scoped':'')+'" title="'+boardFormula(r.full+' : '+r.type,true)+'"><b>'+boardFormula(r.term)+'</b><span>:</span><span>'+boardFormula(r.type)+'</span></button>'
  ).join(''):''
  const count=!pane.hidden&&session.lesson.features.backward&&!session.report.pass?obligations(session.report).length:0
  const goals=count?textBtn('obligations','待证 '+count,'wire','goal-list-btn'):''
  pane.innerHTML=workspace.phone||!terms?goals+rows:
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
    const row=terms.rows[i],active=workspace.termFocus===JSON.stringify([row.term,row.type])
    el.setAttribute('aria-pressed',active)
    if(active)for(const k of row.ports)portEl(k)?.classList.add('term-lit')
  })
}
function terminals(){
  const intro=session.lesson.presentation.mode!=='proof',match=session.lesson.presentation.mode==='match'
  return session.task.given.map(({term,type,local,label},i)=>{
    if(label)term=label
    const id='s'+i,role=local?'局部':intro?'项':'已知'
    type=displayType(type)
    const desc=view.full(term+' : '+type)
    const face=intro?'<b>'+esc(term)+'</b>'+(match?'':'<span> : '+esc(type)+'</span>'):'<b>'+portFormula(view.givenLabel(i,faces[id]))+'</b>'
    return tile(id,'<span class="io-badge">'+role+'</span>'+
      (intro?termArt(term,type):'')+'<div class="terminal-text">'+face+'</div>'+
      socket(id,role+' '+(match?term:desc)+' 的输出端口'),'data-io="in" aria-label="'+esc(match?term:desc)+'"','is-source'+(local?' local':''))
  }).join('')+session.task.goals.map(displayType).map((g,i)=>{
    g=view.full(g)
    const id='t'+i,tag=intro?'类型':'目标',r=session.report.results[i]
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text"><b>'+(intro?esc(g):portFormula(g))+'</b>'+
      (intro&&chinese[g]?'<small>'+chinese[g]+'</small>':'')+'</div>'+
      socket(id+'.0',tag+' '+(terms?.names[id+'.0']?view.full(terms.names[id+'.0'])+' : ':'')+g+' 的输入端口')+(session.checked?'<i class="mark">'+icon(r.pass?'check':'close')+'</i>':''),
      'data-io="out" data-goals="'+session.task.goals.length+'" aria-label="'+tag+' '+esc(g)+'"','is-sink'+(session.checked?(r.pass?' pass':' fail'):''))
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
  const {id,kind}=node,v=session.report.values[id]
  const reverse=session.lesson.features.named
  const name=labels.get(id)
  const scope=kind==='bind'?' scope-owner':reverse&&v.scope.size?' scope-body':''
  return tile(id,gateFace(kind,name,id,faces[id],v.msg?'':v.term+' : '+displayType(v.type)),
    'data-assembly-part="gate" aria-label="'+esc(name)+'"','is-part'+scope+' dynamic long')
}
function gateFace(kind,name,id,preview=portSymbols(kind)[0],title=''){
  const d=component(kind,session.task)
  const portAt=(j,s)=>id?(s?socket(id+'.'+j,name+' · '+s+'输入',j,d[3].length):socket(id,name+' 的输出端口')):
    '<span aria-hidden="true" class="port '+(s?'in':'out')+'" style="--offset:'+((j+.5)/(s?d[3].length:1)*100)+'%"></span>'
  function premise(s,j){
    if(!id)return '<span>'+portFormula(portSymbols(kind)[j+1])+portAt(j,s)+'</span>'
    const key=id+'.'+j
    const expanded=kind==='app'&&j===0&&session.report.values[id].rule==='导出矛盾'
    const short=expanded?view.full(negationArrow(session.report.ports[key].type)):inputLabel(session.report,key,faces[key],view.full),text=s+' · '+short
    return '<span class="premise"><b title="'+slotFormula(text,true)+'">'+portFormula(short)+'</b>'+portAt(j,text)+'</span>'
  }
  preview=compact(preview)
  const display=preview.length>70?preview.slice(0,67).replace(/\?[APBxfh]?[₀-₉]*$/u,'')+'…':preview
  const output='<span class="readout" title="'+boardFormula(title,true)+'">'+
    portFormula(display)+'</span>'+portAt(0)
  return '<span class="node-head">'+partArt(d)+'<b>'+esc(name)+'</b></span>'+
    '<span class="labels">'+d[3].map(premise).join('')+'</span>'+
    (id?'<span class="gate-output">'+output+'</span>':output)
}
const localTag=l=>({parameter:'局部输入',assumption:'局部假设',arbitrary:'任取对象'})[l.role]
function renderBoard(priority){
  settled.clear()
  const probe=links=>assess({...session.board,links},session.task)
  const invalid=invalidInputs(session.board,session.report,probe)
  // A wrong argument can bind a type variable before its function constrains it.
  const links={...session.board.links}
  for(const key of invalid)if(session.report.ports[key])delete links[key]
  const expected=invalid.size?probe(links).ports:session.report.ports
  view=notation(session.task,session.report)
  terms=session.lesson.features.named?termIndex(session.task,session.board,session.report,view.full):null
  faces=socketLabels(session.report,expected,view.full)
  labels=componentLabels(session.board.nodes,session.task)
  cards.layoutNodes=session.board.nodes.slice().sort((a,b)=>Number(a.kind==='bind')-Number(b.kind==='bind'))
  cards.localEntries=Object.entries(session.report.locals).filter(([key,l])=>!l.type.startsWith('?')||Object.values(session.board.links).includes(key))
  scopePalette=scopeColors(session.board.nodes,cards.localEntries,scopePalette.byOwner)
  for(const [,l] of cards.localEntries){
    if(l.role!=='parameter')labels.set(l.owner,(l.role==='assumption'?'假设 ':'任取 ')+view.full(l.name))
  }
  const grouped=new Map()
  for(const {id,kind} of session.board.nodes)if(kind==='app'){
    const name=session.report.values[id].rule||parts.app[0]
    if(!grouped.has(name))grouped.set(name,[])
    grouped.get(name).push(id)
  }
  for(const [name,ids] of grouped)ids.forEach((id,i)=>labels.set(id,ids.length>1?name+' '+(i+1):name))
  measure()
  $('board').className='kit-board'+(session.lesson.presentation.mode!=='proof'?' intro':'')+(session.lesson.presentation.mode==='match'?' first':'')
  $('board').style.setProperty('--num',Math.max(workspace.phone?Math.ceil((session.task.given.length+cards.localEntries.length)/inputRows()):session.task.given.length+cards.localEntries.length,session.task.goals.length))
  rowOffsets.clear()
  const localCards=cards.localEntries.map(([id,l])=>{
    const desc=view.full(l.name+' : '+displayType(l.type)),tag=l.role==='assumption'?'假设 '+l.name:localTag(l)
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text">'+portFormula(l.role==='arbitrary'?desc:faces[id])+'</div>'+
      socket(id,tag+' '+desc+' 的输出端口'),'data-io="in" aria-label="'+esc(desc)+'"','is-source local scope-local')
  }).join('')
  $('pieces').innerHTML=terminals()+localCards+session.board.nodes.map(unit).join('')
  mountPorts(expected)
  workspace.invalidInputs=invalid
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
// layout anchors on the cards, with interactive sockets in a separate layer.
let sockets=[]
function mountPorts(expected){
  const layer=$('ports')
  layer.replaceChildren()
  sockets=all('button.port',$('pieces')).map(button=>{
    if(!workspace.phone&&session.board.links[button.dataset.port]){
      button.removeAttribute('title')
      button.classList.add('detachable')
      button.innerHTML=icon('detach',19)
    }
    const key=button.dataset.port
    const premise=session.report.ports[key]
    if(premise&&!premise.connected&&!/[?…]/u.test(premise.type)&&!/[□◇…]/u.test(faces[key]))button.classList.add('awaiting')
    const type=key.startsWith('t')?session.task.goals[+nodeOf(key).slice(1)]:
      isIn(key)?expected[key].type:session.report.values[key].type
    const arrow=negationArrow(type)
    const local=session.report.locals[key]
    const given=key.startsWith('s')&&session.task.given[+key.slice(1)]
    const term=local?.name||(given&&session.lesson.presentation.mode==='proof'?given.term:'')
    if(arrow||term||/[∀∃]/.test(type)){
      const text=(term?term+' : ':'')+displayType(type)+(arrow?' ≡ '+arrow:'')
      const explanation=terms?terms.slots(view.full(text)):view.full(text)
      if(arrow)button.dataset.negation='true'
      const label=button.parentElement.closest('.is-source,.is-sink')||button.parentElement.querySelector('.readout,.premise > b')
      for(const el of [button,label]){
        if(!el)continue
        el.dataset.typeTip=explanation
        el.removeAttribute('title')
      }
      button.setAttribute('aria-description',explanation)
    }
    const anchor=document.createElement('span')
    anchor.className=button.className+' port-anchor'
    anchor.style.cssText=button.style.cssText
    anchor.setAttribute('aria-hidden','true')
    const result=button.parentElement.querySelector(':scope > .readout')
    if(result&&!button.dataset.typeTip)button.setAttribute('aria-description',result.title||result.textContent)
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
  return centers
}
function point(k){
  const el=portEl(k).getBoundingClientRect(),origin=$('world').getBoundingClientRect()
  return [(el.left+el.width/2-origin.left)/workspace.camera.z,(el.top+el.height/2-origin.top)/workspace.camera.z]
}
function curve([x,y],[u,v]){
  const dx=workspace.phone?0:Math.abs(x-u)*.51
  const dy=workspace.phone?Math.abs(y-v)*.51:0
  const d='M'+x+' '+y+' C'+[x+dx,y+dy,u-dx,v-dy,u,v].join(' ')
  // Reverse wires bend past both sockets. Bound the full control polygon plus the halo.
  const left=Math.min(x,u-dx)-6,top=Math.min(y,v-dy)-6
  const right=Math.max(u,x+dx)+6,bottom=Math.max(v,y+dy)+6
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
  const centers=positionPorts()
  const svg=[]
  const lit=new Set()
  const pairs=Object.entries(session.board.links)
  for(const [input,output] of pairs){
    const active=(!workspace.port&&workspace.sel&&(workspace.sel===output||workspace.sel===nodeOf(input)))||hover===output||hover===input||workspace.port===output||workspace.port===input
    if(active){lit.add(input);lit.add(output)}
    const start=centers.get(output),end=centers.get(input),{d,bounds}=curve(start,end)
    const fail=session.checked&&input.startsWith('t')&&!session.report.results[+input[1]].pass
    const c=fail?'var(--fail)':wireColor(output)
    svg.push(maskedWire(svg.length,start,end,bounds,
      `<g class="wire ${active?'lit':''}" style="color:${c}"><path class="halo" d="${d}"/><path class="lead" d="${d}"/></g>`))
  }
  if(ghost&&workspace.port){
    const start=centers.get(workspace.port)
    const {d,bounds}=isIn(workspace.port)?curve(ghost,start):curve(start,ghost)
    svg.push(maskedWire(svg.length,start,ghost,bounds,`<path class="ghost" d="${d}"/>`,!!hover))
  }
  $('wires').classList.toggle('focus-wires',lit.size>0)
  $('wires').innerHTML=svg.join('')
  for(const el of all('.port',$('ports'))){
    const k=el.dataset.port,src=isIn(k)?session.board.links[k]:k
    el.style.setProperty('--wire',src?wireColor(src):'var(--w0)')
    el.classList.toggle('connected',isIn(k)?!!src:pairs.some(([,s])=>s===k))
    el.classList.toggle('armed',k===workspace.port)
    el.classList.toggle('lit',lit.has(k)&&!el.classList.contains('unmatched'))
    el.setAttribute('aria-pressed',String(k===workspace.port))
  }
}
function refresh(){
  if(workspace.port&&!portEl(workspace.port))workspace.port=null
  if(workspace.sel&&!$('node-'+workspace.sel))workspace.sel=null
  for(const n of all('.node',$('pieces')))n.classList.toggle('selected',n.dataset.id===workspace.sel)
  // Resolve candidates once per selection, outside pointer-move redraws.
  const selected=workspace.port
  const source=selected&&portEl(selected)
  if(source?.dataset.negation)showTooltip(source)
  else hideTooltip()
  const matches=selected&&!workspace.phone
    ?new Set(matchingPorts(session.board,session.task,selected,sockets.map(({button})=>button.dataset.port)))
    :null
  for(const {button} of sockets){
    const k=button.dataset.port
    const possible=matches?matches.has(k):!!selected&&isIn(k)!==isIn(selected)&&nodeOf(k)!==nodeOf(selected)
    button.classList.toggle('possible',possible)
    button.classList.toggle('unmatched',!!matches&&k!==selected&&!possible)
  }
  draw()
  const node=session.board.nodes.find(n=>n.id===workspace.sel)
  if(!node||workspace.moveTarget!==workspace.sel)workspace.moveTarget=null
  $('board').classList.toggle('placing',!!workspace.moveTarget)
  $('selection').innerHTML=workspace.phone&&workspace.port?'<div class="choice"><span>'+slotFormula(portEl(workspace.port).dataset.label)+'</span>'+textBtn('ports','选择另一端','wire','')+'</div>':
    node?'<div class="choice inspect-choice">'+textBtn('inspect','详情','info','')+'</div><div class="choice"><b>'+esc(labels.get(workspace.sel))+'</b>'+(node.kind==='subst'&&(session.report.values[workspace.sel].sites?.count>1||node.positions)?textBtn('positions','替换位置','replace',''):'')+textBtn('move','移动','move','','aria-pressed="'+!!workspace.moveTarget+'"')+(session.lesson.deletable?'<i class="sep"></i>'+textBtn('remove','删除','delete',''):'')+'</div>':''
}

export {fit,isIn,nodeOf,portName,boardFormula,portFormula,terms,paintTerms,highlightTerms,labels,scopePalette,gateFace,renderBoard,point,draw,refresh}
