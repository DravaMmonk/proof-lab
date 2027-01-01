import {replacementRows} from './replacements.js'
import {mathText} from './math-text.js'
import {portGlyph} from './port-pattern.js'
import {notation,compact} from './notation.js'
import {portSymbols,inputLabel,joinChoices,socketLabels} from './port-display.js'
import {portState} from './port-state.js'
import {visibleLocals,termIndex,slotIndex} from './term-index.js'
import {component,parts} from '../core/components.js'
import {componentLabels} from '../course/lessons.js'
import {displayType,negationArrow} from '../core/proof.js'
import {icon,termArt,partArt} from '../assets/art.js'
import {esc,rewriteMarkup,slotFormula} from '../ui/dom.js'

function socket(terms,k,title,i=0,n=1){
  const input=k.includes('.')
  const pos=(i+.5)/n*100
  if(terms)title=terms.slots(title)
  const plain=slotFormula(title,true)
  return '<button class="port '+(input?'in':'out')+'" data-label="'+esc(title)+'" aria-label="'+plain+'" data-port="'+k+'" id="port-'+k+'" style="--offset:'+pos+'%" title="'+plain+'"></button>'
}
function tile(id,html,attr='',cls=''){
  return '<div class="node '+cls+'" id="node-'+id+'" data-id="'+id+'" tabindex="0" '+attr+'>'+html+'</div>'
}
export function shownSymbols(task,view,kind){
  const symbols=portSymbols(kind,task)
  return task.laws?.[kind]?symbols.map(s=>view.full(s)):symbols
}
const chinese={Nat:'自然数',Int:'整数',String:'字符串',Bool:'布尔值',Type:'类型宇宙','Type 1':'更高的宇宙',Prop:'命题'}
export function portFormula(value){
  value=compact(value)
  if(/^[A-Za-zα-ω][₀-₉0-9]*$/u.test(value))return '<span class="port-symbol">'+slotFormula(value)+'</span>'
  return slotFormula(value)
}

function terminals({task,board,lesson,view,terms,faces,labels,wiring},report,checked,hard){
  const intro=lesson.presentation.mode==='match'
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
      socket(terms,id,role+' '+description+' 的输出端口'),'data-io="in" aria-label="'+esc(mathText(description))+'"','is-source'+(local?' local':''))
  }).join('')+task.goals.map((_,i)=>{
    const g=view.goalLabel(i)
    const id='t'+i,tag=intro?'类型':'目标',r=report.results[i]
    labels.set(id,task.goals.length>1?'输出 '+(i+1):'输出')
    const showResult=checked&&(!hard||report.pass)&&(r.pass||!wiring.invalid.size)
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text"><b>'+(intro?esc(mathText(g)):portFormula(g))+'</b>'+
      (intro&&chinese[g]?'<small>'+chinese[g]+'</small>':'')+'</div>'+
      socket(terms,id+'.0',tag+' '+(terms?.names[id+'.0']&&!task.goalTerms[i]?(view.proofs.get(board.links[id+'.0'])??view.full(terms.names[id+'.0']))+' : ':'')+g+' 的输入端口')+(showResult?'<i class="mark">'+icon(r.pass?'check':'close')+'</i>':''),
      'data-io="out" aria-label="'+tag+' '+esc(mathText(g))+'"','is-sink'+(showResult?(r.pass?' pass':' fail'):''))
  }).join('')
}
function unit(model,node){
  const {wiring,lesson,labels,faces}=model
  const {id,kind}=node,v=wiring.expected.values[id]
  const reverse=lesson.features.named
  const name=labels.get(id)
  const scope=kind==='bind'?' scope-owner':reverse&&v.scope.size?' scope-body':''
  return tile(id,gateMarkup(model,kind,name,id,faces[id]),
    'data-assembly-part="gate" aria-label="'+esc(name)+'"','is-part'+scope+' dynamic long')
}
export function alternatives(items){
  return joinChoices(items,item=>'<span class="formula-choice">'+item+'</span>','<span class="choice-slash">/</span>')
}
export function formatChoice(choices,key,text,format=slotFormula){
  return key&&choices[key]?alternatives(choices[key].map(item=>format(item))):format(text)
}
export function gateMarkup({task,view,choices,wiring,faces,terms},kind,name,id,preview,draft=false){
  const d=component(kind,task)
  const symbols=(!id||draft)&&shownSymbols(task,view,kind)
  preview??=symbols[0]
  const portAt=(j,s)=>id&&!draft?(s?socket(terms,id+'.'+j,name+' · '+s+'输入',j,d[3].length):socket(terms,id,name+' 的输出端口')):
    '<span aria-hidden="true" class="port '+(s?'in':'out')+'" style="--offset:'+((j+.5)/(s?d[3].length:1)*100)+'%"></span>'
  function premise(s,j){
    if(!id)return '<span>'+portFormula(symbols[j+1])+portAt(j,s)+'</span>'
    const key=id+'.'+j
    const expanded=!draft&&kind==='app'&&j===0&&wiring.expected.values[id].rule==='导出矛盾'
    const short=draft?symbols[j+1]:expanded?view.full(negationArrow(wiring.expected.ports[key].type)):faces[key]
    const text=s+' · '+(!draft&&choices[key]?choices[key].join(' 或 '):short)
    const branch=kind==='choose'?'<small>'+(j?'𝟙':'𝟘')+' 时</small>':''
    return '<span class="premise">'+branch+'<b>'+formatChoice(choices,!draft&&key,short,portFormula)+'</b>'+portAt(j,text)+'</span>'
  }
  let content=formatChoice(choices,!draft&&id,preview,portFormula)
  if(id&&!draft&&kind==='probe'){
    const detail=wiring.expected.values[id].detail
    if(detail)content+='<span class="trial-detail">'+esc(detail)+'</span>'
  }
  let rewrite=''
  if(id&&!draft&&kind==='subst'){
    const {expected,links}=wiring,connected=Object.values(links).includes(id)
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
const localTag=l=>({parameter:'局部输入',assumption:'假设',arbitrary:'任取对象'})[l.role]
// Read-only boards use the same formulas, badges and inferred sockets as the editor.
export function circuitFaces(lesson,board,task,report,checked,hard){
  const wiring=portState(board,task,report,hard)
  const {expected,links}=wiring
  const view=notation(task,expected)
  const locals=visibleLocals(expected,board.links)
  const labels=componentLabels(board.nodes,task)
  for(const [,l] of locals){
    if(l.role!=='parameter')labels.set(l.owner,(l.role==='assumption'?'假设 ':'任取 ')+view.full(l.name))
  }
  const grouped=new Map()
  for(const {id,kind} of board.nodes)if(kind==='app'){
    const name=wiring.expected.values[id].rule||parts.app[0]
    if(!grouped.has(name))grouped.set(name,[])
    grouped.get(name).push(id)
  }
  for(const [name,ids] of grouped)ids.forEach((id,i)=>labels.set(id,ids.length>1?name+' '+(i+1):name))
  const index=lesson.features.named||view.visible.size?termIndex(task,{...board,links},expected,view.visible,locals,view,labels):null
  const terms=lesson.features.named?index:null
  const choices={}
  const faces=socketLabels(expected,view.full,view.visible,index?.names,choices)
  for(const [key,port] of Object.entries(expected.ports)){
    if(task.showTerms||port.itemIndex&&portGlyph(expected.ir,...key.split('.'))==='◎')
      faces[key]=inputLabel(expected,key,faces[key],view.full)
  }
  const localCards=locals.map(([id,l])=>{
    const desc=slotIndex()(view.full(l.name+' : '+displayType(l.type))),tag=localTag(l)
    labels.set(id,tag+' '+view.full(l.name))
    return tile(id,'<span class="io-badge">'+tag+'</span><div class="terminal-text">'+portFormula(l.role==='parameter'?faces[id]:desc)+'</div>'+
      socket(terms,id,tag+' '+desc+' 的输出端口'),'data-io="in" aria-label="'+esc(mathText(desc))+'"','is-source local scope-local')
  }).join('')
  const model={task,board,lesson,view,terms,choices,faces,labels,wiring}
  const html=terminals(model,report||expected,checked,hard)+localCards+board.nodes.map(n=>unit(model,n)).join('')
  return {html,locals,view,terms,formulas:index?.formulas??{},choices,faces,labels,wiring}
}
