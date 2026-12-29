import {partArt,picture} from '../assets/art.js'
import {parts} from '../core/components.js'
import {displayType} from '../core/proof.js'
import {notation} from '../board/notation.js'
import {esc,formulaMarkup,slotFormula} from './dom.js'
import {taskSymbol} from './task-mark.js'

const artwork=key=>Object.hasOwn(parts,key)?partArt(parts[key]):picture(key)
const label=(x,y,text)=>'<text x="'+x+'" y="'+y+'">'+esc(text)+'</text>'
const drawing=(alt,shapes)=>'<svg class="intro-sketch" viewBox="0 0 300 100" role="img" aria-label="'+esc(alt)+
  '" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linejoin="round" stroke-linecap="round">'+shapes+'</svg>'

function cycle(){
  const arc='<path d="M77 32 Q150 -7 223 32 M211 34 L223 32 217 21"/>'
  return drawing('P → R，R → P。还缺什么？',
    arc+'<g class="contrast" transform="rotate(180 150 50)">'+arc+'</g>'+
    '<circle class="wash" cx="53" cy="50" r="23"/><circle class="wash contrast" cx="247" cy="50" r="23"/>'+
    '<g class="symbols">'+label(53,51,'P')+label(247,51,'R')+'</g>'+label(150,51,'还缺什么？'))
}

function numberLine(points,highlight){
  return drawing(points.map(([,name])=>name).join('，'),
    '<path class="axis" d="M14 46H286m-7 -5 7 5 -7 5 M30 42v8 M60 42v8 M90 42v8 M120 42v8 M150 42v8 M180 42v8 M210 42v8 M240 42v8 M270 42v8"/>'+
    '<path stroke-width="5" d="'+highlight+'"/>'+
    points.map(([x,name])=>'<circle cx="'+x+'" cy="46" r="5" fill="currentColor"/>'+label(x,73,name)).join(''))
}

function sum(swap){
  const rows=swap?[[90,150,'a','b'],[150,90,'b','a']]:[[120,120,'a','a']]
  return drawing(swap?'a + b 与 b + a 总长相同':'两段长度都是 a',rows.map(([w,v,a,b],i)=>{
    const y=swap?11+45*i:34
    return '<rect class="wash" x="28" y="'+y+'" width="'+w+'" height="33" rx="7"/>'+
      '<rect class="wash contrast" x="'+(32+w)+'" y="'+y+'" width="'+v+'" height="33" rx="7"/>'+
      label(28+w/2,y+17,a)+label(32+w+v/2,y+17,b)
  }).join(''))
}

// Diagrams show the premise or a concrete example, never the required circuit.
function sketch(id,taskId){
  switch(id){
    case 's9-4-circle':return cycle()
    case 'lab-join':return sum(false)
    case 'lab-swap':return sum(true)
    case 'lab-mirror':return numberLine([[60,'−a'],[150,'0'],[240,'a']],'M60 46H240')
    case 'lab-distance':return numberLine([[60,'a'],[150,'0']],'M60 46H150')
    case 'lab-separation':return numberLine([[60,'a'],[210,'b']],'M60 46H210')
    case 'lab-clamp':return taskId==='1'?
      numberLine([[60,'lo'],[180,'hi'],[240,'x']],'M60 46H180'):
      numberLine([[60,'b'],[120,'x'],[210,'a']],'M60 46H210')
    case 'lab-outside':return drawing('集合 a 中不属于 b 的部分',
      '<path fill="currentColor" fill-opacity=".3" d="M150 22.5a40 40 0 1 0 0 55 40 40 0 0 1 0-55Z"/>'+
      '<circle cx="121" cy="50" r="40"/><circle class="contrast" cx="179" cy="50" r="40"/>'+
      label(111,50,'a')+label(189,50,'b'))
    case 'lab-included':return drawing('集合 a 包含在 b 中',
      '<ellipse class="contrast" cx="150" cy="50" rx="88" ry="40"/><ellipse class="wash" cx="124" cy="50" rx="43" ry="26"/>'+
      label(124,50,'a')+label(201,50,'b'))
    case 's2-6-sqrt':return drawing('单位正方形的对角线长为 √2',
      '<path class="wash" d="M111 12h76v76h-76z"/><path class="contrast" d="M111 88L187 12"/>'+
      label(95,50,'1')+label(203,50,'1')+label(135,32,'√2'))
  }
}

const frame=(body,caption='')=>'<figure class="preface-figure">'+body+
  (caption?'<figcaption>'+caption+'</figcaption>':'')+'</figure>'

function comparison({items,links},prose){
  return '<div class="intro-comparison">'+items.map(({icon,label,description},i)=>{
    const link=i?'<em>'+esc(links[i-1]||'')+'</em>':''
    return link+'<div>'+artwork(icon)+'<strong>'+slotFormula(prose(label))+'</strong><small>'+
      formulaMarkup(prose(description))+'</small></div>'
  }).join('')+'</div>'
}

// Wide spaces in the source separate examples or steps in a derivation.
// Keep each expression intact where possible, and wrap between examples.
function expressions(value,format){
  const groups=value.trim().split(/ {3,}|　{2,}/)
  const chain=groups.length>1&&groups.some(s=>s==='⇒')
  const terms=chain?value.split(/\s+⇒\s+/):groups
  return '<div class="intro-terms'+(chain?' derivation':'')+'">'+terms.map((s,i)=>
    '<strong>'+(i&&chain?'<em>⇒</em>':'')+format(s)+'</strong>').join('')+'</div>'
}

export function illustration(lesson,task){
  const {introFigure:figure,introHeading:heading}=lesson.config
  const {prose,full,goalLabel}=notation(task)
  const caption=figure?formulaMarkup(full(displayType(figure.caption))):''
  const diagram=sketch(lesson.id,lesson.taskId)
  if(diagram)return frame(diagram,caption)
  if(!figure){
    const goals=task.goals.map((_,i)=>slotFormula(goalLabel(i)))
    return frame('<div class="intro-goals">'+taskSymbol(lesson.taskKind)+'<strong>'+goals.join('、')+'</strong></div>')
  }
  if(figure.items.length>1)return frame(comparison(figure,prose),caption)

  const {icon,label,description}=figure.items[0]
  const repeat=s=>s===heading||s===lesson.name||s===lesson.chapter.title
  const example=repeat(label)?expressions(figure.caption,s=>formulaMarkup(full(displayType(s)))):
    expressions(label,s=>slotFormula(prose(s)))
  const detail=repeat(description)?'':'<small>'+formulaMarkup(prose(description))+'</small>'
  return frame('<div class="intro-focus">'+artwork(icon)+example+detail+'</div>',repeat(label)?'':caption)
}
