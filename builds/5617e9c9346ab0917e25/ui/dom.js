import {icon} from '../assets/art.js'

const $=id=>document.getElementById(id)
const all=(s,root=document)=>Array.from(root.querySelectorAll(s))
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
// Both forms share the same corners. Only the joined form leaves the right edge open.
const square='M21.5 5.58 V5.5 A3 3 0 0 0 18.5 2.5 H5.5 A3 3 0 0 0 2.5 5.5 V18.5 A3 3 0 0 0 5.5 21.5 H18.5 A3 3 0 0 0 21.5 18.5 V18.42'
const slotShapes={
  '○':['项','<circle cx="12" cy="12" r="9.5"/>'],
  '□':['类型',`<path d="${square} Z"/>`],
  '◇':['命题','<polygon points="12,1 23,12 12,23 1,12"/>']
}
function slotDigit(n){
  return `<text x="12" y="12" dy=".35em" text-anchor="middle"${n.length>1?' data-compact':''}>${n}</text>`
}
function slotIcon(shape,n,role=slotShapes[shape][0]){
  const outline=slotShapes[shape][1]
  return `<svg class="slot-symbol" data-slot="${n}" viewBox="0 0 24 24" role="img" aria-label="${role} ${n}">${outline}${slotDigit(n)}</svg>`
}
function predicateIcon(n,arg,plain){
  const item=arg.match(/^○(\d+)$/u)?.[1]
  const label=`待定谓词 ${n} 作用于 ${arg.replace(/○(\d+)/gu,'待定项 $1')}`
  if(plain)return label
  // The circle supplies the right edge of the square, including on transparent cards.
  if(item)return `<svg class="slot-symbol predicate-application" data-slot="${n}" viewBox="0 0 41 24" role="img" aria-label="${label}">
    <path d="${square}"/>${slotDigit(n)}
    <g class="slot-symbol" data-slot="${item}" transform="translate(16.5 0)">${slotShapes['○'][1]}${slotDigit(item)}</g>
  </svg>`
  const term=/[+×]/.test(arg)?'('+arg.replace(/○(\d+)/gu,(_,i)=>slotIcon('○',i))+')':arg
  return `<span class="predicate-application">${slotIcon('□',n,'谓词')} ${term}</span>`
}
export function slotFormula(value,plain=false){
  return esc(value).replace(/\[□(\d+) ([^\]]+)\]|([□◇○])(\d+)/gu,(_,predicate,arg,shape,index)=>{
    if(predicate)return predicateIcon(predicate,arg,plain)
    return plain?'待定'+slotShapes[shape][0]+' '+index:slotIcon(shape,index)
  })
}
const clamp=(n,min,max)=>Math.max(min,Math.min(max,n))
const btn=(action,label,glyph,cls='',attrs='',extra='')=>'<button type="button" data-do="'+action+'" aria-label="'+esc(label)+'" title="'+esc(label)+'" class="'+cls+'" '+attrs+'>'+ (glyph?icon(glyph):'')+extra+'</button>'
const textBtn=(act,label,glyph,cls='btn',attrs='')=>btn(act,label,glyph,cls,attrs,'<span>'+esc(label)+'</span>')
const code=s=>'<code>'+esc(s)+'</code>'
let flashTimer
function toast(t){
  clearTimeout(flashTimer)
  const el=$('message')
  el.textContent=t
  $('announcement').textContent=t
  flashTimer=setTimeout(()=>el.textContent='',3100)
}
function sidebarHeading(title,glyph){
  return '<h2 class="sidebar-heading">'+icon(glyph)+title+'</h2>'
}

export {$,all,esc,clamp,btn,textBtn,code,toast,sidebarHeading}
