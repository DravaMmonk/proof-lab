import {stackFractions} from '../board/fractions.js'
import {mathText} from '../board/math-text.js'
import {icon} from '../assets/art.js'

const $=id=>document.getElementById(id)
const all=(s,root=document)=>Array.from(root.querySelectorAll(s))
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const rings={'○':[9.5],'◎':[11,8]}
const spacing=18.5
// Cut each rear stroke at the foreground outline, leaving a transparent seam.
function ringOutline(shape,front){
  return rings[shape].map(r=>{
    if(!front)return `<circle cx="12" cy="12" r="${r}"/>`
    const clearance=rings[front][0]+3
    const x=(spacing**2+r**2-clearance**2)/(2*spacing)
    const y=Math.sqrt(r**2-x**2)
    return `<path d="M${12+x} ${12+y} A${r} ${r} 0 1 1 ${12+x} ${12-y}"/>`
  }).join('')
}
const slotShapes={
  '○':['项',ringOutline('○')],
  '◎':['函数',ringOutline('◎')],
  '□':['类型','<rect x="2.5" y="2.5" width="19" height="19" rx="3"/>'],
  '◇':['命题','<polygon points="12,1 23,12 12,23 1,12"/>']
}
function slotDigit(n){
  return `<text x="12" y="12" dy=".35em" text-anchor="middle"${n.length>1?' data-compact':''}>${n}</text>`
}
function slotIcon(shape,n){
  const [role,outline]=slotShapes[shape]
  return `<svg class="slot-symbol${shape==='◎'?' double-ring':''}" data-slot="${n}" viewBox="0 0 24 24" role="img" aria-label="${role}${n?' '+n:''}">${outline}${n?slotDigit(n):''}</svg>`
}
// Adjacent term slots form one application. Keep each argument's own color.
function application(token,plain){
  const slots=token.split(' ')
  const label=slots.map(s=>'待定'+slotShapes[s[0]][0]+' '+s.slice(1)).join(' 作用于 ')
  if(plain)return label
  const circles=slots.map((s,i)=>{
    const shape=s[0],n=s.slice(1),front=slots[i+1]?.[0]
    return `<g class="slot-symbol${shape==='◎'?' double-ring':''}" data-slot="${n}" transform="translate(${i*spacing} 0)">${ringOutline(shape,front)}${slotDigit(n)}</g>`
  })
  return `<svg class="slot-symbol application" viewBox="0 0 ${24+spacing*(slots.length-1)} 24" role="img" aria-label="${label}">${circles.join('')}</svg>`
}
// Scripts from course templates. Accept only text, never inject HTML
// from a formula. Common indices use the single-glyph forms in QED Math.
function scripts(value){
  const token=/([_^])(?:\{((?:[^{}]|\{[^{}]*\})*)\}|\(((?:[^()]|\([^()]*\))*)\)|([\p{L}\p{N}∞]))/gu
  return value.replace(token,(_,op,group,expr,atom)=>{
    const tag=op==='_'?'sub':'sup'
    return '<'+tag+'>'+scripts(group??expr??atom)+'</'+tag+'>'
  })
}
export const formulaMarkup=value=>stackFractions(scripts(esc(mathText(value))))

export function rewriteMarkup(row){
  return stackFractions(row.map(({text,changed})=>changed?'<u>'+scripts(esc(text))+'</u>':scripts(esc(text))).join(''))
}
export function slotFormula(value,plain=false){
  const markup=plain?esc(mathText(value)):formulaMarkup(value)
  return markup.replace(/[◎○]\d+(?: [◎○]\d+)+|([□◇○◎])(\d*)/gu,(token,shape,index)=>{
    if(!shape)return application(token,plain)
    return plain?'待定'+slotShapes[shape][0]+(index?' '+index:''):slotIcon(shape,index)
  })
}
const clamp=(n,min,max)=>Math.max(min,Math.min(max,n))
const btn=(action,label,glyph,cls='',attrs='',extra='')=>'<button type="button" data-do="'+action+'" aria-label="'+esc(label)+'" title="'+esc(label)+'" class="'+cls+'" '+attrs+'>'+ (glyph?icon(glyph):'')+extra+'</button>'
const textBtn=(act,label,glyph,cls='btn',attrs='')=>btn(act,label,glyph,cls,attrs,'<span>'+esc(label)+'</span>')
const code=s=>'<code>'+formulaMarkup(s)+'</code>'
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
