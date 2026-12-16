import {icon} from '../assets/art.js'

const $=id=>document.getElementById(id)
const all=(s,root=document)=>Array.from(root.querySelectorAll(s))
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
// Keep the solver's question marks in data and accessible port names.
function pendingFormula(value,plain=false){
  return esc(value).replace(/\?([APBQxfhα][₀-₉]*)/gu,(_,symbol)=>{
    if(plain)return '待定 '+symbol
    return '<i class="pending-symbol" aria-label="待定 '+symbol+'">'+symbol+'</i>'
  })
}
const slotShapes={
  '□':['类型','<rect x="2.5" y="2.5" width="19" height="19" rx="3"/>'],
  '○':['项','<circle cx="12" cy="12" r="10"/>'],
  '◇':['命题','<path d="M12 1 23 12 12 23 1 12Z"/>']
}
export function slotFormula(value){
  return pendingFormula(value).replace(/([□○◇])(\d+)/gu,(_,shape,n)=>{
    const [role,outline]=slotShapes[shape]
    return `<svg class="slot-symbol" data-slot="${n}" viewBox="0 0 24 24" role="img" aria-label="${role} ${n}">${outline}<text x="12" y="12" dy=".35em" text-anchor="middle">${n}</text></svg>`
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

export {$,all,esc,pendingFormula,clamp,btn,textBtn,code,toast,sidebarHeading}
