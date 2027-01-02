import {clamp,slotFormula} from './dom.js'
import {workspace} from '../board/workspace.js'

// Outside the chapter fade mask, but inside the active modal when viewing the map.
const tooltip=document.createElement('span')
tooltip.className='icon-tooltip'
tooltip.setAttribute('role','tooltip')
const rows=[]
let tipTarget,tipTimer
// Keep each candidate together on narrow screens, including underlined
// replacements. The plain text remains available for the port description.
const formulaTips=new WeakMap()
export function setFormulaTip(label,text,markup){
  label.dataset.typeTip=text
  if(markup)formulaTips.set(label,markup)
}
const tipFormula=el=>formulaTips.get(el)??slotFormula(el.dataset.typeTip)
function tooltipTarget(target){
  const formula=target.closest?.('[data-type-tip]')
  if(formula)return formula
  const mark=target.closest?.('.result-row th[aria-label],.task-mark[aria-label],.task-marks [data-mark],.course-switch .brief-id')
  if(mark)return mark
  const button=target.closest?.('button[data-do][aria-label]:not([data-piece],[data-choice])')
  if(!button)return
  if(button.closest('.play-stops,.task-switcher,.watch-label,.course-progress')||!button.innerText.trim())return button
}
function hideTooltip(){
  clearTimeout(tipTimer)
  tooltip.remove()
  for(const row of rows.splice(0))row.remove()
  tipTarget=null
}
function showCardTypes(card){
  hideTooltip()
  tipTarget=card
  const rect=card.getBoundingClientRect()
  function makeRow(selector){
    const labels=card.querySelectorAll(selector)
    if(!labels.length)return
    const row=document.createElement('div')
    row.className='type-row'
    for(const label of labels){
      const tip=document.createElement('span')
      tip.className='icon-tooltip type-tip'
      tip.innerHTML=tipFormula(label)
      row.append(tip)
    }
    document.body.append(row)
    rows.push(row)
    row.style.left=clamp(rect.left+(rect.width-row.offsetWidth)/2,8,innerWidth-row.offsetWidth-8)+'px'
    return row
  }
  const inputs=makeRow('.premise b[data-type-tip],.is-sink .terminal-text')
  const output=makeRow('.readout[data-type-tip],.is-source .terminal-text[data-type-tip]')
  const above=rect.top-16-(inputs?.offsetHeight||0),below=rect.bottom+16
  let top=above
  if(inputs&&above<8)top=below
  else if(output&&below+output.offsetHeight>document.body.clientHeight-8)top=above-output.offsetHeight-6
  const stacked=top!==above
  if(stacked)top=clamp(top,8,document.body.clientHeight-14-(inputs?.offsetHeight||0)-(output?.offsetHeight||0))
  if(inputs)inputs.style.top=top+'px'
  if(output)output.style.top=(stacked?top+(inputs?inputs.offsetHeight+6:0):below)+'px'
}
function showTooltip(el,transient=false){
  hideTooltip()
  if(!el.isConnected||!el.getClientRects().length)return
  const button=el.closest('button')||el
  const name=button.getAttribute('aria-label')
  // The button keeps its accessible name without a second browser tooltip.
  button.removeAttribute('title')
  tipTarget=el
  const detail=el.dataset.mark||button.dataset.objective||button.getAttribute('aria-description')
  if(el.dataset.typeTip)tooltip.innerHTML=tipFormula(el)
  else tooltip.textContent=detail?name+' · '+detail:name
  tooltip.classList.toggle('type-tip',!!el.dataset.typeTip)
  const rect=el.getBoundingClientRect()
  const host=el.closest('dialog')||document.body
  host.append(tooltip)
  const w=tooltip.offsetWidth,h=tooltip.offsetHeight
  tooltip.style.left=clamp(rect.left+(rect.width-w)/2,8,innerWidth-w-8)+'px'
  // The space above the map toolbar can be occupied by the phone's notch.
  const above=!el.closest('#atlas-tools')&&rect.top>=h+20
  tooltip.style.top=clamp(above?rect.top-h-12:rect.bottom+12,8,document.body.clientHeight-h-8)+'px'
  if(transient)tipTimer=setTimeout(hideTooltip,2400)
}
document.addEventListener('pointerover',e=>{
  if(e.pointerType!=='mouse'||e.buttons||workspace.gesture)return
  const el=tooltipTarget(e.target)
  if(!el||el.contains(e.relatedTarget))return
  hideTooltip()
  tipTarget=el
  tipTimer=setTimeout(()=>showTooltip(el),220)
})
document.addEventListener('pointerout',e=>{
  if(tipTarget?.dataset.negation&&tipTarget.dataset.port===workspace.port)return
  if(e.pointerType==='mouse'&&tipTarget?.contains(e.target)&&!tipTarget.contains(e.relatedTarget))hideTooltip()
})
document.addEventListener('focusin',e=>{
  // A newly opened dialog focuses its first control without a player request.
  const dialog=e.target.closest('dialog')
  if(dialog&&!dialog.contains(e.relatedTarget))return
  const el=tooltipTarget(e.target)
  if(el&&el.matches(':focus-visible'))showTooltip(el)
})
document.addEventListener('focusout',e=>{if(e.target===tipTarget)hideTooltip()})
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'&&tipTarget){
    if(tooltip.isConnected&&!tipTarget.dataset.negation){e.preventDefault();e.stopImmediatePropagation()}
    hideTooltip()
  }
})
for(const event of ['scroll','resize','blur','pointercancel','close'])window.addEventListener(event,hideTooltip,true)

window.addEventListener('pointerup',e=>{
  if(rows.length||e.pointerType!=='mouse'&&tooltip.isConnected)tipTimer=setTimeout(hideTooltip,1600)
},true)

export {tooltipTarget,hideTooltip,showTooltip,showCardTypes}
