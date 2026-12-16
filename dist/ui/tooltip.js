import {clamp} from './dom.js'
import {workspace} from '../board/workspace.js'

// Outside the chapter fade mask, but inside the active modal when viewing the map.
const tooltip=document.createElement('span')
tooltip.className='icon-tooltip'
tooltip.setAttribute('role','tooltip')
let tipTarget,tipTimer
function tooltipTarget(target){
  const formula=target.closest?.('[data-type-tip]')
  if(formula)return formula
  const mark=target.closest?.('.task-marks [data-mark],.course-switch .brief-id')
  if(mark)return mark
  const button=target.closest?.('#game button[data-do][aria-label]:not([data-piece])')
  if(!button||button.closest('dialog'))return
  if(button.closest('.play-stops,.task-switcher')||!button.innerText.trim())return button
}
function hideTooltip(){
  clearTimeout(tipTimer)
  tooltip.remove()
  tipTarget=null
}
function showTooltip(el){
  hideTooltip()
  if(!el.isConnected||!el.getClientRects().length)return
  const button=el.closest('button')||el
  const name=button.getAttribute('aria-label')
  // The button keeps its accessible name without a second browser tooltip.
  button.removeAttribute('title')
  tipTarget=el
  const showTask=el.dataset.mark&&(el.parentElement.childElementCount>1||!el.classList.contains('done'))
  const detail=showTask?el.dataset.mark:button.dataset.objective
  tooltip.textContent=el.dataset.typeTip||(detail?name+' · '+detail:name)
  tooltip.classList.toggle('type-tip',!!el.dataset.typeTip)
  const rect=el.getBoundingClientRect()
  const host=el.closest('dialog')||document.body
  host.append(tooltip)
  const w=tooltip.offsetWidth,h=tooltip.offsetHeight
  tooltip.style.left=clamp(rect.left+(rect.width-w)/2,8,innerWidth-w-8)+'px'
  tooltip.style.top=clamp(rect.top>=h+20?rect.top-h-12:rect.bottom+12,8,innerHeight-h-8)+'px'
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
  if(e.pointerType!=='mouse'&&tooltip.isConnected)tipTimer=setTimeout(hideTooltip,1600)
},true)

export {tooltipTarget,hideTooltip,showTooltip}
