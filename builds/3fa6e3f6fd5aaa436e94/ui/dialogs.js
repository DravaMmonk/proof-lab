import {all,btn,textBtn} from './dom.js'
import {hideTooltip} from './tooltip.js'

// Measure the actual labels: task numbers, font sizes and the optional
// page counter all affect which buttons can keep their text.
export function fitActions(bar){
  // Notebook rows can offer several parts with the same glyph. Their names must stay visible.
  if(bar.closest('.proof-list')||!bar.clientWidth)return
  const items=Array.from(bar.children)
  for(const item of items)item.classList.remove('icon-only')
  bar.classList.add('sizing-actions')
  const style=getComputedStyle(bar)
  const space=bar.clientWidth-parseFloat(style.paddingLeft)-parseFloat(style.paddingRight)
  let width=items.reduce((sum,item)=>sum+item.offsetWidth,0)+Math.max(0,items.length-1)*parseFloat(style.columnGap)
  const priority=btn=>btn.classList.contains('aux')?0:btn.classList.contains('is-primary')?2:1
  const buttons=items.filter(el=>el.matches('button.btn[aria-label]:not(.danger)')&&el.querySelector('svg'))
  for(const button of buttons.sort((a,b)=>priority(a)-priority(b))){
    if(width<=space)break
    const before=button.offsetWidth
    button.classList.add('icon-only')
    width-=before-button.offsetWidth
  }
  bar.classList.remove('sizing-actions')
}

function dialog(title,content,cls='',footer=''){
  hideTooltip()
  const d=document.createElement('dialog')
  d.className='play-dialog '+cls
  d.setAttribute('aria-label',title)
  d.innerHTML='<div><header><h2>'+title+'</h2>'+btn('close','关闭','close','dialog-back')+'</header><section>'+content+'</section>'+footer+'</div>'
  document.body.append(d)
  d.addEventListener('click',e=>{if(e.target===d)d.close()})
  const resize=new ResizeObserver(()=>{
    for(const bar of all('.dialog-actions,.intro-nav',d))fitActions(bar)
  })
  d.addEventListener('close',()=>{resize.disconnect();d.remove()})
  d.showModal()
  resize.observe(d)
  return d
}
const topDialog=()=>all('dialog[open]').at(-1)
const close=()=>{const d=topDialog();if(d&&!d.matches('.update-notice'))d.close()}
function closeAll(){all('dialog[open]:not(.update-notice)').reverse().forEach(d=>d.close())}
const actionBar=(...btns)=>'<div class="dialog-actions">'+btns.join('')+'</div>'
const primary=(act,s,i='check')=>textBtn(act,s,i,'btn is-primary')

export {dialog,topDialog,close,closeAll,actionBar,primary}
