import {all,btn,textBtn} from './dom.js'
import {hideTooltip} from './tooltip.js'

function dialog(title,content,cls='',footer=''){
  hideTooltip()
  const d=document.createElement('dialog')
  d.className='play-dialog '+cls
  d.setAttribute('aria-label',title)
  d.innerHTML='<div><header><h2>'+title+'</h2>'+btn('close','关闭','close','dialog-back')+'</header><section>'+content+'</section>'+footer+'</div>'
  document.body.append(d)
  d.addEventListener('click',e=>{if(e.target===d)d.close()})
  d.addEventListener('close',()=>d.remove())
  d.showModal()
  return d
}
const topDialog=()=>all('dialog[open]').at(-1)
const close=()=>{const d=topDialog();if(d&&!d.matches('.update-notice'))d.close()}
function closeAll(){all('dialog[open]:not(.update-notice)').reverse().forEach(d=>d.close())}
const actionBar=(...btns)=>'<div class="dialog-actions">'+btns.join('')+'</div>'
const primary=(act,s,i='')=>textBtn(act,s,i,'btn is-primary')

export {dialog,topDialog,close,closeAll,actionBar,primary}
