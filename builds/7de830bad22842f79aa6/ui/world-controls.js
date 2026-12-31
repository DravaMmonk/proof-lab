import {$,btn,esc,textBtn} from './dom.js'
import {dialog,primary,actionBar} from './dialogs.js'
import {session} from '../course/session.js'

const key=(action,label,icon)=>btn('atlas:'+action,label,icon,'btn world-key')

export function mapBar(phone,local){
  const title=local?'中地图':'大地图'
  $('atlas').setAttribute('aria-label',title)
  $('atlas').dataset.view=local?'local':'world'
  $('atlas-layout').className=phone?'play-phone':'play-desk'
  $('atlas-tools').innerHTML=textBtn('atlas:return',local?'关卡':'中地图','back')+
    '<b>'+title+'</b>'+
    (phone?'':key('minus','缩小','minus')+key('plus','放大','plus'))+
    (local?key('current','回到当前关周围','fit')+textBtn('atlas:full','大地图','map'):
      key('full','全图','fit')+key('current','定位当前关','flag'))
}

export function ending(){
  dialog('抵达中心 · 黎曼猜想','<div class="won"><h3>Re(s) = ½</h3>'+
    '<p>'+esc(session.lesson.outro)+'</p></div>'+
    actionBar(textBtn('atlas:recap','回看推导','book'),primary('continue','继续','start')),'success')
}
