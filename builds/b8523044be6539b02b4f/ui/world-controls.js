import {$,btn,esc,textBtn} from './dom.js'
import {dialog,primary,actionBar} from './dialogs.js'
import {session} from '../course/session.js'

const key=(action,label,icon)=>btn('atlas:'+action,label,icon,'btn world-key')

export function mapBar(phone){
  $('atlas-tools').innerHTML=textBtn('atlas:return','返回','back')+
    (phone?'':key('minus','缩小','minus')+key('plus','放大','plus'))+
    key('full','全图','fit')+key('current','定位当前关','flag')
}

export function ending(){
  dialog('抵达中心 · 黎曼猜想','<div class="won"><h3>Re(s) = ½</h3>'+
    '<p>'+esc(session.lesson.outro)+'</p></div>'+
    actionBar(textBtn('atlas:recap','回看推导','book'),primary('continue','继续','start')),'success')
}
