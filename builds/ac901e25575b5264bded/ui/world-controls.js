import {$,esc,textBtn} from './dom.js'
import {dialog,primary,actionBar} from './dialogs.js'
import {progressSummary} from './map.js'
import {session} from '../course/session.js'
import {icon} from '../assets/art.js'

// The accessible action name also supplies the hover and hold title.
const mapKey=(action,label,glyph)=>'<button type="button" class="world-key" data-do="'+action+
  '" aria-label="'+label+'">'+icon(glyph,21)+'</button>'

export function mapBar(phone,local){
  $('atlas').setAttribute('aria-label','证明地图')
  $('atlas').dataset.view=local?'local':'world'
  $('atlas-layout').className=phone?'play-phone':'play-desk'
  $('atlas-tools').innerHTML=mapKey('atlas:return',local?'返回关卡':'返回浏览位置','back')+
    '<i class="sep"></i>'+
    (phone?'':mapKey('atlas:minus','缩小','minus')+mapKey('atlas:plus','放大','plus'))+
    mapKey('atlas:current','定位当前关','flag')+mapKey('atlas:full','查看全部关卡',local?'map':'fit')+progressSummary()
}

export function ending(){
  dialog('抵达中心 · 黎曼猜想','<div class="won"><h3>Re(s) = ½</h3>'+
    '<p>'+esc(session.lesson.outro)+'</p></div>'+
    actionBar(textBtn('atlas:recap','回看推导','book'),primary('continue','继续','start')),'success')
}
