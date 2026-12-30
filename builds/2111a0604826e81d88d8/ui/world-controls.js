import {$,btn,textBtn} from './dom.js'
import {dialog,primary} from './dialogs.js'
import {routeProgress} from '../course/progress.js'
import {lessons,data} from '../course/session.js'

const button=(action,label,icon)=>textBtn('atlas:'+action,label,icon)
const key=(action,label,icon)=>btn('atlas:'+action,label,icon,'btn world-key')
const label=t=>t.number+(t.parts>1?' · 任务 '+(t.step+1):'')
const title=t=>label(t)+'　'+t.name

export function mapBar(){
  const {main,side}=routeProgress(data,lessons)
  $('atlas-nav').innerHTML=button('return','返回关卡','back')+
    '<strong>证明地图 <small>'+(main.done+side.done)+' / '+(main.total+side.total)+'</small></strong>'+
    button('directory','关卡目录','grid')
  $('atlas-tools').innerHTML=key('minus','缩小','minus')+key('plus','放大','plus')+
    button('full','全图','fit')+button('current','当前','flag')+button('next','可玩','branch')
}

export function mapTarget(map,tile,current){
  const name=$('atlas-name'),note=$('atlas-note')
  const links=$('atlas-links'),action=$('atlas-action')
  links.replaceChildren()
  if(!tile){
    name.textContent='移动地图选择关卡'
    note.textContent='放大后停留进入，或点选关卡'
    action.innerHTML=button('current','定位当前','flag')
    return
  }
  const locked=tile.status==='locked'
  const count=tile.inputs.length+tile.uses.length
  if(locked){
    const next=map.prerequisite(tile)
    name.textContent=label(tile)+(tile.root?'　黎曼猜想':'　未解锁')
    note.textContent='可先完成 '+title(next)
    action.innerHTML=button('prerequisite','找前置','lock')
  }else{
    name.textContent=tile.root?'黎曼猜想':title(tile)
    const state=tile.status==='done'?'已通过':tile===current?'正在玩':'可游玩'
    note.textContent=(tile.root?'终点':tile.optional?'支线':'主线')+' · '+state+'　放大后停留进入'
    action.innerHTML=primary('atlas:enter',tile===current?'回到关卡':'进入关卡','start')
    if(count)links.innerHTML=key('links','查看 '+count+' 条成果接线','wire')
  }
}

// Repeated uses of the same origin lead to the same board, even if they
// feed different ports. Offer a single trip for each such destination.
export function connections(tile){
  const targets=[]
  function section(title,list,field){
    const seen=new Set(),items=[]
    for(const edge of list){
      const other=edge[field]
      if(seen.has(other))continue
      seen.add(other)
      const i=targets.push({other,edge})-1
      items.push(button('link'+i,label(other)+'　'+other.name,'wire'))
    }
    return items.length?'<h3>'+title+'</h3>'+items.join(''):''
  }
  dialog('成果接线',section('取自',tile.inputs,'from')+section('用在',tile.uses,'to'),'world-links')
  return targets
}
