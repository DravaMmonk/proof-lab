import {$,btn,esc,textBtn} from './dom.js'
import {dialog,primary,actionBar} from './dialogs.js'
import {lessons,session} from '../course/session.js'
import {parts} from '../core/components.js'

const button=(action,label,icon)=>textBtn('atlas:'+action,label,icon)
const key=(action,label,icon)=>btn('atlas:'+action,label,icon,'btn world-key')
const label=t=>t.number+(t.parts>1?' · 任务 '+(t.step+1):'')
const title=t=>label(t)+'　'+t.name
const reasons={step:'下一任务',trail:'沿路前进',far:'远处的出口',origin:'回看原题',revisit:'重访挑战',
  merge:'通往合流点',fork:'回到岔口',center:'通往中心',landmark:'里程碑',near:'附近可玩',back:'沿原路返回',other:'寻找另解'}
const shortReason={revisit:'重访',merge:'合流',back:'返回',fork:'岔口',origin:'原题',other:'另解'}

export function mapBar(phone){
  $('atlas-nav').innerHTML=button('return',phone?'返回':'返回关卡','back')+
    (phone?'':'<strong>证明地图</strong>')+button('directory',phone?'目录':'关卡目录','grid')
  $('atlas-tools').innerHTML=(phone?'':key('minus','缩小','minus')+key('plus','放大','plus'))+
    button('full','全图','fit')+button('current','当前','flag')
}

export function ending(){
  dialog('抵达中心 · 黎曼猜想','<div class="won"><h3>Re(s) = ½</h3>'+
    '<p>'+esc(session.lesson.outro)+'</p></div><p>你可以继续探索没有走过的支路，也可以沿着紫色接线回看沿途的证明。</p>'+
    actionBar(button('recap','回看推导','book'),primary('close','继续探索','map')),'success')
}

function arrow(a,b){
  const n=Math.round(Math.atan2((b.y-a.y)/a.h,(b.x-a.x)/a.w)*4/Math.PI)
  return '→↘↓↙←↖↑↗'[(n+8)%8]
}
function sign(a,{other:t,kind},i){
  const icon=kind==='fork'||kind==='back'||kind==='origin'?'↶':kind==='revisit'?'↻':arrow(a,t)
  const heading=kind==='step'?'任务 '+(t.step+1):shortReason[kind]||t.number
  return btn('atlas:go'+i,reasons[kind]+' · '+title(t),null,'btn trail-sign','','<b>'+icon+' '+heading+'</b><span>'+esc(t.name)+'</span>')
}
function milestone(tile){
  if(tile.landmark)return tile.landmark.title
  if(tile.origin)return '重访 · '+tile.name
  if(tile.paired)return '两条路，同一个目标'
  const level=lessons[tile.index]
  if(tile.step===tile.parts-1&&level.rewards.length)return '获得 '+level.rewards.map(k=>parts[k][0]).join('、')
  return ''
}
function announce(tile,won,unveiled){
  const banner=$('atlas-banner')
  banner.hidden=!won
  if(!won)return
  const prize=milestone(tile)
  const next=unveiled.find(t=>t.index===tile.index)
  const follow=next?'下一任务 · '+(next.step+1):unveiled.length?'新路 × '+unveiled.length:''
  banner.innerHTML='<b>✓ '+esc(prize||label(tile)+' 通过')+'</b>'+(follow?'<span>'+follow+'</span>':'')
}

export function mapLinks(tile){
  const links=$('atlas-links'),count=tile?tile.inputs.length+tile.uses.length:0
  links.innerHTML=count?key('links','查看 '+count+' 条成果接线','wire'):''
}

export function mapTarget(map,tile,current,arrival,back){
  const name=$('atlas-name'),note=$('atlas-note'),action=$('atlas-action')
  const routes=$('atlas-routes')
  const won=arrival&&tile===current
  const fresh=won?arrival.unveiled:[]
  announce(tile,won,fresh)
  mapLinks(tile)
  const choices=map.directions(tile,fresh).filter(item=>item.other!==back)
  if(back&&back!==tile)choices.unshift({other:back,kind:'back'})
  const signs=choices.slice(0,map.phone?3:4)
  routes.innerHTML=signs.map((item,i)=>sign(tile,item,i)).join('')+
    button('explore','探路','branch')
  if(!tile){
    name.textContent='移动地图选择关卡'
    note.textContent='放大后停留进入，或点选关卡'
    action.innerHTML=button('current','定位当前','flag')
  }else if(tile.status==='locked'){
    const next=map.prerequisite(tile)
    name.textContent=label(tile)+(tile.root?'　黎曼猜想':'　未解锁')
    note.textContent='先完成 '+title(next)
    action.innerHTML=button('prerequisite','找前置','lock')
  }else{
    name.textContent=tile.root?'黎曼猜想':title(tile)
    const state=tile.paired?'已找到两解':tile.status==='done'?'已通过':tile===current?'正在玩':'可游玩'
    const path=tile.root?'中心':tile.origin?'重访':tile.landmark?'里程碑':tile.optional?'支线':'主线'
    const joined=choices.some(t=>t.kind==='merge')
    note.textContent=won&&fresh.length?'点选路线继续探索':won&&joined?'另一条路也通向这里':
      tile.status==='done'&&tile.landmark?tile.landmark.title+' · 已发现':path+' · '+state
    action.innerHTML=won?primary('atlas:recap','小结','book'):
      primary('atlas:enter',tile===current?'回到关卡':'进入关卡','start')
  }
  return choices
}

export function exploration(map,tile,choices,current){
  const next=choices.map(({other:t,kind},i)=>button('go'+i,reasons[kind]+' · '+title(t),
    kind==='fork'||kind==='back'?'undo':kind==='revisit'?'branch':'taskNext')).join('')
  const nearby=tile?.status==='locked'?button('prerequisite','找到可玩的前置题','lock'):
    next||(tile?.status==='ready'?button('enter','从这里出发','start'):'')
  const local=tile&&tile.status!=='locked'
  const extras=(tile?.alternate?button('other',tile.paired?'对照两条线路':'尝试另一种解法','branch'):'')+
    (local&&tile===current&&session.checked&&session.report.pass?button('recap','查看通关小结','book'):'')+
    (local&&tile.inputs.length+tile.uses.length?button('links','沿成果接线旅行','wire'):'')
  const discoveries=map.tiles.filter(t=>t.landmark&&t.status==='done')
  const found=discoveries.map((t,i)=>'<div>'+button('found'+i,t.landmark.title,'flag')+
    '<p class="sub">'+esc(t.landmark.note)+'</p></div>').join('')
  dialog('探路',(local?'<p class="sub">'+esc(title(tile))+'</p>':'')+
    (nearby||'<p>沿地图上的亮色接线探索，或从目录选择已开启的关卡。</p>')+
    (extras?'<h3>这道题</h3>'+extras:'')+
    (found?'<h3>已发现的里程碑</h3>'+found:'')+
    '<details><summary>怎样看地图</summary><p>虚线通向相邻的题。紫色圆环标出成果接线，双击或轻点两次即可往返。灰色轮廓要先完成前置题才能进入。</p></details>','world-links')
  return discoveries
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
