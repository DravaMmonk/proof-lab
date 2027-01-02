import {starred,levelTags} from '../course/advanced.js'
import {taskMark,taskSymbol} from './task-mark.js'
import {taskLabels,taskCaption} from '../course/lessons.js'
import {taskStatus,missingPrerequisite,routeProgress} from '../course/progress.js'
import {icon} from '../assets/art.js'
import {emblem,scenery} from '../assets/scenery.js'
import {soundSettings,audible} from '../assets/sound.js'
import {$,all,esc,btn,textBtn} from './dom.js'
import {lessons,chapters,number,data,hardMode,session,unlocked} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {dialog,actionBar,primary} from './dialogs.js'
import {hideTooltip} from './tooltip.js'

const star='<span class="level-star" aria-hidden="true">★</span>'
// Normalize each perimeter to whole dash cycles, including at small sizes.
const routeRing=side=>'<svg class="route-circle'+(side?' branch':'')+'" aria-hidden="true" viewBox="0 0 16 16">'+
  '<circle cx="8" cy="8" r="6.5" pathLength="60"/></svg>'
const circle=routeRing(false),branch=routeRing(true)
const badgeOutline='<svg class="badge-outline" aria-hidden="true"><rect width="100%" height="100%" rx="7" pathLength="160"/></svg>'
function badge(i,done=false){
  const style=(lessons[i].optional?' branch':'')+(starred(lessons[i])?' challenge':'')+(done?' done':'')
  return '<span class="brief-id'+style+'">'+(lessons[i].optional?badgeOutline:'')+(done?icon('check',15):'')+number(i)+'</span>'
}
const levelTitle=lesson=>esc(lesson.name)+(starred(lesson)?'&#8239;'+star:'')
const art=emblem('detach')
const logo='<span class="course-seal">'+art+'</span>'
const levelName=i=>[levelTags(lessons[i]),number(i)].filter(Boolean).join(' · ')+' '+lessons[i].name+' · '+[...new Set(lessons[i].tasks.map(taskCaption))].join('、')+(data.done.includes(i)?' · 已通关':'')
const navBtn=(i,style,content)=>btn('level:'+i,levelName(i),null,style+(lessons[i].optional?' branch':'')+(starred(lessons[i])?' challenge':''),
  (i===session.at?'aria-current="step" ':'')+(unlocked(i)?'':'aria-disabled="true" data-blocked'),content)
function header(){
  hideTooltip()
  const audio=audible(soundSettings.read())
  const title=workspace.phone?session.lesson.name:'证明完毕'
  $('header').innerHTML=btn(workspace.phone?'preface':'map',workspace.phone?'引言 · '+levelName(session.at):'证明完毕 · 地图',null,'course-switch'+(title.length>7?' long-title':''),workspace.phone?'aria-haspopup="dialog"':'aria-controls="atlas"',
    logo+(workspace.phone?badge(session.at,data.done.includes(session.at)):'')+'<strong>'+(workspace.phone?levelTitle(session.lesson):esc(title))+'</strong>'+icon('down',16))+
    '<div class="head-tools">'+headerActions(audio)+'</div>'
  fitHeader()
}
function headerActions(audio){
  const sound=audio?'静音':'开启音效',glyph=audio?'sound':'mute'
  const reference=textBtn('book','百科','book','headbtn')+textBtn('guide','操作指南','guide','headbtn')
  const settings=btn('settings','设置','gear','headbtn',hardMode()?'aria-description="困难模式"':'',hardMode()?'<i class="mode-mark">'+icon('lock',14)+'</i>':'')
  const bulb=icon('hint',21,'var(--play-gold)')
  if(workspace.phone)return (session.lesson.hints.length?btn('hint','提示',null,'headbtn','',bulb):'')+
    reference+btn('sound',sound,glyph,'headbtn','data-silent')+settings
  return textBtn('preface','引言','scroll','headbtn')+
    (session.lesson.hints.length?btn('hint','提示',null,'headbtn brief-tip','',bulb+'<span>提示</span>'):'')+
    reference+textBtn('sound',sound,glyph,'headbtn','data-silent')+settings
}
function fitHeader(){
  const bar=$('header'),title=bar.querySelector('.course-switch'),tools=bar.querySelector('.head-tools')
  if(!tools||!bar.clientWidth)return
  if(!workspace.phone){
    const brand=title.querySelector('strong')
    brand.hidden=false
    const labels=all('button span',tools)
    for(const label of labels)label.hidden=false
    const right=bar.getBoundingClientRect().right-parseFloat(getComputedStyle(bar).paddingRight)
    const crowded=()=>tools.getBoundingClientRect().right>right+.5
    while(labels.length&&crowded())labels.pop().hidden=true
    if(crowded())brand.hidden=true
    return
  }
  const extras=all('button:not([data-do=settings])',tools)
  for(const b of extras)b.hidden=false
  tools.classList.remove('icons-only')
  const boundary=title.getBoundingClientRect().right+10
  if(tools.getBoundingClientRect().left<boundary)tools.classList.add('icons-only')
  while(extras.length&&tools.getBoundingClientRect().left<boundary)extras.pop().hidden=true
}
function progressSummary(){
  const {main,side,stars}=routeProgress(data,lessons)
  function count(name,description,glyph,done,total){
    const value=done+'/'+total
    return '<button type="button" class="progress-count" data-do="progress" aria-label="'+name+' '+value+
      '" aria-description="'+description+'">'+glyph+value+'</button>'
  }
  return '<div class="course-progress">'+
    count('通关','完成关内所有任务算一关',icon('completed',19,'var(--play-mint)'),main.done+side.done,main.total+side.total)+
    count('摘星','每完成一个星标关得一颗星',icon('star',19,'var(--play-gold)'),stars.done,stars.total)+'</div>'
}
function routeCounts({main,side}){
  return '<span class="route-count"><span aria-label="主线关卡 '+main.done+'/'+main.total+'">'+circle+main.done+'/'+main.total+'</span>'+
    '<span aria-label="支线关卡 '+side.done+'/'+side.total+'">'+branch+side.done+'/'+side.total+'</span></span>'
}
function seriesNavigation(d,groups){
  const area=d.querySelector('section')
  const headings=all('.series',area)
  const links=groups.map(({id,title,count})=>
    '<button type="button" aria-controls="series-'+id+'" aria-label="'+esc(title)+'，'+count+' 关">'+
    '<span>'+esc(title)+'</span><small>'+count+' 关</small></button>')
  area.insertAdjacentHTML('beforebegin','<nav class="series-nav" aria-label="跳到系列">'+links.join('')+'</nav>')
  const buttons=all('.series-nav button',d)
  let active
  function highlight(){
    const bounds=area.getBoundingClientRect()
    const middle=bounds.top+bounds.height/2
    const index=headings.findLastIndex(h=>h.getBoundingClientRect().top<=middle)
    const current=buttons[Math.max(0,index)]
    if(active===current)return
    active?.removeAttribute('aria-current')
    current.setAttribute('aria-current','location')
    active=current
  }
  buttons.forEach((button,i)=>button.addEventListener('click',()=>{
    headings[i].scrollIntoView({block:'start'})
  }))
  area.addEventListener('scroll',highlight,{passive:true})
  area.addEventListener('toggle',highlight,true)
  highlight()
}
function taskMarks(l,i){
  const labels={locked:'未解锁',ready:'已解锁',done:'已通过'}
  return '<span class="task-marks">'+l.tasks.map((t,j)=>{
    const status=taskStatus(data,l,j,unlocked(i))
    return taskMark(t,status,' data-mark="任务'+(j+1)+' · '+taskCaption(t)+' · '+labels[status]+'"')
  }).join('')+'</span>'
}
function pendingSteps(l){
  const missing=i=>!data.done.includes(i)&&!data.waived?.includes(lessons[i].id)
  const stops=l.requires.filter(missing)
  // An earlier submission can predate the practice route that now leads here.
  return stops.length?stops:l.proofRequires.filter(missing)
}
function mapRows({number:ordinal,start,count,title}){
  return '<details class="chapter" open><summary><span class="ordinal">'+ordinal+'</span><strong>'+esc(title)+'</strong>'+routeCounts(routeProgress(data,lessons,start,count))+icon('down',17)+'</summary><div class="maplist">'+
    lessons.slice(start,start+count).map((l,k)=>{
      const i=start+k
      const scope=l.tasks.find(t=>t.scope)?.scope
      const tag=scope?'<b class="proof-scope">'+scope.label+'</b>':''
      const pending=unlocked(i)?[]:pendingSteps(l)
      const prerequisite=pending.length?
        '<small class="map-prerequisite">需完成 '+pending.map(number).join('、')+'</small>':''
      return navBtn(i,'maprow'+(data.done.includes(i)?' solved':''),badge(i)+'<span>'+(starred(l)?star+' ':'')+esc(l.name)+tag+prerequisite+'</span>'+taskMarks(l,i))
    }).join('')+'</div></details>'
}
function showDirectory(){
  const hero='<div class="hero">'+scenery('detach')+'<div><h3>证明完毕</h3>'+progressSummary()+
    primary('map','地图','map')+'</div></div>'
  const groups=[]
  for(const chapter of chapters){
    if(groups.at(-1)?.id!==chapter.series.id)groups.push({...chapter.series,count:0,chapters:[]})
    const group=groups.at(-1)
    group.chapters.push(chapter)
    group.count+=chapter.count
  }
  const series=groups.map(({id,title,count,chapters})=>{
    const start=chapters[0].start
    const counts=routeProgress(data,lessons,start,count)
    const {main,side}=counts
    return '<div class="series" id="series-'+id+'" data-series="'+id+'"><b>'+String(id).padStart(2,'0')+' '+esc(title)+'</b>'+routeCounts(counts)+'</div>'+
      '<progress aria-label="'+esc(title)+'关卡进度" max="'+(main.total+side.total)+'" value="'+(main.done+side.done)+'"></progress>'+
      '<div class="chapters">'+chapters.map(mapRows).join('')+'</div>'
  }).join('')
  const kinds='<div class="route-key task-key">'+Object.entries(taskLabels).map(([kind,label])=>
    '<span class="ready">'+taskSymbol(kind)+label+'</span>').join('')+'</div>'
  const key='<div class="route-key"><span>'+star+'综合挑战或拓展</span></div>'
  const d=dialog('关卡目录',hero+kinds+key+series,'atlas',
    actionBar(data.developer?textBtn('unlock','关卡解锁','code','btn dev-control'):'',textBtn('profiles','游玩档案','file')))
  d.querySelector('h2').insertAdjacentHTML('afterend',textBtn('locate','定位 '+number(session.at),'flag','locate'))
  seriesNavigation(d,groups)
  locateLevel(d)
}
function locateLevel(d){
  const current=d.querySelector('.maprow[aria-current="step"]')
  current.closest('details').open=true
  current.scrollIntoView({block:'center'})
  const area=d.querySelector('section')
  if(current.getBoundingClientRect().bottom+area.scrollTop<=area.getBoundingClientRect().bottom-10)area.scrollTop=0
  current.focus({preventScroll:true})
}
function locked(i){
  let previous=missingPrerequisite(data,lessons,i)
  if(previous===undefined)return
  // Show both the adjacent door and the first playable stop on the way.
  for(let k;(k=missingPrerequisite(data,lessons,previous))!==undefined;)previous=k
  const source=lessons[previous]
  const pending=pendingSteps(lessons[i])
  const showSteps=pending.length>1||pending.length===1&&pending[0]!==previous
  const needs=showSteps?'需先完成 '+pending.map(number).join('、')+'。':''
  const name=number(previous)+'「'+esc(source.name)+'」'
  const reason=source.optional?'可以从 '+name+' 开始，也可以先做其他题。':'请先完成主线 '+name+'。'
  dialog(esc(lessons[i].name)+' · 尚未解锁','<p>'+needs+reason+'</p>'+
    actionBar(textBtn('close','返回','back'),primary('map','地图','map')))
}

export {progressSummary,levelTitle,routeCounts,badge,art,header,fitHeader,showDirectory,locateLevel,locked}
