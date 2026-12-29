import {starred,levelTags} from '../course/advanced.js'
import {parts} from '../core/components.js'
import {taskMark,taskSymbol} from './task-mark.js'
import {taskLabels,taskCaption} from '../course/lessons.js'
import {taskStatus,missingPrerequisite,routeProgress} from '../course/progress.js'
import {icon} from '../assets/art.js'
import {emblem,scenery} from '../assets/scenery.js'
import {soundSettings,audible} from '../assets/sound.js'
import {$,all,esc,btn,textBtn} from './dom.js'
import {lessons,chapters,number,data,hardMode,session,unlocked,nextOpen} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {dialog,actionBar,primary} from './dialogs.js'
import {hideTooltip} from './tooltip.js'

const star='<span class="level-star" aria-hidden="true">★</span>'
// Normalize each perimeter to whole dash cycles, including at small sizes.
const routeRing=side=>'<svg class="route-circle'+(side?' branch':'')+'" aria-hidden="true" viewBox="0 0 16 16">'+
  '<circle cx="8" cy="8" r="6.5" pathLength="60"/></svg>'
const circle=routeRing(false),branch=routeRing(true)
const badgeOutline='<svg class="badge-outline" aria-hidden="true"><rect width="100%" height="100%" rx="7" pathLength="160"/></svg>'
const stopRing='<svg class="stop-ring" aria-hidden="true" viewBox="0 0 32 32"><circle cx="16" cy="16" r="14.75" pathLength="100"/></svg>'
function badge(i,done=false){
  const style=(lessons[i].optional?' branch':'')+(starred(lessons[i])?' challenge':'')+(done?' done':'')
  return '<span class="brief-id'+style+'">'+(lessons[i].optional?badgeOutline:'')+(done?icon('check',15):'')+number(i)+'</span>'
}
const levelTitle=lesson=>esc(lesson.name)+(starred(lesson)?'&#8239;'+star:'')
// The outer button keeps the same hit area and keyboard order for both shapes.
const challengeShape='<svg class="stop-star" aria-hidden="true" viewBox="0 0 44 44">'+
  '<path d="M20 4.6Q22 .6 24 4.6L29.2 14L39.7 16Q43 16.6 40.6 19.2L33.1 27L34.5 37.4Q35 40.8 31.8 39.3L22 34.8L12.2 39.3Q9 40.8 9.5 37.4L10.9 27L3.4 19.2Q1 16.6 4.3 16L14.8 14Z"/></svg>'
const art=emblem('detach')
const logo='<span class="course-seal">'+art+'</span>'
const levelName=i=>[levelTags(lessons[i]),number(i)].filter(Boolean).join(' · ')+' '+lessons[i].name+' · '+[...new Set(lessons[i].tasks.map(taskCaption))].join('、')+(data.done.includes(i)?' · 已通关':'')
const navBtn=(i,style,content)=>btn('level:'+i,levelName(i),null,style+(lessons[i].optional?' branch':'')+(starred(lessons[i])?' challenge':''),
  (i===session.at?'aria-current="step" ':'')+(unlocked(i)?'':'aria-disabled="true" data-blocked'),content)
// Current position and saved completion are independent, including across chapters.
function levelStop(i,chapter){
  const done=data.done.includes(i),n=i-chapter.start+1
  const state=[i===session.at?'here':'',done?'done':''].filter(Boolean).join(' ')
  const label=done?icon('check'):starred(lessons[i])?'<span class="stop-index'+(n>9?' double':'')+'">'+n+'</span>':n
  const outline=starred(lessons[i])?challengeShape:lessons[i].optional?stopRing:''
  return navBtn(i,state,outline+label)
}
function adjacentStops(offset){
  const chapter=chapters[session.lesson.chapterIndex+offset]
  if(!chapter)return ''
  const count=Math.min(2,chapter.count)
  const start=chapter.start+(offset<0?chapter.count-count:0)
  const side=offset<0?'previous':'next'
  return '<span class="adjacent '+side+'" role="group" aria-label="'+(offset<0?'上一章':'下一章')+' · '+esc(chapter.title)+'">'+
    Array.from({length:count},(_,j)=>levelStop(start+j,chapter)).join('')+'</span>'
}
function header(){
  hideTooltip()
  const audio=audible(soundSettings.read())
  const chapter=chapters[session.lesson.chapterIndex]
  const title=workspace.phone?session.lesson.name:'证明完毕'
  $('header').innerHTML=btn('map',workspace.phone?'地图 · '+levelName(session.at):'证明完毕 · 地图',null,'course-switch'+(title.length>7?' long-title':''),'aria-haspopup="dialog"',
    logo+(workspace.phone?badge(session.at,data.done.includes(session.at)):'')+'<strong>'+(workspace.phone?levelTitle(session.lesson):esc(title))+'</strong>'+icon('down',16))+
    (workspace.phone?'':'<nav class="play-stops" aria-label="关卡导航">'+adjacentStops(-1)+
      '<span class="chapter-stops">'+Array.from({length:chapter.count},(_,j)=>levelStop(chapter.start+j,chapter)).join('')+'</span>'+
      adjacentStops(1)+'</nav>')+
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
  return (session.lesson.text?textBtn('preface','前言','scroll','headbtn'):'')+
    (session.lesson.hints.length?btn('hint','提示',null,'headbtn brief-tip','',bulb+'<span>提示</span>'):'')+
    reference+textBtn('sound',sound,glyph,'headbtn','data-silent')+settings
}
function fitHeader(){
  const bar=$('header'),title=bar.querySelector('.course-switch'),tools=bar.querySelector('.head-tools')
  if(!tools||!bar.clientWidth)return
  if(!workspace.phone){
    // Keep both chapter shortcuts ahead of tool labels when space is tight.
    const route=bar.querySelector('.play-stops'),brand=title.querySelector('strong')
    brand.hidden=false
    route.classList.remove('chapter-only','compact','nearest','tight')
    const labels=all('button span',tools)
    for(const label of labels)label.hidden=false
    const right=bar.getBoundingClientRect().right-parseFloat(getComputedStyle(bar).paddingRight)
    const crowded=()=>tools.getBoundingClientRect().right>right+.5
    while(labels.length&&crowded())labels.pop().hidden=true
    if(crowded())route.classList.add('compact')
    if(crowded())route.classList.add('nearest')
    if(crowded())brand.hidden=true
    if(crowded())route.classList.add('chapter-only')
    if(crowded())route.classList.add('tight')
    return
  }
  const extras=all('button:not([data-do=settings])',tools)
  for(const b of extras)b.hidden=false
  tools.classList.remove('icons-only')
  const boundary=title.getBoundingClientRect().right+10
  if(tools.getBoundingClientRect().left<boundary)tools.classList.add('icons-only')
  while(extras.length&&tools.getBoundingClientRect().left<boundary)extras.pop().hidden=true
}
function routeCounts({main,side}){
  return '<span class="route-count"><span aria-label="主线任务 '+main.done+'/'+main.total+'">'+circle+main.done+'/'+main.total+'</span>'+
    '<span aria-label="支线任务 '+side.done+'/'+side.total+'">'+branch+side.done+'/'+side.total+'</span></span>'
}
function totals({main,side},path){
  if(path==='main')return main
  if(path==='side')return side
  return {done:main.done+side.done,total:main.total+side.total}
}
function updateOverview(d,path){
  const {done,total}=totals(routeProgress(data,lessons),path)
  const matches=(l,i)=>l.optional===(path==='side')&&(done===total||!data.done.includes(i))&&unlocked(i)
  const selected=path==='all'?-1:matches(session.lesson,session.at)?session.at:lessons.findIndex(matches)
  const next=selected<0?nextOpen():selected
  const label=data.done.includes(next)?'重温':lessons[next].optional?'继续支线':'继续主线'
  d.querySelector('.hero>div').innerHTML='<h3>证明完毕</h3><p>'+done+' / '+total+' 个任务</p>'+primary('level:'+next,label,'flag')
  for(const series of all('.series',d)){
    const group=lessons.filter(l=>l.config.series.id===Number(series.dataset.series))
    const counts=totals(routeProgress(data,group),path)
    const bar=series.nextElementSibling
    bar.max=counts.total
    bar.value=counts.done
  }
}
function pathFilter({main,side}){
  const choice=(id,name,n,symbol='')=>'<button type="button" data-path="'+id+'" aria-pressed="'+(id==='all')+'" aria-label="'+name+' · '+n+' 个任务">'+symbol+name+'<b>'+n+'</b></button>'
  return '<nav class="path-filter" aria-label="按路线筛选">'+choice('all','全部',main.total+side.total)+
    choice('main','主线',main.total,circle)+choice('side','支线',side.total,branch)+'</nav>'
}
function showPath(d,path){
  const area=d.querySelector('section')
  const top=area.getBoundingClientRect().top
  const chapter=all('.chapter',area).find(c=>c.getBoundingClientRect().bottom>top)
  const y=chapter?.getBoundingClientRect().top
  d.dataset.path=path
  for(const b of all('button[data-path]',d))b.setAttribute('aria-pressed',b.dataset.path===path)
  updateOverview(d,path)
  if(chapter&&y<area.getBoundingClientRect().bottom){
    // Stay in the same chapter even if earlier chapters change height.
    const rect=chapter.getBoundingClientRect()
    area.scrollTop+=rect.top-Math.max(y,top-rect.height+44)
  }
}
function taskMarks(l,i){
  const labels={locked:'未解锁',ready:'已解锁',done:'已通过'}
  return '<span class="task-marks">'+l.tasks.map((t,j)=>{
    const status=taskStatus(data,l,j,unlocked(i))
    return taskMark(t,status,' data-mark="任务'+(j+1)+' · '+taskCaption(t)+' · '+labels[status]+'"')
  }).join('')+'</span>'
}
function missingResults(l){
  return l.requires.filter(i=>lessons[i].optional&&!data.done.includes(i)&&!data.waived?.includes(lessons[i].id))
}
function mapRows({number:ordinal,start,count,title}){
  return '<details class="chapter" open><summary><span class="ordinal">'+ordinal+'</span><strong>'+esc(title)+'</strong>'+routeCounts(routeProgress(data,lessons.slice(start,start+count)))+icon('down',17)+'</summary><div class="maplist">'+
    lessons.slice(start,start+count).map((l,k)=>{
      const i=start+k
      const scope=l.tasks.find(t=>t.scope)?.scope
      const tag=scope?'<b class="proof-scope">'+scope.label+'</b>':''
      const uses=new Set(l.tasks.flatMap(t=>(t.citedBy||[]).map(d=>d.index)).filter(j=>j!==i))
      const output=l.rewards.length?l.rewards.map(k=>parts[k][0]).join(' · '):
        uses.size?'成果用于 '+Array.from(uses,number).slice(0,2).join('、')+(uses.size>2?' 等关卡':''):''
      const pending=missingResults(l)
      const prerequisite=pending.length&&!unlocked(i)?'需 '+pending.map(number).join('、')+' 的成果':''
      const detail=prerequisite||(output!==l.name?output:'')
      const reward=detail?'<small class="map-parts">'+esc(detail)+'</small>':''
      return navBtn(i,'maprow'+(data.done.includes(i)?' solved':''),badge(i)+'<span>'+levelTitle(l)+tag+reward+'</span>'+taskMarks(l,i))
    }).join('')+'</div></details>'
}
function showMap(){
  const hero='<div class="hero">'+scenery('detach')+'<div></div></div>'
  const titles=new Map(chapters.map(c=>[c.series.id,c.series.title]))
  const series=[...titles].map(([id,title])=>{
    const cs=chapters.filter(c=>c.series.id===id),start=cs[0].start,n=cs.reduce((acc,c)=>acc+c.count,0)
    const counts=routeProgress(data,lessons.slice(start,start+n))
    return '<div class="series" data-series="'+id+'"><b>'+String(id).padStart(2,'0')+' '+esc(title)+'</b>'+routeCounts(counts)+'</div><progress aria-label="'+esc(title)+'任务进度"></progress>'+
      '<div class="chapters">'+cs.map(mapRows).join('')+'</div>'
  }).join('')
  const kinds='<div class="route-key task-key">'+Object.entries(taskLabels).map(([kind,label])=>
    '<span class="ready">'+taskSymbol(kind)+label+'</span>').join('')+'</div>'
  const key='<div class="route-key"><span>'+star+'挑战或元件拓展</span><span>✓ 已通关</span></div>'
  const d=dialog('地图',hero+kinds+key+series,'atlas',
    actionBar(session.lesson.optional&&!data.done.includes(session.at)?textBtn('skip-level','跳过本关','skip'):'',
      data.developer?textBtn('unlock','关卡解锁','code','btn dev-control'):'',textBtn('profiles','游玩档案','file')))
  const header=d.querySelector('header')
  header.insertAdjacentHTML('afterend',pathFilter(routeProgress(data,lessons)))
  updateOverview(d,'all')
  d.querySelector('.path-filter').addEventListener('click',e=>{
    const button=e.target.closest('button[data-path]')
    if(button)showPath(d,button.dataset.path)
  })
  const options=[...titles].map(([i,title])=>'<option value="'+i+'">'+i+' · '+esc(title)+'</option>').join('')
  d.querySelector('h2').insertAdjacentHTML('afterend',
    '<select class="series-jump" aria-label="跳到系列"><option value="">跳到系列</option>'+options+'</select>'+
    textBtn('locate','定位 '+number(session.at),'flag','locate'))
  d.querySelector('.series-jump').addEventListener('change',({target})=>{
    if(!target.value)return
    d.querySelector('[data-series="'+target.value+'"]').scrollIntoView({block:'start'})
    target.value=''
  })
  locateLevel(d)
}
function locateLevel(d){
  const current=d.querySelector('[aria-current]')
  if(d.dataset.path&&d.dataset.path!=='all'&&current.classList.contains('branch')!==(d.dataset.path==='side'))showPath(d,'all')
  current.closest('details').open=true
  current.scrollIntoView({block:'center'})
  const area=d.querySelector('section')
  if(current.getBoundingClientRect().bottom+area.scrollTop<=area.getBoundingClientRect().bottom-10)area.scrollTop=0
  current.focus({preventScroll:true})
}
function locked(i){
  const previous=missingPrerequisite(data,lessons,i)
  if(previous===undefined)return
  const source=lessons[previous]
  const pending=missingResults(lessons[i])
  const needs=pending.length?'本关需要 '+pending.map(number).join('、')+' 的成果。':''
  const name=number(previous)+'「'+esc(source.name)+'」'
  const reason=source.optional?'可以从 '+name+' 开始，也可以先做其他题。':'请先完成主线 '+name+'。'
  dialog(esc(lessons[i].name)+' · 尚未解锁','<p>'+needs+reason+'</p>'+
    actionBar(textBtn('close','返回','back'),primary('level:'+previous,'前往 '+number(previous),'flag')))
}

export {levelTitle,routeCounts,badge,art,header,fitHeader,showMap,locateLevel,locked}
