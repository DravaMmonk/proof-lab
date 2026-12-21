import {applyTheme} from './theme.js'
import {taskStatus,actions,targets,applyProgress,aboutGesture} from '../course/progress.js'
import {icon} from '../assets/art.js'
import {soundSettings,audible} from '../assets/sound.js'
import {all,esc,btn,textBtn} from './dom.js'
import {lessons,chapters,number,archive,profileId,data,locate,session,persist,save,unlocked,nextOpen,activatePlayer,playerProgress} from '../course/session.js'
import {levelTitle,circle,art,showMap} from './map.js'
import {render,go} from '../board/board.js'
import {dialog,topDialog,close,closeAll,actionBar,primary} from './dialogs.js'
import {gameVersion} from './release.js'

function developerLinks(){
  if(!data.developer)return ''
  return '<h3>开发者功能</h3><div class="settings-links">'+
    textBtn('curriculum','开发纲要','book','btn dev-control')+
    textBtn('lean-report','Lean 核验','check','btn dev-control')+
    textBtn('config','导出本关配置','code','btn dev-control')+'</div>'
}
function exportConfig(){
  if(!data.developer)return
  const src=JSON.stringify(lessons[session.at].config,null,2)+'\n'
  const filename=session.lesson.id+'.json'
  dialog('导出本关配置','<h3>'+number(session.at)+'　'+esc(session.lesson.name)+'</h3><p>包含本关全部任务的题面、案例、元件规则、初始接线、参考答案、提示和通关结语。个人方案与进度另行保存。</p>'+
    '<a class="all-configs btn dev-control" href="./generated/proof-levels-v2.zip" download>'+icon('code',17)+'下载全部关卡配置（含参考答案）</a>'+
    textBtn('get-proof','导出当前任务证明图','save','btn dev-control')+
    '<p class="sub">证明图 JSON 包含当前接线在所有案例中的推断结果，保留未完成的输入。仅供开发检查，不包含个人档案。</p>'+
    '<pre class="config-preview" tabindex="0">'+esc(src)+'</pre>'+
    actionBar(textBtn('copy','复制 JSON','copy','btn dev-control'),textBtn('get-config','下载 '+filename,'save','btn dev-control')),'reading')
}
async function showVerification(){
  if(!data.developer)return
  const d=dialog('Lean 离线核验','正在读取本版报告…','reading')
  const section=d.querySelector('section')
  try{
    const response=await fetch('./generated/verification.json',{cache:'no-store'})
    if(!response.ok)throw Error()
    const r=await response.json()
    if(!d.open||!data.developer)return
    const expected=lessons.flatMap(l=>l.tasks.flatMap(t=>t.cases.map((_,i)=>[l.id,t.taskId,i+1])))
    if(r.rows.length!==expected.length||r.rows.some((row,i)=>[row.level,row.task,row.case].some((v,j)=>v!==expected[i][j])))throw Error()
    const detail=l=>r.rows.filter(row=>row.level===l.id).map(row=>{
      const deps=[...new Set(row.checks.flatMap(n=>r.axioms[n]))]
      const n=l.tasks.findIndex(t=>t.taskId===row.task)+1
      const task=l.tasks[n-1]
      if(row.scope!==task.config.scope)throw Error()
      const note=task.scope?task.scope.label+'已通过 Lean 核验。'+task.scope.note:
        row.kind==='subgoals'?'已核对局部假设与剩余目标，由后续任务补全。':'参考答案已通过 Lean 核验。'
      const assumptions=row.assumptions?.map(v=>v.term+' : '+v.type).join('\n')
      return '<details class="origin"><summary>'+esc(l.number+' '+l.name)+' · 任务 '+n+' · 案例 '+row.case+'</summary><p>'+
        note+'</p>'+(assumptions?'<p>给定前提</p><pre>'+esc(assumptions)+'</pre>':'')+
        '<p>公理依赖　'+esc(deps.join('、')||'无')+'</p><pre>'+esc(row.checks.join('\n'))+'</pre></details>'
    }).join('')
    const blocks=chapters.map(c=>{
      const levels=lessons.slice(c.start,c.start+c.count)
      return '<details class="origin"><summary>'+esc(c.series.title+' · '+c.title)+'　'+c.count+' 关</summary>'+levels.map(detail).join('')+'</details>'
    }).join('')
    section.innerHTML='<h3>'+r.levels+' 关 · '+r.tasks+' 个任务 · '+r.cases+' 个案例</h3><p>'+esc(r.version.split(',')[0].replace(' (version',''))+
      ' 已离线检查 '+(r.cases-r.subgoals)+' 个完整案例和 '+r.subgoals+' 个子目标练习。玩家接线仍由游戏本地判定。</p>'+
      actionBar('<a class="btn dev-control" href="./generated/References.lean" download>Lean 源码</a>','<a class="btn dev-control" href="./generated/verification.json" download>核验报告</a>')+
      '<h3>本关参考答案</h3>'+detail(lessons[session.at])+'<h3>全部章节</h3>'+blocks+
      '<p class="sub">核验范围包括所有标有“可检验”的实例。在按项目说明准备好 Mathlib、PNT+ 和零点理论依赖后，可单独检查源码。</p><pre>lake env lean References.lean</pre><p class="sub">源码 SHA-256</p><pre>'+esc(r.sourceSHA256)+'</pre>'
  }catch{section.textContent='未能获取与当前课程匹配的核验报告，请刷新后重试。'}
}
async function showCurriculum(){
  if(!data.developer)return
  const d=dialog('开发纲要','正在读取纲要…','plan')
  try{
    const {mountPlan}=await import('../developer/curriculum.js')
    if(d.open&&data.developer)mountPlan(d,lessons)
  }catch{d.querySelector('section').textContent='读取失败，请关闭后重试。'}
}
function syncDeveloper(){
  document.documentElement.toggleAttribute('data-developer',data.developer)
  for(const group of all('.developer-tools'))group.innerHTML=developerLinks()
}
function setDeveloper(enabled){
  if(data.developer===enabled)return
  data.developer=enabled
  syncDeveloper()
  save()
  render(true)
}
function logButton(){
  return btn('changelog','更新日志 · 测试版 '+gameVersion,null,'log-link','aria-haspopup="dialog"',
    icon('scroll',19)+'<span>更新日志</span><b>测试版 '+esc(gameVersion)+'</b>'+icon('taskNext',16))
}
function changeItem(change){
  const sep=change.indexOf('｜')
  if(sep<1)return '<li>'+esc(change)+'</li>'
  return '<li><strong>'+esc(change.slice(0,sep))+'</strong> '+esc(change.slice(sep+1))+'</li>'
}
async function showChangelog(){
  const d=dialog('更新日志','正在读取更新日志…','reading changelog bottom-sheet')
  const section=d.querySelector('section')
  try{
    const response=await fetch(new URL('../changelog.json',import.meta.url),{cache:'no-store'})
    if(!response.ok)throw Error()
    const {entries}=await response.json()
    if(!d.open)return
    section.innerHTML=entries.map(({version,date,changes,pending})=>{
      const badge=pending?'未推送':version===gameVersion?'当前版本':''
      return '<article><h3>v'+esc(version)+(badge?'<span>'+badge+'</span>':'')+
        '<time datetime="'+esc(date)+'">'+esc(date)+'</time></h3><ul>'+
        changes.map(changeItem).join('')+'</ul></article>'
    }).join('')
  }catch{
    section.textContent='暂时无法读取更新日志，请稍后重试。'
  }
}
function showAbout(){
  const sequence=aboutGesture()
  const d=dialog('证明完毕','<div class="about">'+btn('emblem','证明完毕图标',null,'about-icon','data-silent',art)+'<h3>项与类型</h3></div>'+logButton()+'<p>用接线构造对象、定义函数、证明命题。游戏在浏览器内检查本课程涵盖的类型规则，支持的表达式限于关卡元件。玩家接线由游戏本地检查。内置参考答案已另行通过 Lean 离线核验。</p><p>工作台、场景与音效改编自 DravaMmonk 的 <a href="https://github.com/DravaMmonk/games" target="_blank" rel="noopener">games</a>。本版重新编写了关卡和类型检查逻辑。</p><a href="./LICENSE.txt" target="_blank">查看许可说明</a>')
  let closedAt
  d.addEventListener('click',e=>{
    if(e.target.closest('.about-icon'))sequence.tap(performance.now())
    else if(e.target!==d&&!e.target.closest('[data-do=close]'))sequence.interrupt()
  },true)
  d.addEventListener('beforetoggle',e=>{
    if(e.newState==='closed')closedAt=performance.now()
  })
  d.addEventListener('close',()=>{
    if(!sequence.close(closedAt??performance.now()))return
    setDeveloper(!data.developer)
    if(!unlocked(session.at))go(nextOpen())
    else if(taskStatus(data,lessons[session.at],session.taskIndex,true)==='locked')go(session.at,false,0)
  },{once:true})
}
function manageProfiles(){
  save()
  const rows=archive.profiles.map(({id,name})=>{
    const current=id===profileId
    const play=current?data:playerProgress(id)
    const wins=play.done.map(i=>lessons[i])
    const stars=wins.filter(l=>l.optional).length
    const last=lessons[locate(play.at)]||lessons[0]
    return '<article class="profile-row'+(current?' current':'')+'"><h3>'+esc(name)+(current?' <small>当前档案</small>':'')+'</h3>'+
      '<p>'+circle+' '+(wins.length-stars)+'　★ '+stars+'　·　'+last.number+' '+levelTitle(last)+'</p><div>'+
      (current?'':textBtn('switchProfile:'+id,'切换','flag'))+textBtn('renameProfile:'+id,'重命名')+
      (current?'':textBtn('deleteProfile:'+id,'删除','','btn danger'))+'</div></article>'
  }).join('')
  dialog('游玩档案','<p>每个档案单独保存通关进度、元件和拼装方案。新档案从第一关开始。</p>'+
    actionBar(primary('newProfile','新建档案','plus'))+'<p class="form-error" role="alert"></p><div class="stack">'+rows+'</div>','bottom-sheet')
}
function editProfile(id){
  const entry=archive.profiles.find(p=>p.id===id)
  let n=archive.serial+1
  while(archive.profiles.some(p=>p.name==='档案 '+n))n++
  const d=dialog(entry?'重命名档案':'新建档案','<label>档案名称<input id="name" maxlength="20" value="'+esc(entry?.name??'档案 '+n)+'"></label>'+
    '<p class="form-error" role="alert"></p>'+actionBar(textBtn('close','取消'),primary(entry?'saveProfile:'+id:'createProfile',entry?'保存':'创建并开始')),'bottom-sheet')
  d.querySelector('input').select()
}
function updateProfile(action,id,name){
  try{
    persist([action,id,name])
  }catch(e){
    topDialog().querySelector('.form-error').textContent=e.name==='Error'?e.message:'无法保存档案，请检查浏览器存储空间。'
    return
  }
  if(action==='create'||action==='switch'){
    activatePlayer()
    applyTheme(data.theme)
    syncDeveloper()
    const index=locate(data.at)
    go(unlocked(index)?index:nextOpen())
  }else{
    close();close();manageProfiles()
  }
}
function manageProgress(){
  const level=lessons[session.at],chapter=level.chapter.title,series=level.config.series?.title||'数学基础'
  const options=actions.map(([key,label])=>{
    const batch=targets(lessons,level,key),count=batch.length,n=batch.reduce((sum,l)=>sum+l.tasks.length,0)
    const scope=key==='finishLevel'?level.number+' '+level.name:key==='unlockAll'?'全部系列':key.endsWith('Chapter')?chapter:series
    const detail=key==='finishLevel'?scope+' · '+n+' 个任务':scope+' · '+count+' 关 · '+n+' 个任务'
    return '<label><input type="radio" name="progress-action" value="'+key+'"><span>'+label+'</span>'+
      '<small>'+esc(detail)+'</small></label>'
  }).join('')
  const d=dialog('关卡解锁','<div class="progress-options">'+options+'</div>'+
    '<p class="sub">解锁仅开放全部所选任务，当前方案保持不变。通关会逐任务填入参考答案并标记通过，原有方案保留。</p>'+
    '<p class="form-error" role="alert"></p>'+actionBar(textBtn('close','取消'),textBtn('apply-progress','确认','code','btn dev-control','disabled')),'bottom-sheet progress-dialog')
  d.addEventListener('change',e=>{
    const button=d.querySelector('[data-do=apply-progress]')
    button.disabled=false
    const label=e.target.value.startsWith('finish')?'确认通关':'确认解锁'
    button.querySelector('span').textContent=label
    button.title=label
    button.setAttribute('aria-label',label)
  })
}
function confirmProgress(){
  const d=topDialog(),choice=d.querySelector('input:checked')?.value
  if(!choice)return
  try{
    const count=applyProgress(data,lessons,lessons[session.at],choice)
    if(choice.startsWith('finish'))go(session.at,true)
    else{closeAll();save();render(true)}
    showMap()
    const note=document.createElement('p')
    note.className='progress-note'
    note.setAttribute('role','status')
    note.textContent=(choice.startsWith('finish')?'已填入参考答案并通关 ':'已解锁 ')+count+' 关'
    topDialog().querySelector('section').prepend(note)
    topDialog().querySelector('section').scrollTop=0
  }catch(e){d.querySelector('.form-error').textContent=e.message}
}
function settings(){
  const audio=soundSettings.read()
  dialog('设置','<div class="quick-tools">'+(session.lesson.hints.length?textBtn('hint','提示','hint'):'')+textBtn('book','百科','book')+textBtn('guide','操作指南','guide')+textBtn('map','地图','map')+'</div><h3>主题</h3><div class="play-themes">'+['cartoon','paper','night'].map((id,i)=>
    btn('theme:'+id,['卡通','简约','夜间'][i],null,'','aria-pressed="'+(data.theme===id)+'"','<i class="theme-swatch swatch-'+id+'"></i>'+['卡通','简约','夜间'][i])).join('')+
    '</div><h3>公式字体</h3><div class="play-themes math-fonts">'+['qed','mono'].map((id,i)=>
      btn('math-font:'+id,i?'原版等宽':'QED Math',null,'','aria-pressed="'+((data.mathFont||'qed')===id)+'"','<b aria-hidden="true">∀ x : A₂, P x → Q</b>'+(i?'原版等宽':'QED Math'))).join('')+
    '</div><h3>音效</h3><div class="volume">'+btn('restoreSound','音效',audible(audio)?'sound':'mute','volume-btn','data-silent')+
    '<input aria-label="音量" id="volume" type="range" min="0" max="100" value="'+audio.volume+'"><output id="vol">'+audio.volume+'%</output></div>'+
    '<div class="settings-links">'+textBtn('profiles','游玩档案','file')+textBtn('about','关于证明完毕','info')+'</div><div class="developer-tools">'+developerLinks()+'</div>'+logButton()+'<p class="sub">当前档案 · '+esc(archive.profiles.find(p=>p.id===profileId).name)+'，自动保存在此浏览器。</p>')
}

export {exportConfig,showVerification,showCurriculum,syncDeveloper,showChangelog,showAbout,manageProfiles,editProfile,updateProfile,manageProgress,confirmProgress,settings}
