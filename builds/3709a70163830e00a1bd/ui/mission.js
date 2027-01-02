import {observationRows} from './experiment.js'
import {illustration} from './intro-figure.js'
import {mastery} from '../course/advanced.js'
import {notationKey} from '../board/notation-key.js'
import {mathText} from '../board/math-text.js'
import {casePicker,caseActions,caseCount,casePosition,revealCase,markCase,conditionPanel} from './case-picker.js'
import {taskMark} from './task-mark.js'
import {notation,compact} from '../board/notation.js'
import {displayType} from '../core/proof.js'
import {taskStatus,solved} from '../course/progress.js'
import {parts} from '../core/components.js'
import {findEntries,taskCaption} from '../course/lessons.js'
import {icon,picture,partArt} from '../assets/art.js'
import {$,esc,formulaMarkup,slotFormula,clamp,btn,textBtn,code} from './dom.js'
import {lessons,sources,data,hardMode,session} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {badge,levelTitle} from './map.js'
import {dialog,actionBar,primary,fitActions} from './dialogs.js'

const restriction=(lesson=session.lesson)=>lesson.restriction?'<span class="restriction">'+esc(lesson.restriction)+'</span>':''
function taskSwitcher(level,step){
  if(level.tasks.length===1){
    const status=taskStatus(data,level,0,true)
    const label=taskCaption(level.tasks[step])+(status==='done'?' · 已通过':'')
    return taskMark(level.tasks[step],status,' role="img" aria-label="'+label+'" title="'+label+'"')
  }
  return '<div class="task-switcher" role="group" aria-label="切换任务">'+level.tasks.map((item,i)=>{
    const status=taskStatus(data,level,i,true),locked=status==='locked'
    const label='任务'+(i+1)+' · '+taskCaption(item)+(locked?' · 未解锁':status==='done'?' · 已通过':'')
    const skip=status==='ready'&&level.tasks.slice(0,i).some(prev=>!solved(data,level,prev))
    return btn('task:'+i,label,null,skip?'dev-control':status,
      'aria-pressed="'+(i===step)+'"'+(locked?' disabled':' data-objective="'+esc(item.task)+'"'),taskMark(item,status))
  }).join('')+'</div>'
}
export function briefText(index,step,lesson,task,full,returning){
  const missing=lesson.tray.filter(k=>sources.has(k)&&lesson.blocked[k]&&!session.library.parts.has(k))
  const cited=[...task.given,...Object.values(task.laws||{})].filter(g=>g.origins)
  return '<div class="brief-text">'+taskSwitcher(lessons[index],step)+
    '<p class="objective">'+(lesson.scope?'<b class="proof-scope">'+lesson.scope.label+'</b>':'')+formulaMarkup(full(lesson.task).replace(/ ↔ /g,'\u00a0↔\u00a0'))+restriction(lesson)+
    missing.map(k=>{
      const o=sources.get(k)
      return textBtn('source:'+o.index+'/'+o.task+'/'+k,'补做「'+parts[k][0]+'」','flag','review-button')
    }).join('')+
    (cited.length?textBtn('sources',cited.some(g=>g.blocked)?'补做前置成果':'前置成果','book','review-button'):'')+
    (returning?textBtn('return-source','返回原题','undo','review-button'):'')+
    (task.assessment==='noChoice'?textBtn('dependencies','查看依赖','code','review-button'):'')+'</p></div>'
}
let caseLesson,caseScroll
function mission(){
  const grid=$('case-panel')?.querySelector('.case-grid')
  if(caseLesson!==session.lesson){
    caseLesson=session.lesson
    caseScroll=undefined
  }else if(grid?.clientWidth)caseScroll=casePosition(grid)
  $('case-panel')?.remove()
  const diagram=session.lesson.presentation.diagram&&session.task.given[0]
  const {full,givenLabel,goalLabel,proofs}=notation(session.task)
  const goals=session.task.goals.map((_,i)=>goalLabel(i))
  const proof=session.lesson.presentation.mode==='proof'
  const prefix=proof?'⊢ ':''
  const formula=[],short=[]
  if(proof)for(const [i,{term,type,label}] of session.task.given.entries()){
    const value=full(displayType(type))
    const comma=i+1<session.task.given.length?',':''
    formula.push((proofs.get('s'+i)??full(label||term))+' : '+value+comma)
    short.push(compact(givenLabel(i,value))+comma)
  }
  formula.push(prefix+goals.join('、'))
  short.push(prefix+goals.map(compact).join('、'))
  const detail=short.join(' ')!==formula.join(' ')?' data-type-tip="'+esc(formula.join(' '))+'" tabindex="0"':''
  if(workspace.casesOpen&&session.task.workshop){
    const count=caseCount(session.lesson,session.task,session.report)
    session.caseIndex=clamp(session.caseIndex,0,Math.max(0,count-1))
  }
  $('mission').classList.toggle('shut',workspace.phone&&workspace.closed&&!workspace.casesOpen)
  $('mission').innerHTML='<div class="mission-copy" id="brief"><div class="brief-head '+(session.lesson.name.length>=6?'long-title':'')+'">'+badge(session.at)+'<h1>'+levelTitle(session.lesson)+'</h1></div>'+
    (workspace.casesOpen?casePicker(session.lesson,session.task,
      session.caseIndex,session.report,session.checked&&session.report.pass,hardMode(),
      observationRows(session.lesson,session.board,session.task,session.report,workspace.watched)):
      session.lesson.hasCases?'<div id="case-panel" hidden></div>':'')+
    briefText(session.at,session.taskIndex,session.lesson,session.task,full,session.sourceTrail.length)+
    (diagram?'<div class="judgment"><span><b>'+esc(mathText(diagram.term))+'</b><small>项</small></span><em>:</em><span><b>'+esc(mathText(displayType(diagram.type)))+'</b><small>类型</small></span></div>':
    '<div class="formula'+(short.join(' ').length>48?' long':'')+'"'+detail+'>'+short.map(code).join(' ')+'</div>')+
    '</div>'
  if(workspace.casesOpen){
    const panel=$('case-panel')
    if(!workspace.phone){
      $('mission').after(panel)
      panel.insertAdjacentHTML('afterbegin','<div class="case-tools"><b>案例</b>'+caseActions()+'</div>')
    }
    revealCase(panel,caseScroll)
    markCase(panel,workspace.selectedCase)
  }
  alignTools()
}
function alignTools(){
  if(!workspace.phone)return
  const height=workspace.closed&&!workspace.casesOpen?(document.body.clientHeight<=686?5:0):$('mission').offsetHeight+10
  $('level').style.setProperty('--task-height',height+'px')
}
function introduction(){
  dialog('操作指南','<div class="guide-list">'+[
    ['flag','三种题型','立方体表示构造，齿轮表示定义。用接线做出对象或函数。提交时会检验全部要求。盾牌表示证明。你需要从题面给出的条件推出结论，举例不能代替推导。'],
    ...(session.lesson.hasCases?[
      ['cases','案例',(workspace.phone?'点底部的「案例」，左右滑动查看各列。收起案例时会暂时隐藏读数和观察标记。':'左侧栏常显案例。左右拖动、滚动滚轮或用方向键查看各列。')+'每列是一组输入，边框标出当前案例。点任意格子切换所有卡片的读数。点信息图标查看计算记录，点眼睛图标在画布上回放，再点一次停止。选中输入卡、输出卡或元件后点「观察」，可按字母对照各案例的实际读数。再点「观察」、卡片的观察边框或任一处字母即可取消。改动接线后，数值随之更新。旗子标出预期结果或一组合格示例。点信息图标可区分示例和实际读数。对勾表示已通过验证。横线表示暂时没有可显示的值。'],
      ['eye','读数','布尔函数的两位数字或斜线两侧依次对应假、真，0 表示假，1 表示真。双输入函数先按第一项分组，再按第二项读。函数按当前列的参数计算，显示这次调用的结果。一次案例调用同一元件多次时，单个读数显示最后一次结果。']
    ]:[]),
    ['lock','难度','在设置中切换普通和困难，接线与进度保留。困难模式只显示自己的计算结果，接线时不筛选匹配的类型，提交时只报告整体验证结果。'],
    ['book','亲手做出元件','基础规则随课程引入。构造、定义和证明都能产出元件，全关通过后可在后续关卡取用。在「全部元件」筛选「我的元件」，长按查看来源。点来源任务，展开「元件源头索引」，就能逐层查看自己的接线、题设和基础规则。'],
    ['wire','接线','点卡面可选中卡片、查看详情或移动。接线时先点一个端口，再点另一端。也可以直接拖线。一个输出能接多处。'+(workspace.phone?'点已连接的输入端可断开这一支。':'点已连接的输入端取下线头，再点其他输入端改接，或点画布空白处移除这一支。')],
    ['arrange','整理接线','随时点工具栏的分层图标，按现有接线排列卡片。只有输入卡或输出卡时也可以整理。手机从上往下排，桌面从左往右排。整理不会改变接线，可以撤销。'],
    ['wire','端口符号',slotFormula('输入端显示需要的类型，输出端显示得到的类型。电脑上将鼠标悬停在公式上可查看项和类型，手机上长按画布中的元件可同时查看所有输入和输出的项与类型。□1 表示类型，◇1 表示命题，○1 表示项，双圆框 ◎3 表示函数或谓词。相连的圆框 ◎3 ○1 表示把左边的函数作用于右边的项。如果这个函数是谓词，结果就是命题。∀○1 和 ∃○1 后面的同号圆框指量词引入的对象。同一元件里，形状和编号都相同的符号表示同一项或类型。例如 □1 → □2 接受 □1，返回 □2。不同编号也可以是同一类型。类型检查中的编号覆盖整个画布。')],
    ['tray','取用元件','选中画布元件后，点托盘里的其他元件可原位替换，所有接线都会保留。要新增元件，可先点空白处取消选中，或直接从托盘拖出。限定元件的任务会在托盘中列出所有可用元件。其他任务的托盘列出参考解法使用的元件，每种只显示一次。「取左」和「取右」成对出现，「补充左支」和「补充右支」也一样。如需查找更多元件，可在未限定元件的任务中点「全部元件」。可以搜名称、符号或关键词，勾选「仅看可用」排除本关受限的元件。长按元件可查看详情，点其他元件切换，点「放置」或「替换」直接使用。'],
    ['fit','移动画布','可以直接拖动元件，也可以选中元件，点「移动」再点空白处放置。未开启移动时，点空白处取消选中。点击类型列表中的项可以找到相关端口。'+(workspace.phone?'在空白处上下滑动浏览画布。接线或拖动元件时，停在画布上沿或下沿会自动滚动。用双指捏合或张开放缩画布。用底部按钮切换浮窗，再点一次收起。':'拖动空白处平移，用双指或滚轮缩放。左侧栏显示任务和已解锁的类型检查。拖动底部托盘的顶部把手可以移动托盘，双击把手归位。')],
    ['map','探索地图','缩小一次查看附近关卡，再缩小一次查看全图。在全图点一关可以放大查看，拖动后松手可让关卡居中。每关只有一个入口区域，点框内任意位置都回到同一任务。进入关卡后，拖动画布或点题型图标切换任务。'+(workspace.phone?'单指拖动，双指缩放。点左上角的箭头逐层返回。':'也可用方向键移动，按加减号缩放，回车进入，Esc 逐层返回。')],
    ['branch','路线与成果','首次通过后点「继续」，只解锁一个任务时会直接进入。遇到分岔，直接点选相邻的高亮关卡。彩色圆点里的箭头指向下一关，浅灰小箭头标出来路。支线可以稍后再做。全图上，灰线通向未解锁的关卡，金线通向可以挑战的高亮区域，青绿线连接已完成的关卡。黎曼猜想在正中心，周围标出了各阶段的挑战。'],
    ['star','查看进度','完成整关后，圆勾旁的数字加一。序号旁有 ★ 的综合挑战或拓展关还能获得一颗星。点进度图标可查看说明。'],
    ['scroll','引言与地图',(workspace.phone?'点顶部的关卡标题重读引言。':'点左上角「证明完毕」打开地图，点右上角「引言」重读引言。')+'引言和通关小结底部都能打开地图。需要解题线索时，点灯泡查看提示。在设置中打开百科，可以按系列和章节浏览，也可以搜索词条或公式。'],
    ...(session.lesson.known.includes('subst')?[['replace','等量代换','先给出等式和原证明。斜杠 / 隔开不同的候选式，除法用上下分数表示。两个输入端都有候选式时，按相同顺序一一对应。输出中的下划线标出换入的项。接上目标即可确定结果，也可以点“替换位置”指定一处或多处。']]:[]),
    ...(session.lesson.features.backward?[['wire','从目标出发','连接目标和元件的输出端，空端口会提示需要接入的内容。点选元件后，可在「详情」查看完整类型。']]:[]),
    ...(session.lesson.features.abstraction&&!session.lesson.features.scope?[['tray','函数抽象','把函数抽象接到需要函数的端口。与抽象元件同色的卡片代表函数的输入。']]:[]),
    ...(session.lesson.features.scope?[['tray','局部作用域','抽象元件与它生成的局部变量使用同色实线框。依赖局部变量的元件用同色虚线框，同时依赖多个变量时，边框上的颜色交替出现。局部变量只能用于对应抽象的函数体。删除抽象时，与局部变量有关的接线也会移除。']]:[]),
    ['taskNext','相邻关卡','拖动画布空白处，越过边界查看相邻任务和关卡。看到「松开进入」后抬手即可切换，往回拖到提示消失则留在原处。'+(workspace.phone?'长题需要先滑到画布边缘，越过边缘后稍停再松手。':'')],
    ['branch','寻找另解','部分题目通过后，可以从小结另开方案。用不同的接法通过检验，便能对照两份线路。后续题目沿用最近一次提交的结果。'],
    ['check','本题检验',esc(gradingNote(session.lesson))],
    ['flag','提交验证','点旗子提交当前接线。多任务关卡中，点说明左侧的题型图标切换任务，下划线标出当前任务。通过后，回到题目点 ✓，可以查看检验过程。点步骤名称可定位对应的项。完成全部任务才算通关。'],
    ...(session.lesson.known.includes('probe')?[['check','检验实例','把“可检验”的卡片直接接到检验实例元件。输出可以是等式、性质或否定证明。换一张卡片，证据会跟着改变。只有配套的见证和证明才能一起提交。']]:[]),
    ['book','我的解法','在方案菜单或「全部元件」中打开。可以搜索、收藏和展开已通过的解法。放入整个元件即可接线，也可以取出内部结构，重新连接当前题目的条件和目标。'],
    ['slots','保存方案','点方案名展开下拉栏，可切换、重命名、另存和导入导出。方案按关卡和任务分别保存，另存为会复制当前接线。'],
    ['code','键盘操作','Tab 选择端口，回车或空格确认。方向键移动聚焦的元件。'+(session.lesson.hasCases?'聚焦案例时，用左右键切换列，Home 和 End 跳到首尾。':'')+'Ctrl / ⌘ + Z 撤销，加 Shift 重做。Ctrl / ⌘ + 回车提交。Esc 取消。']
  ].map(([i,h,s])=>'<article>'+icon(i,23)+'<div><b>'+h+'</b><p>'+s+'</p></div></article>').join('')+'</div>','reading')
}
function keyMarkup(task){
  const rows=notationKey(task)
  return rows.length?'<div class="notation-key">'+rows.map(code).join('')+'</div>':''
}
function gradingNote(lesson){
  if(lesson.presentation.showCases===false)return '按题目要求接好所有目标，再点「检查接线」。'
  if(lesson.config.workshop){
    const shape=lesson.config.workshop.recurrence?.shape
    return shape==='list'?'交出列表递归函数。系统检验空表和任意一步的处理规则。':
      shape==='decrease'?'交出向前递归函数。除了初值与一般步骤，所有查询还要严格递降。':
      lesson.config.workshop.recurrence?'交出可执行的递归或迭代函数。系统逐一检验零步与一般递推步骤。':
      '同一套接线要满足题目的全部条件。有限输入会逐一检查，任意数的规律会用符号运算检验。'
  }
  if(lesson.config.assessment==='noChoice')return '点「查看依赖」追踪用到的卡片。本题的证明不能依赖选择公理 Classical.choice。'
  if(lesson.scope)return lesson.scope.note
  if(lesson.taskKind==='construction')return '提交时，同一套接线要通过全部 '+lesson.cases.length+' 组输入。'
  if(lesson.taskKind==='definition'){
    const goal=lesson.cases[0].goals[0]
    if(goal==='Bool → Bool → Bool')return '提交时会检查两个开关的全部四种输入组合。'
    if(goal.startsWith('Bool →'))return '提交时会分别传入 𝟘 和 𝟙，检查两次的返回值。'
    if(goal.startsWith('Nat →'))return '提交时会检查零和递归步骤这两种情况。'
    return '提交时会用任意输入检查你的函数是否按要求返回结果。'
  }
  if(lesson.config.assessment==='subgoals')return '只需展开子目标，保留待证明的部分。'
  if(lesson.cases[0].given.some(g=>g.trial))return '把“可检验”的卡片接入检验实例。你能把检验结果用在证明的哪一步？'
  if(lesson.lawKeys.length)return '从托盘取用规则。长按可查看完整命题和所需条件，「全部元件」中也能按名称或公式搜索。'
  if(!lesson.cases[0].given.length)return '从目标出发，接出完整的证明。'
  return '从题中的已知条件出发，给出完整的推导。'
}
function preface(){
  const {prose}=notation(session.task)
  const pages=session.lesson.config.introPages||[]
  const d=dialog(session.lesson.number+' '+esc(session.lesson.name),'','reading preface bottom-sheet')
  const section=d.querySelector('section')
  section.innerHTML='<div class="intro-body" tabindex="0" aria-live="polite"></div><footer class="intro-nav"></footer>'
  const body=section.firstChild,nav=section.lastChild
  let index=0
  function show(i,focus=false){
    index=clamp(i,0,pages.length)
    const page=pages[index]
    if(page){
      const image=Object.hasOwn(parts,page.icon)?partArt(parts[page.icon]):picture(page.icon)
      body.innerHTML='<h3>'+esc(page.title)+'</h3><figure class="intro-example"><div>'+image+'<code>'+slotFormula(displayType(page.formula).replace(/([∀∃]) /g,'$1\u00a0'))+'</code></div><figcaption>'+slotFormula(prose(page.caption))+'</figcaption></figure><p>'+formulaMarkup(prose(page.body))+'</p>'
    }else{
      const {introHeading:heading,assessment}=session.lesson.config
      const condition=session.lesson.scope||assessment==='noChoice'||assessment==='subgoals'
      const note=condition?'<p class="grading-note">'+esc(gradingNote(session.lesson))+'</p>':''
      const rewards=session.lesson.products.map(k=>parts[k])
      const reward=rewards.length?'<div class="build-part">'+partArt(rewards[0])+'<span>本题制作 <b>'+rewards.map(p=>esc(p[0])).join('、')+'</b>，完成本关后可在后续关卡使用。</span></div>':''
      body.innerHTML=(heading&&heading!==session.lesson.name&&!mastery(session.lesson)?'<h3>'+esc(heading)+'</h3>':'')+
        illustration(session.lesson,session.task)+(session.lesson.config.proofWorkspace==='workshop'?
          '<div class="lab-question">'+formulaMarkup(prose(session.lesson.task))+'</div>':'')+'<p>'+slotFormula(prose(session.lesson.text||session.lesson.task)).replace(/`([^`]+)`/g,'<b>$1</b>')+'</p>'+keyMarkup(session.task)+
        conditionPanel(session.task,hardMode())+note+reward
    }
    nav.innerHTML=textBtn('map','地图','map','btn aux')+textBtn('book','百科','book','btn aux')+
      (pages.length?'<span class="page-count" aria-label="第 '+(index+1)+' 页，共 '+(pages.length+1)+' 页">'+(index+1)+' / '+(pages.length+1)+'</span>':'')+
      (index?textBtn('intro-back','上一页','back'):'')+
      (page?primary('intro-next','下一页','taskNext'):primary('close',session.lesson.presentation.mode==='match'?'开始连线':'开始拼装','start'))
    fitActions(nav)
    body.scrollTop=0
    if(focus)body.focus({preventScroll:true})
  }
  nav.addEventListener('click',e=>{
    const action=e.target.closest('button')?.dataset.do
    if(action==='intro-back'||action==='intro-next'){
      e.stopPropagation()
      show(index+(action==='intro-back'?-1:1),true)
    }
  })
  d.addEventListener('keydown',e=>{
    if(e.key==='ArrowRight'||e.key==='ArrowLeft'){
      e.preventDefault();show(index+(e.key==='ArrowRight'?1:-1),true)
    }
  })
  show(0)
}
function book(){
  const d=dialog('百科','<div class="book-search">'+icon('search')+
    '<input type="search" placeholder="搜索词条、公式或释义" aria-label="搜索百科" autocomplete="off" spellcheck="false">'+
    btn('clear-search','清空搜索','close','','hidden')+'</div>'+
    '<div class="book-count" role="status"></div><div class="gloss" tabindex="0"></div>','reading library')
  const input=d.querySelector('input'),clear=d.querySelector('[data-do=clear-search]')
  const list=d.querySelector('.gloss'),status=d.querySelector('.book-count')
  // Search both the original terms and the symbols visible in the book.
  const entries=new Map(lessons.map((l,i)=>{
    const task=l.tasks.at(-1).cases[0],{full,prose}=notation(task)
    const {formula,definition}=l.config.encyclopedia
    if(mastery(l)&&!data.done.includes(i)&&!data.developer)
      return [l.id,{task,formula:'',definition:'通关后这里会收录本关的数学结论。'}]
    return [l.id,{task,formula:full(displayType(formula)),definition:prose(definition)}]
  }))
  const index=lessons.map(l=>{
    const {task,formula,definition}=entries.get(l.id)
    const aliases=[mathText(formula),mathText(definition),...notationKey(task)].join(' ')
    return {...l,name:l.name+' '+aliases}
  })
  function renderGlossary(){
    const {groups,total,searching}=findEntries(index,input.value)
    clear.hidden=!input.value
    status.textContent=searching?'找到 '+total+' 个词条':''
    if(!total){
      list.innerHTML='<p class="book-empty">没有匹配的词条。试试「合取」或「Eq」。</p>'
      return
    }
    list.innerHTML=groups.map(series=>'<details class="book-series" open><summary>'+icon('book',20)+
      '<span>系列 '+String(series.id).padStart(2,'0')+'</span><strong>'+esc(series.title)+'</strong>'+icon('down',17)+'</summary>'+
      series.chapters.map(chapter=>{
        const here=chapter.entries.some(l=>l.id===session.lesson.id)
        return '<details class="book-chapter" '+(here||searching?'open':'')+'><summary><span>第 '+esc(chapter.number)+' 章</span><strong>'+
          esc(chapter.title)+'</strong><small>'+chapter.entries.length+' 条</small>'+icon('down',17)+'</summary>'+
          chapter.entries.map(l=>{
            const {title}=l.config.encyclopedia
            const {task,formula,definition}=entries.get(l.id)
            const active=session.lesson.id===l.id
            return '<details class="book-entry" '+((searching?total<=4:active)?'open':'')+'><summary>'+
              '<span>'+esc(l.number)+'</span><strong>'+esc(title)+'</strong>'+(active?'<small>本关</small>':'')+icon('down',16)+
              '</summary>'+(formula?code(formula):'')+'<p>'+slotFormula(definition)+'</p>'+keyMarkup(task)+'</details>'
          }).join('')+'</details>'
      }).join('')+'</details>').join('')+
      '<p class="sub">延伸阅读　<a href="https://lean-lang.org/theorem_proving_in_lean4/" target="_blank" rel="noopener">Theorem Proving in Lean 4</a></p>'
    list.scrollTop=0
    if(!searching)list.querySelector('.book-entry[open]')?.scrollIntoView({block:'nearest'})
  }
  input.addEventListener('input',renderGlossary)
  clear.addEventListener('click',()=>{input.value='';renderGlossary();input.focus()})
  renderGlossary()
}
function hint(){
  const {full}=notation(session.task)
  dialog('提示','<ol>'+session.lesson.hints.slice(0,session.tipCount).map(h=>'<li><div>'+slotFormula(full(h))+'</div></li>').join('')+'</ol>'+
    actionBar(textBtn('book','查看百科','book','btn aux'),session.tipCount<session.lesson.hints.length?primary('more','下一条提示','hint'):primary('close','继续拼装','start')),'play-hints')
}

export {restriction,mission,alignTools,introduction,preface,book,hint}
