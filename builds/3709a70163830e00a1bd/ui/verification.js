import {lessons,chapters,data,session} from '../course/session.js'
import {dialog,actionBar} from './dialogs.js'
import {icon} from '../assets/art.js'
import {esc} from './dom.js'
import {checkGroups,referenceDeclaration,verifiedCourse} from './reference-data.js'
import {formatLean} from './proof-summary.js'

const files='./generated/'
const download=(file,label)=>'<a class="btn" href="'+files+file+'" aria-label="'+esc(label)+'" download>'+icon('download')+'<span>'+esc(label)+'</span></a>'
const leanVersion=p=>esc(p.version.split(',')[0].replace(' (version',''))
const detail=(title,content,open=false)=>'<details class="origin"'+(open?' open':'')+'><summary>'+esc(title)+icon('down',17)+'</summary>'+content+'</details>'
const external=(url,text)=>'<a href="'+url+'" target="_blank" rel="noopener">'+text+'</a>'

async function load(file){
  const res=await fetch(files+file,{cache:'no-store'})
  if(!res.ok)throw Error()
  return file.endsWith('.json')?res.json():res.text()
}

function declaration(source,name){
  const text=referenceDeclaration(source,name)
  return '<pre tabindex="0">'+esc(text.includes('\n')?text:formatLean(text))+'</pre>'
}
function casePanel(report,row,level,source){
  const project=report.projects[row.workspace]
  const i=level.tasks.findIndex(t=>t.taskId===row.task)
  const task=level.tasks[i]
  if(!task||row.scope!==task.config.scope||row.workspace!==(task.config.proofWorkspace??'course'))throw Error()
  const note=task.scope?task.scope.note:row.kind==='subgoals'?'已核对局部假设与剩余目标，证明由后续任务补全。':
    row.kind==='noChoice'?'参考证明还通过了不使用选择公理的检查。':''
  const premises=row.assumptions?.map(v=>v.term+' : '+v.type).join('\n')
  const groups=checkGroups(row,report.axioms).map(({title,keys,dependencies},j)=>{
    const label=title+' · 公理依赖　'+(dependencies.join('、')||'无')
    if(title==='其他核验')return detail('另行检查的声明（'+keys.length+'）',
      '<p>给定常量、候选实例和计算规则单独核验。未用于参考答案的卡片不计入该答案的公理依赖。</p>'+
      keys.map(k=>'<p><code>'+esc(k)+'</code><br>'+esc(report.axioms[k].join('、')||'无公理依赖')+'</p>'+
        (source&&row.workspace==='workshop'?declaration(source,k):'')).join(''))
    const body=source?keys.map(k=>declaration(source,k)).join(''):'<pre>'+esc(keys.join('\n'))+'</pre>'
    return j===0?'<p class="grading-note">'+esc(label)+'</p>'+body:detail(label,body)
  }).join('')
  const heading='任务 '+(i+1)+(task.cases.length>1?' · 案例 '+row.case:'')
  const unpacked=task.config.bankForm==='expanded'||row.workspace!=='workshop'&&task.lawKeys.length
  const body=(note?'<p>'+esc(note)+'</p>':'')+(premises?'<p>给定前提</p><pre>'+esc(premises)+'</pre>':'')+
    (source&&task.config.pair?'<p class="sub">两个目标按画布顺序分别核验。第二个证明可以直接引用第一个结论。</p>':'')+
    (source&&unpacked?'<p class="sub">这里展示元件展开后的 Lean 写法。同一条规则在接线图里可以只占一张卡。</p>':'')+groups
  if(source&&task.cases.length===1)return body
  return detail((source?'':level.number+' '+level.name+' · ')+heading+' · '+leanVersion(project),body,!!source&&row.case===session.caseIndex+1)
}

function provenance(report,replay){
  const p=report.projects.frontier,{trace}=p
  if(replay.root!==trace.root||replay.sourceSHA256!==p.sourceSHA256||replay.mode!=='verified'||replay.checker!=='con-leche')throw Error()
  const repo='https://github.com/leanprover-community/riemann-hypothesis/blob/90056462036bae07b5ed614d7b705ab39f3d53fb/src/New/Reduction/'
  const inputs=external(repo+'OneSidedBound.lean','加权余项的单侧估计')+'、'+external(repo+'Zeros/Criterion.lean','无零点判据')
  const route=report.rows.filter(r=>r.targets.some(k=>trace.steps.includes(k))).map(row=>{
    const level=lessons.find(l=>l.id===row.level)
    return '<li>'+esc(level.number+' '+level.name+' · 任务 '+row.task)+'</li>'
  }).join('')
  return '<h3>终章参考证明的来源</h3><p>从 Alpöge 公开证明的社区整理版引用'+inputs+'。课程把它们用于模数 18480，再由函数方程得到另一侧的界。</p>'+
    '<p>最终声明没有额外前提。独立检查器 con-leche 以 verified 模式复核了这个参考项，连同依赖共 '+replay.declarations.toLocaleString('zh-CN')+' 条声明。</p>'+
    detail('哪些关卡进入了最终项','<ol>'+route+'</ol><p>依赖中包含下列结果</p><pre>'+esc(trace.required.join('\n'))+'</pre><p>已确认没有使用下列捷径或选做归约</p><pre>'+esc(trace.excluded.join('\n'))+'</pre>')+
    '<p class="sub">'+external('https://leanprover-community.github.io/blog/posts/riemann-hypothesis/','Lean 与 Mathlib 社区核验说明')+'　'+
    external('https://www.claymath.org/news/millennium-prize-problems-update/','克雷数学研究所关于理解与评审的说明')+'</p>'
}
export async function showVerification(overview=false){
  if(overview&&!data.developer)return
  const level=lessons[session.at],task=session.lesson
  const d=dialog(overview?'Lean 离线核验':'参考核验','正在读取本版报告…','reading verification bottom-sheet')
  const section=d.querySelector('section')
  try{
    const reports=await Promise.all([load('verification.json'),load('workshop-check.json')])
    const report=verifiedCourse(lessons,...reports)
    const project=report.projects[task.config.proofWorkspace??'course']
    const [source,replay]=await Promise.all([
      overview?null:load(project.module+'.lean'),
      overview||level.id.startsWith('s9-5-')?load('frontier-check.json'):null
    ])
    if(!d.open||overview&&!data.developer)return
    const entry=l=>report.rows.filter(row=>row.level===l.id&&(overview||row.task===task.taskId))
      .map(row=>casePanel(report,row,l,source)).join('')
    const other=overview?chapters.map(c=>detail(c.series.title+' · '+c.title+'　'+c.count+' 关',
      lessons.slice(c.start,c.start+c.count).map(entry).join(''))).join(''):''
    const status=overview?'<h3>'+report.levels+' 关 · '+report.tasks+' 个任务 · '+report.cases+' 个案例</h3><p>'+
      Object.values(report.projects).map(p=>p.module+' 用 '+leanVersion(p)+' 检查 '+p.declarations+' 条声明').join('，')+'。声明数包含完整题库和辅助引理。</p>':
      '<h3>'+esc(level.number+' '+level.name)+(level.tasks.length>1?' · 任务 '+(session.taskIndex+1):'')+'</h3><p>'+leanVersion(project)+' 已离线检查本题参考答案。</p>'
    section.innerHTML=status+'<p>你的接线由游戏在本地检查。这里的 Lean 记录只对应内置参考答案。</p>'+
      (overview?'<h3>本关参考答案</h3>':'')+entry(level)+(replay?provenance(report,replay):'')+
      (overview?'<h3>全部章节</h3>'+other:'')+
      '<h3>自行复核</h3><p>复核包包含三份源码、依赖版本和运行说明。Workshop 只需 Lean 标准库，其余项目首次运行需要联网下载数学库。</p>'+
      actionBar(download('lean-check.zip','下载复核包'),download('verification.json','题库报告'),download('workshop-check.json','新课程报告'))+
      (overview?Object.values(report.projects):[project]).map(p=>detail(p.module+'.lean · SHA-256',
        '<pre>'+esc(p.sourceSHA256)+'</pre>'+download(p.module+'.lean','下载源码'))).join('')
  }catch{section.textContent='未能获取与当前课程匹配的核验报告，请刷新后重试。'}
}
