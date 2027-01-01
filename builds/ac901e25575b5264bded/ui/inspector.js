import {replacementSites,replacementLine,replacementPage} from '../board/replacements.js'
import {stateLabels} from '../board/port-state.js'
import {givenName,notation} from '../board/notation.js'
import {pathPanel} from './summary.js'
import {explainStep} from './proof-summary.js'
import {circuitDiagram} from './circuit.js'
import {entries,insertSketch} from './notebook.js'
import {component,parts} from '../core/components.js'
import {displayType,localId} from '../core/proof.js'
import {partArt,icon} from '../assets/art.js'
import {esc,code,rewriteMarkup,textBtn} from './dom.js'
import {lessons,data,session,canPlace,save,hardMode} from '../course/session.js'
import {conditionPanel} from './case-picker.js'
import {readings} from './experiment.js'
import {workspace} from '../board/workspace.js'
import {labels,terms,formulas,boardFormula,choiceFormula,ruleFormula} from '../board/render.js'
import {edit} from '../board/board.js'
import {dialog,actionBar,primary} from './dialogs.js'
import {origin} from './origins.js'

function choosePositions(){
  const id=workspace.sel,raw=session.report.values[id].sites
  const {full}=notation(session.task,session.report)
  const sites=raw&&replacementSites(raw,full)
  const chosen=new Set(sites?.selected?.filter(i=>i<sites.count)||[])
  const tokens=sites?.tokens||[]
  // Compose the fraction before turning each marked occurrence into a button.
  let occurrence=1
  const line=rewriteMarkup(tokens.map((v,i)=>i%2?{text:sites.from,changed:true}:{text:v}))
    .replace(/<u>(.*?)<\/u>/gs,(_,html)=>{
      const v=tokens[occurrence]
      occurrence+=2
      return '<button class="btn" data-occurrence="'+v+'" aria-label="第 '+(+v+1)+' 处 '+esc(sites.from)+'">'+html+'</button>'
    })
  const d=dialog('替换位置',sites?'<p>点选要把 '+code(sites.from)+' 换成 '+code(sites.to)+' 的位置，可多选。</p>'+
    '<div class="replace-line">'+line+'</div>'+
    '<p class="replacement">代换后 <output aria-live="polite"></output></p>':'<p>请先接好等式和原证明，或恢复自动推断。</p>','bottom-sheet')
  const body=d.querySelector('section')
  body.insertAdjacentHTML('beforeend','<div class="dialog-actions"><button class="btn" data-auto aria-label="自动推断">'+icon('reset')+'<span>自动推断</span></button><button class="btn is-primary" data-accept aria-label="应用">'+icon('check')+'<span>应用</span></button></div>')
  if(sites?.count>3&&sites.from!==sites.to){
    const list=document.createElement('div')
    list.className='rewrite-list'
    body.querySelector('.dialog-actions').before(list)
    function page(start){
      const {rows,more}=replacementPage(sites,start)
      list.innerHTML=rows.map(row=>'<span class="rewrite-row">'+rewriteMarkup(row)+'</span>').join('')+
        '<button class="btn" '+(start===1n?'disabled':'')+'>'+icon('back')+'上一页</button><button class="btn" '+(more?'':'disabled')+'>'+icon('taskNext')+'下一页</button>'
      const [prev,next]=list.querySelectorAll('button')
      prev.onclick=()=>page(start-7n)
      next.onclick=()=>page(start+7n)
    }
    page(1n)
  }
  const ok=body.querySelector('[data-accept]')
  function update(){
    ok.disabled=!chosen.size
    if(!sites)return
    for(const el of body.querySelectorAll('[data-occurrence]'))el.setAttribute('aria-pressed',String(chosen.has(+el.dataset.occurrence)))
    body.querySelector('output').innerHTML=rewriteMarkup(replacementLine(sites,chosen))
  }
  function commit(auto){
    const next=structuredClone(session.board),node=next.nodes.find(n=>n.id===id)
    if(auto)delete node.positions
    else node.positions=[...chosen].sort((a,b)=>a-b)
    d.close();edit(next,false,id,{resize:true})
  }
  body.querySelector('[data-auto]').onclick=()=>commit(true)
  ok.onclick=()=>commit(false)
  for(const el of body.querySelectorAll('[data-occurrence]'))el.onclick=()=>{
    const i=+el.dataset.occurrence
    if(!chosen.delete(i))chosen.add(i)
    update()
  }
  update()
}
function currentReading(id){
  if(!workspace.casesOpen)return ''
  const {task,lesson,report,caseIndex}=session
  const sample=task.workshop||lesson.taskKind==='definition'?caseIndex:0
  const row=readings(lesson,report)[sample],value=row?.current.get(id)
  if(!value||value==='—')return ''
  const fields=report.results[0]?.calls?.[sample]?.fields
  const input=fields?Object.entries(fields).map(([name,v])=>name+' = '+v).join('，'):row.label
  return '<p>当前案例　'+(input?code(input)+'　读数　':'')+code(value)+'</p>'
}
function sourceLink(id){
  return labels.has(id)?textBtn('proof-step:'+id,labels.get(id),'fit','step-link'):''
}
function terminalDetail(id){
  const {task,lesson,board}=session
  const {expected}=workspace.wiring
  const index=Number(id.slice(1)),output=id.startsWith('t'),local=expected.locals[id]
  const view=notation(task,expected)
  let formula,connection
  if(output){
    formula=view.goalLabel(index)
    const source=board.links[id+'.0']
    connection=source?'已接入 '+sourceLink(source):'尚未接入。'
    if(lesson.presentation.mode!=='match'&&source&&workspace.wiring.links[id+'.0']===source){
      const term=formulas[source]
      if(term&&!expected.values[source].msg)connection+='　<code>'+boardFormula(term)+'</code>'
    }
  }else{
    const name=local?.name??view.proofs.get(id)??givenName(task.given[index],true)
    formula=name+' : '+displayType(local?.type??expected.values[id].type)
    const count=Object.values(board.links).filter(source=>source===id).length
    connection=(local?'来自 '+sourceLink(local.owner)+'　':'')+(count?'已接到 '+count+' 个端口。':'尚未接出。')
  }
  return '<div class="form-part">'+icon(output?'flag':'wire')+'<code>'+boardFormula(formula,false,id)+'</code></div>'+
    '<p>'+connection+'</p>'+currentReading(id)+(output?conditionPanel(task,hardMode(),session.checked&&session.report.pass):'')
}
function partDetail(k){
  const d=component(k,session.task),v=session.report.values[workspace.sel]
  const local=session.report.locals[localId(workspace.sel)]
  const reading=local?.role==='assumption'?'暂时假设 '+displayType(local.type)+' 成立。在这条假设下得到结论，就能证明对应的条件句。':
    local?.role==='arbitrary'?'任取一个 '+displayType(local.type)+' 类型的对象。论证必须适用于这个类型的每一个对象。':
    v.rule==='导出矛盾'?'否定是一种函数。把它所否定的命题的证明作为参数，就得到矛盾 ⊥。这里用的仍是函数应用。':
    v.rule==='应用条件'?'前提成立时，可以使用条件句得到结论。这与函数应用共用一个元件。':
    v.rule==='代入特例'?'把一个具体对象代入已知的全称命题，得到关于它的结论。':d[4]
  const id=workspace.sel,{expected,links,states}=workspace.wiring
  const roles={
    应用条件:['条件句','前提'],代入特例:['全称命题','代入对象'],导出矛盾:['否定','被否定的命题'],
    foldL:['空表的结果','递推规则'],listRec:['空表的结果','递推规则'],earlier:['零对应的结果','递推规则'],
    intCases:['非负分支','负数分支'],historyN:['第零格的值','新格的计算规则']
  }[k==='app'?v.rule:k]??d[3]
  const premises=session.lesson.presentation.mode==='match'?'':roles.map((role,i)=>{
    const key=id+'.'+i,p=expected.ports[key],source=links[key]
    const input=formulas[source]??(session.lesson.features.backward?terms?.names[key]:null)
    const formula=p.suggestions?choiceFormula(key):
      boardFormula((input?input+' : ':'')+displayType(p.type),false,key)
    return '<div class="step-input"><div>'+esc(role)+' · '+stateLabels[states[key]]+' '+sourceLink(source)+'</div><code>'+formula+'</code></div>'
  }).join('')
  const rule='<div class="form-part">'+partArt(d)+ruleFormula(k)+'</div><p>'+boardFormula(reading)+'</p>'
  const output=!v.msg&&formulas[id]
  const proof=session.lesson.taskKind==='proof'&&!output
  const explanation=proof&&explainStep(session.report,id,formulas)
  const result=output||explanation?'<div class="step-result"><b>'+(proof?'这一步的结论':'当前输出')+'</b>'+
    '<code>'+boardFormula((output?output+' : ':'')+displayType(v.type),false,id)+'</code>'+currentReading(id)+'</div>':''
  if(!result)return rule+origin(k)+premises
  const hint={
    recur:'u₀ 是初值。计算 uₙ₊₁ 时，把位置 n 和上一步的结果 uₙ 交给递推规则。',
    iterate:'u₀ 是初值。每一步都把上一步的结果 uₙ 传给同一个函数。',
    foldL:'[] 是空表。x 是第一项，s 是剩余的列表，u(s) 是处理剩余列表得到的结果。',
    listRec:'非空分支可以同时用到表头 x、尾表 s 和处理尾表的结果 u(s)。',
    intCases:'读入 −1 时，负数分支收到 0。读入 −2 时，负数分支收到 1。',
    historyN:'Tₙ 是写完第 n 格的整张表。起初除第零格外全为零。每一步只写入下一格。',
    earlier:'u(0) 是初值。计算正数 n 对应的结果时，可以使用更小位置上的结果。',
    constant:'下划线 _ 表示忽略这次传入的值。'
  }[k]
  const reason=explanation?'<p>'+explanation.map(piece=>typeof piece==='string'?esc(piece):'<code>'+boardFormula(displayType(piece.math))+'</code>').join('')+'</p>':
    hint?'<p>'+hint+'</p>':''
  return result+reason+premises+'<details class="step-rule"><summary>元件规则'+icon('down',17)+'</summary>'+rule+'</details>'+origin(k)
}
function detail(){
  const id=workspace.sel,node=session.board.nodes.find(n=>n.id===id)
  const body=node?partDetail(node.kind):terminalDetail(id)
  dialog(esc(labels.get(id)),body+actionBar(primary('close','知道了')),'part-detail'+(workspace.phone?' bottom-sheet':''))
}
function notebook(){
  const list=entries(data,lessons,session.at,session.library).map(e=>{
    const {level:l,t,shape,check}=e
    const name=l.number+'　'+l.name+(l.tasks.length>1?' · 任务 '+(e.i+1):'')
    const rules=[...new Set(shape.nodes.map(n=>check.ir.laws?.[n.kind]?.label||parts[n.kind]?.[0]||'函数抽象'))]
    const {full}=notation(check.ir,check)
    const goals=check.ir.goals.map(g=>full(displayType(g.statement)))
    const part=t.products.map(k=>parts[k][0]).join('、')
    const search=[name,t.kindLabel+'题',e.name,part,...rules,...goals,...t.cases[0].goals].join(' ').toLowerCase()
    return {...e,part,title:name,rules,goals,search}
  })
  const d=dialog('我的解法','<p class="sub">在后续关卡可以放入整个元件，也可以取出内部接线，重新连接输入和目标。收藏的解法会排在前面。</p>'+
    '<input type="search" aria-label="搜索我的解法" placeholder="搜题型、关卡、方案名或元件"><div class="proof-list"></div>','reading notebook')
  d.proofEntries=list
  const input=d.querySelector('input'),root=d.querySelector('.proof-list')
  function drawList(){
    const query=input.value.trim().toLowerCase()
    const matches=list.flatMap((e,i)=>{
      if(!e.search.includes(query))return []
      const pinned=!!data.notebook[e.key].pinned
      const rank=(query&&e.part.includes(query)?2:0)+Number(pinned)
      return [{e,i,pinned,rank}]
    }).sort((a,b)=>b.rank-a.rank)
    root.innerHTML=matches.map(({e,i,pinned})=>{
      return '<details class="origin" data-entry="'+i+'"><summary><span>'+esc(e.title)+
        '<small>'+(pinned?'已收藏 · ':'')+e.t.kindLabel+'题'+(e.part?' · '+esc(e.part):'')+'</small>'+
        code(e.goals.join('，'))+'</span>'+icon('down',17)+'</summary></details>'
    }).join('')||'<p class="sub">'+(list.length?'没有匹配的解法。':'用元件完成任务后，就能在这里找到你的解法。')+'</p>'
  }
  // Only materialize a board copy and its proof trace when the entry is opened.
  root.addEventListener('toggle',event=>{
    const item=event.target
    if(!item.open||!item.hasAttribute('data-entry')||item.childElementCount>1)return
    const i=item.dataset.entry,e=list[i],slot=data.notebook[e.key]
    const part=e.t.products.filter(canPlace).map(k=>primary('use-part:'+k,'放入「'+parts[k][0]+'」','tray')).join('')
    const {reason}=insertSketch(session.board,session.lesson,e,session.at)
    item.insertAdjacentHTML('beforeend','<p>'+esc(e.name)+' · '+e.shape.nodes.length+' 个元件　<button class="review-button" type="button"></button></p>'+
      (e.rules.length?'<p>'+esc(e.rules.join(' · '))+'</p>':'')+
      actionBar(part,reason?'<small>'+esc(reason)+'</small>':primary('reuse:'+i,'放入内部接线','wire'))+
      '<details><summary>展开解法'+icon('down',16)+'</summary>'+circuitDiagram(e.check)+pathPanel(e.check)+'</details>')
    const pin=item.querySelector('button')
    function update(){
      pin.textContent=slot.pinned?'取消收藏':'收藏'
      item.querySelector('summary small').textContent=(slot.pinned?'已收藏 · ':'')+e.t.kindLabel+'题'+(e.part?' · '+e.part:'')
    }
    pin.onclick=()=>{slot.pinned=!slot.pinned;save();update()}
    update()
  },true)
  input.addEventListener('input',drawList);drawList()
}

export {choosePositions,detail,notebook}
