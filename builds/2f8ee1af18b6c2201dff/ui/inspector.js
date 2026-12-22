import {replacementSites,replacementLine,replacementPage} from '../board/replacements.js'
import {stateLabels} from '../board/port-state.js'
import {faceType} from '../board/port-display.js'
import {notation} from '../board/notation.js'
import {pathPanel} from './summary.js'
import {entries,insertSketch} from './notebook.js'
import {component,parts} from '../core/components.js'
import {displayType,localId} from '../core/proof.js'
import {partArt} from '../assets/art.js'
import {esc,code,rewriteMarkup} from './dom.js'
import {lessons,data,session} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {labels,boardFormula,ruleFormula} from '../board/render.js'
import {edit} from '../board/board.js'
import {dialog,actionBar,primary} from './dialogs.js'
import {origin} from './tray.js'

function choosePositions(){
  const id=workspace.sel,raw=session.report.values[id].sites
  const {full}=notation(session.task,session.report)
  const sites=raw&&replacementSites(raw,full)
  const chosen=new Set(sites?.selected?.filter(i=>i<sites.count)||[])
  const tokens=sites?.tokens||[]
  const d=dialog('替换位置',sites?'<p>点选要把 '+code(sites.from)+' 换成 '+code(sites.to)+' 的位置，可多选。</p>'+
    '<div class="replace-line">'+tokens.map((v,i)=>i%2?'<button class="btn" data-occurrence="'+v+'" aria-label="第 '+(+v+1)+' 处 '+esc(sites.from)+'">'+esc(sites.from)+'</button>':esc(v)).join('')+'</div>'+
    '<p class="replacement">代换后 <output aria-live="polite"></output></p>':'<p>请先接好等式和原证明，或恢复自动推断。</p>','bottom-sheet')
  const body=d.querySelector('section')
  body.insertAdjacentHTML('beforeend','<div class="dialog-actions"><button class="btn" data-auto>自动推断</button><button class="btn is-primary" data-accept>应用</button></div>')
  if(sites?.count>3&&sites.from!==sites.to){
    const list=document.createElement('div')
    list.className='rewrite-list'
    body.querySelector('.dialog-actions').before(list)
    function page(start){
      const {rows,more}=replacementPage(sites,start)
      list.innerHTML=rows.map(row=>'<span class="rewrite-row">'+rewriteMarkup(row)+'</span>').join('')+
        '<button class="btn" '+(start===1n?'disabled':'')+'>上一页</button><button class="btn" '+(more?'':'disabled')+'>下一页</button>'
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
function detail(k){
  const d=component(k,session.task),v=session.report.values[workspace.sel]
  const local=session.report.locals[localId(workspace.sel)]
  const reading=local?.role==='assumption'?'暂时假设 '+displayType(local.type)+' 成立。在这条假设下得到结论，就能证明对应的条件句。':
    local?.role==='arbitrary'?'任取一个 '+displayType(local.type)+' 类型的对象。论证必须适用于这个类型的每一个对象。':
    v.rule==='导出矛盾'?'否定是一种函数。把它所否定的命题的证明作为参数，就得到矛盾 ⊥。这里用的仍是函数应用。':
    v.rule==='应用条件'?'前提成立时，可以使用条件句得到结论。这与函数应用共用一个元件。':
    v.rule==='代入特例'?'把一个具体对象代入已知的全称命题，得到关于它的结论。':d[4]
  const premises=session.lesson.features.named?d[3].map((role,i)=>{
    const key=workspace.sel+'.'+i,p=workspace.wiring.expected.ports[key]
    return '<p>'+esc(role)+' · '+stateLabels[workspace.wiring.states[key]]+' <code>'+boardFormula((session.lesson.features.backward&&!p.suggestions?p.name+' : ':'')+faceType(p,displayType),false,key)+'</code></p>'
  }).join(''):''
  dialog(esc(labels.get(workspace.sel)),'<div class="form-part">'+partArt(d)+ruleFormula(k)+'</div><p>'+boardFormula(reading)+'</p>'+
    origin(k)+premises+(v&&!v.msg?'<pre>'+boardFormula(displayType(v.type),false,workspace.sel)+'</pre>':'')+actionBar(primary('close','知道了')),'part-detail'+(workspace.phone?' bottom-sheet':''))
}
function notebook(){
  const list=entries(data,lessons,session.at)
  const d=dialog('我的解法','<p class="sub">本档案中亲自完成的解法可以在后续关卡复用。放入时保留内部接线，输入、目标和代换位置由新题决定。</p>'+
    '<input type="search" aria-label="搜索我的解法" placeholder="搜题型、关卡、目标或元件"><div class="proof-list"></div>','reading notebook')
  d.proofEntries=list
  const input=d.querySelector('input'),root=d.querySelector('.proof-list')
  function drawList(){
    const query=input.value.trim().toLowerCase()
    root.innerHTML=list.map((e,i)=>{
      const {level:l,t,shape,check}=e,c=t.cases[0]
      const name=l.number+'　'+l.name+(l.tasks.length>1?' · 任务 '+(e.i+1):'')+' · '+t.kindLabel+'题'
      const rules=[...new Set(shape.nodes.map(n=>parts[n.kind]?.[0]||'函数抽象'))]
      const goals=c.goals.map(displayType)
      if(![name,e.name,...rules,...goals].join(' ').toLowerCase().includes(query))return ''
      const {reason}=insertSketch(session.board,session.lesson,e,session.at)
      return '<details class="origin"><summary>'+esc(name)+'<code>'+esc(goals.join('，'))+'</code></summary>'+
        '<p>'+esc(e.name)+' · '+shape.nodes.length+' 个元件</p><p>'+esc(rules.join(' · '))+'</p>'+
        actionBar(reason?'<small>'+esc(reason)+'</small>':primary('reuse:'+i,'放入工作台','tray'))+
        '<details><summary>展开解法</summary>'+pathPanel(check)+'</details></details>'
    }).join('')||'<p class="sub">'+(list.length?'没有匹配的解法。':'用元件完成任务后，就能在这里找到你的解法。')+'</p>'
  }
  input.addEventListener('input',drawList);drawList()
}

export {choosePositions,detail,notebook}
