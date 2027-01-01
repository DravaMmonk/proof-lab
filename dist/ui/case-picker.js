import {assess} from '../core/proof.js'
import {definitionExamples} from '../core/computation.js'
import {measurements} from './experiment.js'
import {icon} from '../assets/art.js'
import {caseExpression} from '../board/notation.js'
import {conditions,exampleOutput} from '../board/conditions.js'
import {btn,code,esc} from './dom.js'

// Describe the requested result using only public inputs and the task contract.
export function caseValues(task){
  const {given,goals,sample,behavior}=task
  const terms=given.map(v=>v.term)
  const [a,b,c]=terms
  if(sample)return [sample.label,sample.expected.map((n,i)=>goals[i]==='Nat → Nat'?'g('+sample.argument+') = '+n:n).join('，')]
  if(behavior==='pack')return [a,'some '+a]
  const input=terms.join('，')
  switch(behavior){
    case 'apply':return [input,a+' '+b]
    case 'chain':return [input,c+' ('+b+' '+a+')']
    case 'partial':return [input,a+' '+c+' '+b+'，'+a+' '+c]
    case 'passId':return [a+' : '+given[0].type,a+' (fun x => x)']
    case 'passConst':return [input,a+' (fun _ => '+b+')']
    case 'passCompose':return [input,b+' (fun x => '+a+' ('+c+' x)) : '+goals[0]]
    case 'passBoth':return [input,b+' (fun x => x) (fun _ => '+a+')']
    case undefined:return [input,goals.join('，')]
    default:throw Error('Missing construction preview: '+behavior)
  }
}

export function caseCount(lesson,task,report){
  if(!lesson.hasCases)return 0
  if(task.workshop)return measurements(report.ir).length
  return lesson.taskKind==='definition'?definitionExamples(task.behavior).length:lesson.cases.length
}

// The goal row must stay independent of edits, even when the output is
// disconnected. Only evaluate the reference for visible goal rows.
const targets=new WeakMap()
function targetSamples(lesson,task){
  if(!targets.has(task))targets.set(task,measurements(assess(lesson.config.referenceAnswer,task).ir))
  return targets.get(task)
}

function sampleRows(lesson,task,report,hard,verified=false){
  const samples=hard||verified?measurements(report.ir):targetSamples(lesson,task)
  // Keep the evaluator's own short names (notably 00, 01, 10, 11) for functions.
  const inputs=samples.map(s=>s.label.split(/，(?=[^，]+ = )/).map(pair=>pair.split(' = ')))
  const rows=(inputs[0]||[]).map(([name,value],i)=>({
    name:value==null?'输入':name,values:inputs.map(list=>list[i]?.at(-1)??'—')
  }))
  if(hard)return rows
  const result=verified?'结果':exampleOutput(task)?'合格示例':'预期结果'
  for(const [i] of task.goals.entries())rows.push({
    name:result+' · '+(caseExpression(task,i)||task.goalTerms[i]||'y'+(i+1)),
    result:true,values:samples.map(s=>s.outputs[i])
  })
  return rows
}

function exampleRows(lesson,task,report,checked,hard){
  const definition=lesson.taskKind==='definition'
  const examples=definition?definitionExamples(task.behavior):lesson.cases.map(c=>{
    const [input,output]=caseValues(c)
    const numeric=c.behavior==='arithmetic'||c.behavior==='one'
    let fields={输入:input}
    const [a,b]=c.given.map(g=>g.term)
    if(numeric){
      if(c.given.length===1)fields={n:a}
      else if(a==='Nat.succ')fields={'f(x)':'x+1',n:b}
      else if(c.given.every(g=>g.type==='Nat'))fields={a,n:b}
      else fields={a,b}
    }else if(c.sample&&c.behavior!=='fare'){
      fields={输入:c.given.map(g=>g.term).join('，')}
    }
    return {fields,output}
  })
  const rows=Object.keys(examples[0].fields).map(name=>({name,values:examples.map(e=>e.fields[name])}))
  if(hard)return rows
  if(!checked)rows.push({name:'预期结果',values:examples.map(e=>e.output),result:true})
  else rows.push({name:'结果',result:true,values:definition?report.results[0].calls.map(c=>c.output):
    report.examples.map(results=>results.map(r=>r.output??r.term).join('，'))})
  return rows
}

// Keep the inputs, observations and results of each case in a single column.
function matrix(rows,index){
  if(!rows[0]?.values.length)return code('—')
  const active=i=>index===i?' class="current"':''
  const body=rows.map(({name,values,result,watch},rowIndex)=>{
    const label=watch?'<button type="button" data-do="unwatch:'+esc(watch)+'" class="watch-label" aria-label="取消观察 '+esc(name)+'">'+esc(name)+'</button>':
      result?icon(index==null?'check':'flag',16):esc(name)
    const cells=values.map((value,i)=>{
      const cls='sample-value'+(value==='真'?' true-value':'')
      const content=code(String(value))
      const cell='<td'+active(i)+(index!=null?' data-do="sample:'+i+'"':'')+'>'
      if(rowIndex||index==null)return cell+'<div class="'+cls+'">'+content+'</div></td>'
      // The first value is the keyboard entry point for the entire column.
      const description=rows.map(row=>row.name+' '+row.values[i]).join('，')
      return cell+'<button type="button" class="'+cls+'" aria-label="查看案例 '+esc(description)+
        '" aria-pressed="'+(index===i)+'" tabindex="'+(index===i?0:-1)+'">'+content+'</button></td>'
    }).join('')
    return '<tr'+(result?' class="result-row"':'')+'><th scope="row"'+
      (result?' aria-label="'+esc(name)+'"':'')+'>'+label+'</th>'+cells+'</tr>'
  }).join('')
  return '<div class="case-grid"'+(index==null?' tabindex="0"':'')+'><table aria-label="案例对照">'+
    '<tbody>'+body+'</tbody></table></div>'
}

export function caseActions(){
  return btn('case-detail','案例详情','info')+btn('case-replay','观察案例','eye','','aria-pressed="false"')
}

export function caseRows(lesson,task,report,checked,hard){
  return task.workshop?sampleRows(lesson,task,report,hard,checked&&exampleOutput(task)):exampleRows(lesson,task,report,checked,hard)
}

// Before a successful submission show only relations between the requested
// values. Keep definitions and independent challenges for the debrief.
export function conditionPanel(task,hard,passed=false){
  if(!task.workshop||hard||!passed&&(task.independent||!exampleOutput(task)))return ''
  const rows=conditions(task)
  return '<details class="goal-conditions"><summary>查看数学条件</summary>'+
    rows.map(code).join('')+'</details>'
}

export function casePicker(lesson,task,index,report,checked,hard=false,watches=[]){
  if(!lesson.hasCases)return ''
  const rows=caseRows(lesson,task,report,checked,hard)
  const result=rows.findIndex(row=>row.result)
  rows.splice(result<0?rows.length:result,0,...watches)
  return '<section class="case-picker" id="case-panel" aria-label="案例">'+
    matrix(rows,index)+'</section>'
}

function column(cell,visit){
  for(const row of cell.closest('table').rows)visit(row.cells[cell.cellIndex].classList)
}
const activeButton=panel=>panel?.querySelector('td button[tabindex="0"]')
// Keep one keyboard entry point even when focus moves back to the circuit.
export function markCase(panel,selected){
  const button=activeButton(panel)
  if(!button)return
  button.setAttribute('aria-pressed',String(selected))
  button.setAttribute('aria-current','true')
  column(button.parentElement,classes=>{
    classes.add('reading')
    classes.toggle('current',selected)
  })
}

// A workshop and a definition already have every column in the DOM.
// Switching the live reading only moves the keyboard entry point.
export function selectCase(panel,index){
  const current=activeButton(panel)
  const next=panel.querySelector('td[data-do="sample:'+index+'"] button')
  if(current!==next){
    current.setAttribute('aria-pressed','false')
    current.removeAttribute('aria-current')
    column(current.parentElement,classes=>classes.remove('reading','current'))
    current.tabIndex=-1
    next.tabIndex=0
  }
  revealCase(panel)
}

// Remember a column and the visible slice of it, rather than only a pixel
// offset. An observation can change the widths of every cell before it.
export function casePosition(grid){
  const cell=activeButton(grid)?.parentElement
  if(!cell)return
  const left=grid.querySelector('th').getBoundingClientRect().right
  const rect=cell.getBoundingClientRect()
  const columns=cell.parentElement.cells
  let start=1,end=columns.length-1
  while(start<end){
    const mid=(start+end)>>1
    if(columns[mid].getBoundingClientRect().right>left)end=mid
    else start=mid+1
  }
  return {column:cell.cellIndex,top:grid.scrollTop,anchor:start,
    offset:columns[start].getBoundingClientRect().left-left,
    visible:rect.right>left&&rect.left<grid.getBoundingClientRect().right}
}

export function revealCase(panel,previous){
  const grid=panel.querySelector('.case-grid'),cell=activeButton(grid)?.parentElement
  if(!cell)return
  const left=grid.querySelector('th').getBoundingClientRect().right
  if(previous){
    const anchor=cell.parentElement.cells[previous.anchor]
    if(anchor)grid.scrollLeft+=anchor.getBoundingClientRect().left-left-previous.offset
    grid.scrollTop=previous.top
    if(previous.column===cell.cellIndex&&!previous.visible)return
  }
  const rect=cell.getBoundingClientRect(),box=grid.getBoundingClientRect()
  if(rect.left<left)grid.scrollLeft+=rect.left-left
  else if(rect.right>box.right)grid.scrollLeft+=Math.min(rect.right-box.right,rect.left-left)
}

// Keep native touch, trackpad, scrollbar and vertical table scrolling.
// A plain mouse can pan a wide row without also activating a cell.
export function bindCases(root){
  for(const type of ['pointerover','pointerout'])root.addEventListener(type,e=>{
    if(e.pointerType==='touch')return
    const cell=e.target.closest('.case-picker td')
    if(!cell||cell.contains(e.relatedTarget))return
    column(cell,classes=>classes.toggle('hovered',type==='pointerover'))
  })
  root.addEventListener('wheel',e=>{
    if(e.ctrlKey||e.metaKey||e.shiftKey||e.deltaX||!e.deltaY)return
    const grid=e.target.closest('.case-grid')
    if(!grid||grid.scrollHeight>grid.clientHeight)return
    const left=grid.scrollLeft
    grid.scrollLeft+=e.deltaY*(e.deltaMode===1?18:e.deltaMode===2?grid.clientWidth:1)
    if(grid.scrollLeft!==left)e.preventDefault()
  },{passive:false})
  root.addEventListener('pointerdown',e=>{
    if(e.pointerType!=='mouse'||e.button!==0)return
    const grid=e.target.closest('.case-grid')
    if(!grid||grid.scrollWidth<=grid.clientWidth||e.clientY>=grid.getBoundingClientRect().top+grid.clientHeight)return
    const left=grid.scrollLeft,events=new AbortController()
    const options={signal:events.signal}
    function end(event){
      if(event?.pointerId!=null&&event.pointerId!==e.pointerId)return
      events.abort()
      grid.classList.remove('dragging')
    }
    window.addEventListener('pointermove',move=>{
      if(move.pointerId!==e.pointerId)return
      const dx=move.clientX-e.clientX
      if(!grid.hasPointerCapture(move.pointerId)){
        if(Math.abs(dx)<6)return
        if(!grid.isConnected||!move.buttons)return end()
        grid.setPointerCapture(move.pointerId)
        grid.classList.add('dragging')
      }
      grid.scrollLeft=left-dx
    },options)
    for(const type of ['pointerup','pointercancel','blur'])window.addEventListener(type,end,options)
    grid.addEventListener('lostpointercapture',end,options)
  })
}

export function verifiedCases(lesson,task,report){
  if(!lesson.hasCases)return ''
  const rows=task.workshop?sampleRows(lesson,task,report,false,true):exampleRows(lesson,task,report,true)
  return matrix(rows,null)+conditionPanel(task,false,true)
}
