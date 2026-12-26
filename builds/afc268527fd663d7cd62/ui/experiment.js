import {observe} from '../core/workshop/experiment.js'
import {wireTerms} from '../board/port-pattern.js'
import {notation} from '../board/notation.js'
import {session} from '../course/session.js'
import {esc,code,formulaMarkup} from './dom.js'
import {dialog,actionBar,primary} from './dialogs.js'

function readings(report,limit){
  const {ir}=report,{full}=notation(session.task,report)
  const inspect=ir.nodes.filter(n=>n.op==='testWire').map(n=>n.id)
  const names=['输入',...inspect.map((_,i)=>'观察'+(inspect.length>1?' '+(i+1):'')),
    ...ir.goals.map((_,i)=>session.task.goalTerms[i]||'输出 '+(i+1))]
  const ids=[...inspect,...ir.goals.map(g=>g.root)]
  const term=wireTerms(ir)
  const key=ids.map((id,i)=>id&&ir.facts[id]?.valid?
    '<div><b>'+esc(names[i+1])+'</b>'+code(full(term(id)))+'</div>':'').join('')
  const rows=observe(ir,inspect,limit)
  const head=names.map(label=>'<th scope="col">'+esc(label)+'</th>').join('')
  const content=rows.map(row=>'<tr>'+row.map((s,i)=>{
    const value=formulaMarkup(i?s:full(s))
    if(!i)return '<th scope="row">'+value+'</th>'
    const cls=s==='真'?'yes':s==='假'?'no':s==='—'?'empty':''
    return '<td class="'+cls+'">'+value+'</td>'
  }).join('')+'</tr>').join('')
  const hints=[]
  if(ir.given.some(g=>g.type.startsWith('Bool → '))||ir.goals.some(g=>g.statement.includes('(Bool →')))
    hints.push('输入的两位数依次表示假、真时的返回值。0 表示假，1 表示真。')
  if(ids.some(id=>id&&ir.types[ir.facts[id]?.type]?.op==='→')){
    if(ir.goals.some(g=>g.statement==='Bool → Bool → Prop'))hints.push('按第一项的假、真分行，用斜线隔开。每行依次代入第二项的假、真。')
    else if(ir.workshop.recurrence?.shape==='list')hints.push('依次传入空表、[2]、[2, 3]、[0, 1, 2]。')
    else if(ir.workshop.recurrence)hints.push('序列从第 0 项读到第 4 项。')
    else hints.push('斜线两侧依次是输入假、真时的结果。')
  }
  if(rows.some(row=>row.includes('—')))hints.push('横线表示还未接好，或当前支路无法单独计算。')
  return (key?'<div class="wire-readout">'+key+'</div>':'')+
    '<div class="wire-table" tabindex="0"><table aria-label="当前线路的读数"><thead><tr>'+head+
    '</tr></thead><tbody>'+content+'</tbody></table></div>'+
    (hints.length?'<p class="sub">'+hints.join('')+'</p>':'')
}

export function showExperiment(){
  if(!session.task.workshop)return
  const watch=session.lesson.tools.includes('testWire')
  dialog('观察线路','<p>这里记录你接出的结果。'+(watch?'把输出分一根线接入「观察」，就能并排查看中间值。':'')+
    '提交时会另外检验题目中的全部条件。</p>'+readings(session.report,16)+
    actionBar(primary('close','继续接线','wire')),'reading observations bottom-sheet')
}

export function experimentResult(report){
  const {scope,work}=report.certificate
  return '<div class="outcomes"><h3>'+esc(scope)+'</h3>'+
    (work?'<p class="checked-law">'+formulaMarkup(work)+'。</p>':'')+readings(report,6)+'</div>'
}
