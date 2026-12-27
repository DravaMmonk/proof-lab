import {definitionExamples} from '../core/computation.js'
import {measurements} from './experiment.js'
import {icon} from '../assets/art.js'
import {btn,code,esc} from './dom.js'

// Describe the requested result using only public inputs and the task contract.
export function caseValues(task){
  const {given,goals,sample,behavior}=task
  const terms=given.map(v=>v.term)
  const [a,b,c]=terms
  if(sample)return [sample.label,sample.expected.map((n,i)=>goals[i]==='Nat → Nat'?'中间函数('+sample.argument+') = '+n:n).join('，')]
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
  if(task.workshop)return measurements(report.ir).length
  return lesson.taskKind==='definition'?definitionExamples(task.behavior).length:lesson.cases.length
}

function sampleRows(task,report){
  const samples=measurements(report.ir)
  // Keep the evaluator's own short names (notably 00, 01, 10, 11) for functions.
  const inputs=samples.map(s=>s.label.split(/，(?=[^，]+ = )/).map(pair=>pair.split(' = ')))
  const rows=(inputs[0]||[]).map(([name,value],i)=>({
    name:value==null?'输入':name,values:inputs.map(list=>list[i]?.at(-1)??'—')
  }))
  for(const [i] of task.goals.entries())rows.push({
    name:task.goalTerms[i]||'结果'+(task.goals.length>1?i+1:''),result:true,
    values:samples.map(s=>s.outputs[i])
  })
  return rows
}

function exampleRows(lesson,task,report,checked){
  const definition=lesson.taskKind==='definition'
  const examples=definition?definitionExamples(task.behavior):lesson.cases.map(c=>{
    const [input,output]=caseValues(c)
    return {input,output}
  })
  const rows=[]
  if(examples.some(e=>e.context))rows.push({name:'条件',values:examples.map(e=>e.context||'—')})
  rows.push({name:'输入',values:examples.map(e=>e.input)})
  if(!checked)rows.push({name:'预期',values:examples.map(e=>e.output),result:true})
  else rows.push({name:'结果',result:true,values:definition?report.results[0].calls.map(c=>c.output):
    report.examples.map(results=>results.map(r=>r.output??r.term).join('，'))})
  return rows
}

// A card can show a whole function. Give its sample order next to the table.
function legend(task,rows){
  if(!task.workshop)return ''
  const notes=[]
  if(task.given.some(g=>g.type.startsWith('Bool → ')))notes.push('两位数依次表示输入假、真时的结果，0 为假，1 为真。')
  if(task.goals.includes('Bool → Bool → Prop'))notes.push('斜线两侧对应第一项为假、真，每侧再依次代入假、真。')
  else if(task.workshop.recurrence?.shape==='list')notes.push('依次代入空表、[2]、[2, 3]、[0, 1, 2]。')
  else if(task.workshop.recurrence||task.goals.includes('Nat → Nat'))notes.push('序列从第 0 项读到第 4 项。')
  else if(task.goals.some(g=>g.startsWith('Bool → ')))notes.push('斜线两侧依次对应输入假、真。')
  if(rows.some(r=>r.values.includes('—')))notes.push('横线表示尚未接好或当前无法单独计算。')
  return notes.length?'<p class="case-note">'+notes.join('')+'</p>':''
}

function matrix(rows,index,checked){
  const count=rows[0]?.values.length
  if(!count)return '<p class="sub">当前线路还没有可以计算的值。</p>'
  const active=i=>index===i?' class="current"':''
  const headers=rows[0].values.map((_,i)=>'<th scope="col"'+active(i)+'>'+
    (index==null?i+1:btn('sample:'+i,'查看案例 '+(i+1),null,'','aria-pressed="'+(i===index)+'"',i+1))+'</th>').join('')
  const body=rows.map(({name,values,result})=>'<tr'+(result?' class="result-row"':'')+'><th scope="row">'+esc(name)+'</th>'+
    values.map((value,i)=>'<td'+active(i)+(index==null?'':' data-do="sample:'+i+'"')+'><div class="sample-value'+(value==='真'?' true-value':'')+'">'+
      (result&&checked&&value!=='—'?icon('check',14):'')+code(String(value))+'</div></td>').join('')+'</tr>').join('')
  return '<div class="case-grid" tabindex="0"><table aria-label="案例对照"><thead><tr><th scope="col">测试</th>'+headers+
    '</tr></thead><tbody>'+body+'</tbody></table></div>'
}

export function casePicker(lesson,task,index,report,checked){
  const rows=task.workshop?sampleRows(task,report):exampleRows(lesson,task,report,checked)
  const count=rows[0]?.values.length
  const label=task.workshop?'观察':'案例'
  return '<section class="case-picker" id="case-panel" aria-label="'+label+'">'+
    '<div class="case-nav">'+icon(task.workshop?'eye':'cases',18)+'<b>'+label+'</b>'+
    (count>1?btn('case:-1','上一个案例','taskNext')+'<span>'+(index+1)+' / '+count+'</span>'+btn('case:1','下一个案例','taskNext'):'')+
    '</div>'+matrix(rows,index,checked)+legend(task,rows)+'</section>'
}

export function revealCase(panel){
  const grid=panel.querySelector('.case-grid'),cell=grid?.querySelector('th.current')
  if(!cell)return
  const rect=cell.getBoundingClientRect(),box=grid.getBoundingClientRect()
  const left=grid.querySelector('th').getBoundingClientRect().right
  if(rect.left<left)grid.scrollLeft+=rect.left-left
  else if(rect.right>box.right)grid.scrollLeft+=Math.min(rect.right-box.right,rect.left-left)
}

export function verifiedCases(lesson,task,report){
  const rows=task.workshop?sampleRows(task,report):exampleRows(lesson,task,report,true)
  return matrix(rows,null,true)+legend(task,rows)
}
