import {assess} from '../core/proof.js'
import {definitionExamples} from '../core/computation.js'
import {measurements} from './experiment.js'
import {icon} from '../assets/art.js'
import {caseExpression} from '../board/notation.js'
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
  for(const [i] of task.goals.entries())rows.push({
    name:(verified?'结果':'预期')+' '+(caseExpression(task,i)||task.goalTerms[i]||'y'+(i+1)),
    result:true,ordinal:task.goals.length>1?i+1:'',values:samples.map(s=>s.outputs[i])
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
  if(!checked)rows.push({name:'预期',values:examples.map(e=>e.output),result:true})
  else rows.push({name:'结果',result:true,values:definition?report.results[0].calls.map(c=>c.output):
    report.examples.map(results=>results.map(r=>r.output??r.term).join('，'))})
  return rows
}

// Keep each column selectable without spending a row on serial numbers.
// Repeat row labels on each band, including the non-interactive results sheet.
function matrix(rows,index,available=540){
  const count=rows[0]?.values.length
  if(!count)return code('—')
  const longest=Math.max(...rows.flatMap(r=>r.values.map(v=>String(v).length)))
  const labelWidth=Math.max(...rows.map(r=>r.result?(r.ordinal?30:18):8+r.name.replace(/[^ -~−]/g,'xx').length*7))
  const cell=longest<=2?24:longest<=4?37:longest<=6?50:70
  const width=Math.max(2,Math.floor((available-labelWidth)/cell))
  const size=Math.ceil(count/Math.ceil(count/width))
  const groups=[]
  for(let start=0;start<count;start+=size){
    const body=rows.map(({name,values,result,ordinal,watch},r)=>{
      const label=watch?'<button type="button" data-do="unwatch:'+esc(watch)+'" class="watch-label" aria-label="取消观察 '+esc(name)+'">'+esc(name)+'</button>':
        result?'<span role="img" aria-label="'+esc(name)+'" title="'+esc(name)+'">'+icon(index==null?'check':'flag',16)+(ordinal||'')+'</span>':esc(name)
      const cells=values.slice(start,start+size).map((value,j)=>{
        const i=start+j,active=index===i
        const cls='sample-value'+(value==='真'?' true-value':'')
        const attrs='aria-pressed="'+active+'" tabindex="'+(active?0:-1)+'"'
        const content=code(String(value))
        const cell=index!=null&&!r?btn('sample:'+i,'查看案例 '+rows.map(row=>row.name+' '+row.values[i]).join('，'),null,cls,attrs,content):
          '<div class="'+cls+'">'+content+'</div>'
        return '<td'+(active?' class="current"':'')+(index!=null&&r?' data-do="sample:'+i+'"':'')+'>'+cell+'</td>'
      }).join('')
      return '<tr'+(result?' class="result-row"':'')+'><th scope="row">'+
        label+'</th>'+cells+'</tr>'
    }).join('')
    groups.push('<tbody>'+body+'</tbody>')
  }
  return '<div class="case-grid"'+(index==null?' tabindex="0"':'')+'><table aria-label="案例对照">'+groups.join('')+'</table></div>'
}

export function caseRows(lesson,task,report,checked,hard){
  return task.workshop?sampleRows(lesson,task,report,hard):exampleRows(lesson,task,report,checked,hard)
}

export function casePicker(lesson,task,index,report,checked,hard=false,available,watches=[]){
  const rows=caseRows(lesson,task,report,checked,hard)
  const result=rows.findIndex(row=>row.result)
  rows.splice(result<0?rows.length:result,0,...watches)
  return '<section class="case-picker" id="case-panel" aria-label="案例">'+
    matrix(rows,index,available)+'</section>'
}

// Keep one keyboard entry point even when focus moves back to the circuit.
export function markCase(panel,selected){
  const button=panel?.querySelector('button[data-do^="sample:"][tabindex="0"]')
  if(!button)return
  button.setAttribute('aria-pressed',String(selected))
  const cell=button.closest('td')
  for(const row of cell.closest('tbody').rows)row.cells[cell.cellIndex].classList.toggle('current',selected)
}

export function revealCase(panel,previous){
  const grid=panel.querySelector('.case-grid'),cell=grid?.querySelector('td.current')
  if(!cell)return
  if(previous){
    grid.scrollLeft=previous.scrollLeft
    grid.scrollTop=previous.scrollTop
  }
  const rect=cell.getBoundingClientRect(),box=grid.getBoundingClientRect()
  const left=grid.querySelector('th').getBoundingClientRect().right
  if(rect.left<left)grid.scrollLeft+=rect.left-left
  else if(rect.right>box.right)grid.scrollLeft+=Math.min(rect.right-box.right,rect.left-left)
  const band=cell.closest('tbody').getBoundingClientRect()
  if(band.top<box.top)grid.scrollTop+=band.top-box.top
  else if(band.bottom>box.bottom)grid.scrollTop+=Math.min(band.bottom-box.bottom,band.top-box.top)
}

export function verifiedCases(lesson,task,report){
  const rows=task.workshop?sampleRows(lesson,task,report,false,true):exampleRows(lesson,task,report,true)
  return matrix(rows,null)
}
