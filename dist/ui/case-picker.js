import {btn,code} from './dom.js'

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

export function casePicker(lesson,task){
  const [input,output]=caseValues(task)
  const index=lesson.cases.indexOf(task)+1
  return '<div class="case-picker" role="group" aria-label="切换案例">'+
    '<div class="case-nav">'+btn('case:-1','上一个案例','taskNext')+
    '<span>案例<br>'+index+' / '+lesson.cases.length+'</span>'+btn('case:1','下一个案例','taskNext')+'</div>'+
    '<div class="case-values"><span>输入</span>'+code(input)+'<span>预期</span>'+code(output)+'</div></div>'
}
