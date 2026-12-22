// Only output sockets gate submission. Internal proof errors still need feedback.
export function submission({task,lesson,board,busy,checked,report}){
  if(busy)return {state:'busy',label:'快进',icon:'fast'}
  if(checked&&report.pass)return {state:'pass',label:'通关小结',icon:'check'}
  const label={construction:'运行案例',definition:'检查函数',proof:'验证证明'}[lesson.taskKind]
  const missing=task.goals.flatMap((_,i)=>board.links['t'+i+'.0']?[]:['t'+i])
  if(missing.length){
    if(lesson.optional)return {state:'skip',label:'跳过本关',icon:'taskNext'}
    return {state:'incomplete',label,icon:'flag',missing}
  }
  return {state:checked?'fail':'ready',label,icon:'flag'}
}
