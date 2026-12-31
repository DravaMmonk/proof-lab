// Layout, allocation counters and insertion order do not change the circuit.
export function sameCircuit(a,b){
  if(a.nodes.length!==b.nodes.length||Object.keys(a.links).length!==Object.keys(b.links).length)return false
  if(!Object.entries(a.links).every(([socket,source])=>b.links[socket]===source))return false
  const nodes=new Map(b.nodes.map(n=>[n.id,n]))
  return a.nodes.every(({id,kind,positions=[]})=>{
    const other=nodes.get(id)
    const selected=other?.positions??[]
    return other?.kind===kind&&positions.length===selected.length&&positions.every(i=>selected.includes(i))
  })
}

// An edit can keep the last check or restore the accepted circuit. A
// different successful solution still needs its own explicit submission.
export function retainsCheck({board,checked,accepted},next){
  return checked&&sameCircuit(board,next)||!!accepted&&sameCircuit(accepted,next)
}

export function submission({lesson,busy,checked,report}){
  if(busy)return {state:'busy',label:'快进',icon:'fast'}
  if(checked&&report.pass)return {state:'pass',label:'通关小结',icon:'check'}
  const label=lesson.presentation.showCases===false?'检查接线':lesson.config.workshop?'检验线路':
    {construction:'运行案例',definition:'检查函数',proof:'验证证明'}[lesson.taskKind]
  return {state:checked?'fail':'ready',label,icon:'flag'}
}
