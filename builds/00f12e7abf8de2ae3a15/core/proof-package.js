import {assess,validate} from './proof.js'

// An exchange document for one task. Trust only the installed course when
// rebuilding a submission. In particular, client status and policy are hints.
export function proofPackage(lessons,task,board){
  const cases=task.cases.map((c,index)=>{
    const {ir,pass,judgments}=assess(board,c)
    return {index,exercisePassed:pass,judgments:judgments||[],proof:ir}
  })
  const used=new Set(cases.flatMap(c=>c.proof.rules))
  const origins={}
  for(const level of lessons){
    if(level.id===task.id)break
    for(const [i,op] of level.rewards.entries()){
      if(used.has(op))origins[op]={level:level.id,task:level.tasks[i]?.taskId||level.tasks[0].taskId}
    }
  }
  return {format:'qed.task',version:1,level:task.id,task:task.taskId,
    ...(task.scope?{scope:task.config.scope}:{}),
    policy:{tools:[...task.tools],canAdd:task.canAdd,canDelete:task.deletable,boardValid:validate(board,task)},
    origins,cases}
}
