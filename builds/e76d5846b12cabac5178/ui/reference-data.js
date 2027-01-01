// Keep the main proof, other valid terms and unused candidate checks separate.
export function checkGroups(row,axioms){
  const targets=new Set([...row.targets,...(row.alternatives||[])])
  return [
    ['参考答案',row.targets],['另一种答案',row.alternatives||[]],
    ['其他核验',row.checks.filter(k=>!targets.has(k))]
  ].filter(([,keys])=>keys.length).map(([title,keys])=>({
    title,keys,dependencies:[...new Set(keys.flatMap(k=>axioms[k]))]
  }))
}

export function referenceDeclaration(source,name){
  const mark=source.indexOf(' '+name+' ')
  if(mark<0)throw Error('Missing reference '+name)
  const at=source.lastIndexOf('\n',mark)+1
  return source.slice(at).match(/^[^\n]+(?:\n[ \t]+[^\n]+)*/)[0]
}

// The reference bank is deliberately larger than the playable course.
// The same declaration name can occur in isolated Lean workspaces.
export function verifiedCourse(lessons,...reports){
  const rows=[],projects={},axioms={},lookup=new Map()
  const key=(workspace,level,task,i)=>JSON.stringify([workspace,level,task,i])
  for(const report of reports){
    for(const [id,project] of Object.entries(report.projects)){
      if(Object.hasOwn(projects,id))throw Error('重复的核验项目')
      projects[id]=project
    }
    for(const row of report.rows){
      const id=key(row.workspace,row.level,row.task,row.case)
      if(lookup.has(id)||!report.projects[row.workspace])throw Error('重复或无效的核验记录')
      lookup.set(id,{row,report})
    }
  }
  let tasks=0
  for(const level of lessons)for(const t of level.tasks){
    tasks++
    const workspace=t.config.proofWorkspace??'course'
    for(let i=1;i<=t.cases.length;i++){
      const found=lookup.get(key(workspace,t.id,t.taskId,i))
      if(!found)throw Error('缺少核验记录 '+t.id+' / '+t.taskId)
      const {row,report}=found
      if(!row.checks.length||row.targets.some(k=>!row.checks.includes(k)))throw Error('核验目标不完整')
      for(const k of row.checks){
        if(!Array.isArray(report.axioms[k])||Object.hasOwn(axioms,k))throw Error('缺少或重复的公理检查 '+k)
        axioms[k]=report.axioms[k]
      }
      // The archived proof bank retains its original order. The playable
      // route can feature a different, already checked solution first.
      if(t.config.bankForm==='alternative'){
        if(!row.alternatives?.length||row.alternatives.some(k=>!row.checks.includes(k)))
          throw Error('缺少对应的备选证明 '+t.id)
        rows.push({...row,targets:row.alternatives,alternatives:row.targets})
      }else rows.push(row)
    }
  }
  return {rows,projects,axioms,levels:lessons.length,tasks,cases:rows.length}
}
