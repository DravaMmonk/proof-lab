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
