// Check the executable part of the course in a separate, Std-only project.
// No previous verification run or downloaded Mathlib cache is needed here.
import {execFileSync,spawnSync} from 'node:child_process'
import {readFileSync,mkdtempSync,writeFileSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {workshopSource} from './workshop-source.mjs'
import {digest,workshopHash} from './verification-inputs.mjs'

const inputsSHA256=workshopHash()
const binary=process.env.LEAN||'lean'
const version=execFileSync(binary,['--version'],{encoding:'utf8'}).trim()
const pin=readFileSync('lean-toolchain','utf8').trim().split(':v')[1]
if(!version.includes('version '+pin+','))throw Error('Expected Lean '+pin+', got '+version)
const {source,rows,checks,packets}=workshopSource()
const tmp=mkdtempSync(join(tmpdir(),'qed-workshop-'))
try{
  const file=join(tmp,'Workshop.lean')
  writeFileSync(file,source)
  const result=spawnSync(binary,['-j4',file],{encoding:'utf8',maxBuffer:16e6})
  if(result.status!==0||/warning:|error:/.test(result.stdout+result.stderr)){
    console.error(result.stdout?.split('\n').filter(l=>!l.includes('axioms')).join('\n'),result.stderr)
    throw result.error||Error('Workshop.lean failed')
  }
  const axioms={}
  for(const name of checks){
    const pattern=new RegExp("^'"+name+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",'gm')
    const matches=[...result.stdout.matchAll(pattern)]
    if(matches.length!==1)throw Error('Missing or duplicate axiom audit for '+name)
    const used=matches[0][1]?.split(/,\s*/).filter(Boolean)||[]
    if(used.some(k=>!['propext','Quot.sound','Classical.choice'].includes(k)))throw Error(name+' '+used)
    axioms[name]=used
  }
  if(!checks.length||!rows.length||workshopHash()!==inputsSHA256)throw Error('Check inputs changed during run')
  const workshop={version,module:'Workshop',declarations:checks.length,sourceSHA256:digest(source)}
  const report={
    projects:{workshop},inputsSHA256,referencesSHA256:digest(JSON.stringify(packets)),
    levels:new Set(rows.map(r=>r.level)).size,tasks:rows.length,cases:rows.length,declarations:checks.length,
    rows:rows.map(r=>({...r,workspace:'workshop'})),axioms
  }
  writeFileSync('dist/generated/Workshop.lean',source)
  writeFileSync('dist/generated/workshop-check.json',JSON.stringify(report,null,2)+'\n')
  console.log(version,report.levels,'levels',rows.length,'tasks',checks.length,'declarations checked')
}finally{
  rmSync(tmp,{recursive:true,force:true})
}
