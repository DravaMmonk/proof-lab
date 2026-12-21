// Each project owns a toolchain and a closed set of declarations.
import {readFileSync as read,writeFileSync as write,mkdtempSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {execFileSync,spawnSync} from 'node:child_process'
import {course} from '../../dist/course/lessons.js'
import {digest,inputsHash,projects} from './verification-inputs.mjs'
import {leanSource} from './lean-source.mjs'

const inputs=inputsHash()
const load=file=>JSON.parse(read('dist/levels/'+file))
const {lessons}=course(load('index.json').map(load))
const tasks=JSON.parse(execFileSync(process.execPath,['tools/verification/export-proofs.mjs'],{maxBuffer:32e6}))
const workspace=new Map(lessons.map(l=>[l.id,l.config.proofWorkspace??'course']))
const order=new Map(lessons.map((l,i)=>[l.id,i]))
const files=new Map(),rows=[],versions={},axioms={}
for(const id of workspace.values())if(!Object.hasOwn(projects,id))throw Error('Unknown Lean project '+id)

function trace(stdout,root){
  const values=tag=>stdout.split('\n').filter(s=>s.startsWith('QED-'+tag+' ')).map(s=>s.split(' ')[1])
  const reachable=Number(values('TRACE')[0]),steps=values('STEP').sort()
  const required=values('INPUT'),excluded=values('EXCLUDED')
  if(!reachable||!steps.includes(root)||!required.length||!excluded.length)throw Error('Missing proof trace')
  return {root,reachable,steps,required,excluded}
}

function check(id,project,tmp){
  const {module,cwd,pins,root}=project
  const group=tasks.filter(t=>workspace.get(t.level)===id)
  if(!group.length)throw Error('No references for '+id)
  const {source,checks,rows:items,declaredAxioms,noChoice}=leanSource(project,lessons,group)
  const binary=id==='course'?process.env.LEAN:process.env.FRONTIER_LEAN
  const prefix=binary?[]:['env','lean']
  const pin=read(pins[0],'utf8').trim().split(':v')[1]
  const version=execFileSync(binary||'lake',[...prefix,'--version'],{cwd,encoding:'utf8'}).trim()
  if(!version.includes('version '+pin+','))throw Error('Expected Lean '+pin+', got '+version)
  const file=join(tmp,module+'.lean')
  write(file,source)
  const result=spawnSync(binary||'lake',[...prefix,'-j4',file],{cwd,encoding:'utf8',maxBuffer:32e6})
  if(result.status!==0||/warning:|error:/.test(result.stdout)){
    console.error(result.stdout.split('\n').filter(l=>!l.includes('axioms')).join('\n'),result.stderr)
    throw result.error||Error('Lean check failed in '+id)
  }
  for(const name of checks){
    const pattern=root?'^QED-AXIOMS '+name+' \\[([^\\]]*)\\]$':
      "'"+name+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])"
    const match=result.stdout.match(new RegExp(pattern,'m'))
    if(!match||Object.hasOwn(axioms,name))throw Error('Missing or duplicate axiom audit for '+name)
    const used=match[1]?.split(/,\s*/).filter(Boolean)||[]
    if(used.some(x=>!['propext','Quot.sound','Classical.choice'].includes(x)))throw Error(name+' '+used)
    if((name.startsWith('q_08_equivalence_')||noChoice.has(name))&&used.includes('Classical.choice'))throw Error('Classical dependency '+name)
    const expected=declaredAxioms.get(name)
    if(expected&&expected.toSorted().join()!==used.toSorted().join())throw Error('Unexpected axioms for '+name+' '+used)
    axioms[name]=used
  }
  files.set(module+'.lean',source)
  versions[id]={version,module,sourceSHA256:digest(source),declarations:checks.length,
    ...(root?{trace:trace(result.stdout,root)}:{})}
  rows.push(...items.map(row=>({...row,workspace:id})))
  console.log(module,version,checks.length,'declarations')
}
const tmp=mkdtempSync(join(tmpdir(),'qed-'))
try{
  for(const [id,project] of Object.entries(projects))check(id,project,tmp)
  if(inputs!==inputsHash())throw Error('Verification inputs changed during run')
  rows.sort((a,b)=>order.get(a.level)-order.get(b.level))
  const report={projects:versions,inputsSHA256:inputs,referencesSHA256:digest(JSON.stringify(tasks)),
    levels:lessons.length,tasks:tasks.length,cases:rows.length,subgoals:rows.filter(r=>r.kind==='subgoals').length,
    declarations:Object.keys(axioms).length,rows,axioms}
  for(const [name,source] of files)write('dist/generated/'+name,source)
  write('dist/generated/verification.json',JSON.stringify(report,null,2)+'\n')
  console.log(report.levels,'levels',tasks.length,'tasks',rows.length,'cases',report.declarations,'declarations')
}finally{rmSync(tmp,{recursive:true,force:true})}
