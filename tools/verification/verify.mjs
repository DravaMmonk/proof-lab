// Run in the pinned Lake environment. Nothing is sent to a verification service.
import {readFileSync as read,writeFileSync as write,mkdtempSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {execFileSync,spawnSync} from 'node:child_process'
import {digest,inputsHash,sources} from './verification-inputs.mjs'
const inputs=inputsHash()
import {assess,validate} from '../../dist/core/proof.js'
import {course,playableTask} from '../../dist/course/lessons.js'
const load=file=>JSON.parse(read('dist/levels/'+file))
const {lessons}=course(load('index.json').map(load))
const available=lessons.map((_,i)=>i)
import {preview} from '../../dist/core/lean-preview.js'
const lean=process.env.LEAN||'lean', pin=read('lean-toolchain','utf8').trim().split(':v')[1]
const version=execFileSync(lean,['--version'],{encoding:'utf8'}).trim()
if(!version.includes('version '+pin+','))throw Error('Expected Lean '+pin+'; '+version)
const tasks=JSON.parse(execFileSync(process.execPath,['tools/verification/export-proofs.mjs'],{maxBuffer:32e6}))
const lines=sources.map(f=>read(f,'utf8')),rows=[],checks=[]
const declaredAxioms=new Map(),noChoice=new Set()
function add(name,decl,kind='theorem'){
  if(/\b(sorry|admit|axiom|unsafe|native_decide)\b|…/.test(decl))throw Error(decl)
  lines.push(kind+' '+name+' '+decl,'#print axioms '+name)
  checks.push(name)
}
function behavior(ir,name,ctx,i){
  const vars=ir.given.map(x=>x.term),[a,f,g]=vars
  const params=[...ir.context.matchAll(/\(([^():]+) : /g)].map(m=>m[1])
  const fn=[name,...params,...vars.filter((_,i)=>!ir.given[i].constant)].join(' ')
  const law=(k,statement,proof='rfl')=>add(name+'_law'+k,ctx+' : '+statement+' := '+proof)
  if(ir.sample)law(0,fn+(ir.goals[i].statement==='Nat → Nat'?' '+ir.sample.argument:'')+' = '+ir.sample.expected[i])
  switch(ir.behavior){
    case 'apply':law(1,fn+' = '+a+' '+f);break
    case 'chain':law(1,fn+' = '+g+' ('+f+' '+a+')');break
    case 'partial':law(1,fn+' = '+a+' '+g+(i?'':' '+f));break
    case 'passId':law(1,fn+' = '+a+' (fun x => x)');break
    case 'passConst':law(1,fn+' = '+a+' (fun _ => '+f+')');break
    case 'passCompose':law(1,fn+' = '+f+' (fun x => '+a+' ('+g+' x))');break
    case 'passBoth':law(1,fn+' = '+f+' (fun x => x) (fun _ => '+a+')');break
    case 'pack':law(1,fn+' = some '+a);break
    case 'identity':law(1,fn+' = fun x => x');break
    case 'constant':law(1,fn+' = fun _ => '+a);break
    case 'nested':law(1,fn+' = fun _ x => x');break
    case 'fixed':law(1,fn+' = fun _ => '+f+' '+a);break
    case 'compose':law(1,fn+' = fun x => '+f+' ('+a+' x)');break
    case 'wrap':law(1,fn+' = fun x => some x');break
    case 'lift':law(1,'∀ x : '+params[0].split(' ')[0]+', '+fn+' (Quot.mk '+params[1]+' x) = '+params[2]+' x','fun _ => rfl');break
    case 'bits':law(1,'Q.BitSpec '+name,'Q.bitsOK q_s2_6_half_1_0_0');break
    case 'addNat':
      law(1,'∀ n : Nat, '+fn+' n = '+a+' + n','fun n => by induction n with\n  | zero => rfl\n  | succ n ih => exact congrArg Nat.succ ih');break
    case 'fare':if(!ir.sample)throw Error('Missing fare sample');break
    case 'price':case 'branches':law(1,fn+' false = '+a);law(2,fn+' true = '+f);break
    case 'flip':law(1,fn+' true = false');law(2,fn+' false = true');break
    case 'rec':case 'iterate':
      law(1,fn+' 0 = '+a)
      law(2,'∀ n : Nat, '+fn+' (n+1) = '+f+(ir.behavior==='rec'?' n':'')+' ('+fn+' n)','fun _ => rfl');break
    default:throw Error('No behavior specification '+ir.behavior)
  }
}
for(const t of tasks)for(const {index,proof:ir,judgments} of t.cases){
  const key='q_'+t.level.replaceAll('-','_')+'_'+t.task+'_'+index
  lines.push('\n-- '+key)
  const ctx=[ir.context,...ir.given.filter(v=>!v.local&&!v.constant).map(v=>'('+v.term+' : '+v.type+')')].filter(Boolean).join(' ')
  const first=checks.length
  const base=lessons.find(l=>l.id===t.level).tasks.find(l=>l.taskId===t.task)
  // A wiring exercise can return both data and a proof of a named proposition.
  const props=[...ctx.matchAll(/\(([^():]+) : Prop\)/g)].flatMap(m=>m[1].split(' '))
  const kind=g=>base.taskKind==='proof'||props.includes(g.statement)?'theorem':'noncomputable def'
  // Check every trial, including any counterexamples unused in the reference.
  for(const v of ir.given)if(v.constant){
    if(/^s\d+-/.test(t.level)||v.axioms)add(key+'_'+v.id,ctx+' : '+v.type+' := '+v.term,'noncomputable abbrev')
    if(v.axioms)declaredAxioms.set(key+'_'+v.id,v.axioms)
    if(v.trial)add(key+'_trial_'+v.id,ctx+' : '+v.trial.type+' := '+v.trial.term)
  }
  const {terms}=preview(ir)
  for(const [i,g] of ir.goals.entries()){
    const name=key+'_'+i
    let term=terms[g.root]
    if(ir.assessment==='subgoals'){
      // Inspect the exact requested proof state, then close it with the next task.
      const n=ir.nodes.find(n=>n.id===g.root),local=ir.facts[n.binds].name
      const [hyp,target]=judgments[i].split(' ⊢ ')
      const next=tasks.find(u=>u.level===t.level&&u.task==='1').cases[index].proof
      if(n.args[0]!==null)throw Error(key)
      term='by\n  intro '+local+'\n  guard_hyp '+hyp+'\n  guard_target = '+target+'\n  exact ('+preview(next).terms[next.goals[i].root]+') '+local
    }else if(!term||!ir.verification.local)throw Error(key)
    add(name,ctx+' : '+g.statement+' := '+term,kind(g))
    if(ir.assessment==='noChoice')noChoice.add(name)
    if(ir.behavior)behavior(ir,name,ctx,i)
  }
  const alt=base.config.alternativeAnswer
  if(alt){
    const opened=playableTask(base,available)
    if(!validate(alt,opened))throw Error('Invalid alternative '+key)
    const answer=assess(alt,base.cases[index])
    if(!answer.pass)throw Error('Failed alternative '+key+' '+answer.first.msg)
    const printed=preview(answer.ir)
    ir.goals.forEach((g,i)=>add(key+'_alt_'+i,ctx+' : '+g.statement+' := '+printed.terms[answer.ir.goals[i].root],kind(g)))
  }
  const scope=t.scope?{scope:t.scope,assumptions:ir.given.filter(g=>!g.constant&&!g.local)
    .map(g=>({term:g.term,type:g.type}))}:{}
  rows.push({level:t.level,task:t.task,case:index+1,kind:ir.assessment,...scope,checks:checks.slice(first)})
}
const source=lines.join('\n')+'\n'
const tmp=mkdtempSync(join(tmpdir(),'qed-'))
try{
  const file=join(tmp,'References.lean')
  write(file,source)
  if(process.env.QED_SOURCE)write(process.env.QED_SOURCE,source)
  const result=spawnSync(lean,['-j4',file],{encoding:'utf8',maxBuffer:32e6})
  if(result.status!==0||/warning:|error:/.test(result.stdout)){
    console.error(result.stdout.split('\n').filter(l=>!l.includes('axioms')).join('\n'),result.stderr)
    throw Error('Lean check failed')
  }
  const axioms={}
  for(const name of checks){
    const match=result.stdout.match(new RegExp("'"+name+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])"))
    if(!match)throw Error('No axiom audit for '+name+' '+result.stdout.slice(0,250))
    const used=match[1]?.split(/,\s*/).filter(Boolean)||[]
    if(used.some(x=>!['propext','Quot.sound','Classical.choice'].includes(x)))throw Error(name+' '+used)
    if((name.startsWith('q_08_equivalence_')||noChoice.has(name))&&used.includes('Classical.choice'))throw Error('Classical dependency '+name)
    const expected=declaredAxioms.get(name)
    if(expected&&expected.toSorted().join()!==used.toSorted().join())throw Error('Unexpected axioms for '+name+' '+used)
    axioms[name]=used
  }
  if(inputs!==inputsHash())throw Error('Verification inputs changed during run')
  const report={version,inputsSHA256:inputs,sourceSHA256:digest(source),referencesSHA256:digest(JSON.stringify(tasks)),levels:new Set(tasks.map(t=>t.level)).size,tasks:tasks.length,cases:rows.length,subgoals:rows.filter(r=>r.kind==='subgoals').length,declarations:checks.length,rows,axioms}
  write('dist/generated/References.lean',source)
  write('dist/generated/verification.json',JSON.stringify(report,null,2)+'\n')
  console.log(version,report.levels,'levels',tasks.length,'tasks',rows.length,'cases',checks.length,'declarations')
}finally{rmSync(tmp,{recursive:true,force:true})}
