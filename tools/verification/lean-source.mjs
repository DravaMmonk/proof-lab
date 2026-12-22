// Only installed course graphs are rendered into executable Lean.
import {readFileSync as read} from 'node:fs'
import {assess,validate} from '../../dist/core/proof.js'
import {playableTask} from '../../dist/course/lessons.js'
import {preview} from '../../dist/core/lean-preview.js'

// The two Lean workspaces are independent. Within a workspace, replay an
// earned rule by applying its originating declaration with inferred parameters.
function referencePrinter(declarations){
  const parameters={identity:1,constant:2,compose:3,iterate:1,left:2,right:2,andSwap:2,
    symm:3,trans:4,leAnti:3,leChain:4,addEq:5,mulEq:5,strong:1}
  return (op,args,ir)=>{
    const name=declarations.get(op)
    if(!name)return
    // Open arithmetic expressions use the standard notation connected by
    // the universally quantified laws below. Closed computations use the def.
    if(!ir.behavior&&['addNat','mulNat','powNat','predNat','flip','boolAnd','boolOr'].includes(op))return
    const terms=args.map(s=>s.includes(' ')?'('+s+')':s)
    if(op==='congr')return name+' _ _ _ '+terms[0]+' _ '+terms[1]
    if(op==='contra')return name+' _ _ False '+terms.join(' ')
    if(op==='dne')return name+' _ False False '+terms[0]
    return [name,...Array(parameters[op]||0).fill('_'),...terms].join(' ')
  }
}
function behavior(ir,name,ctx,i,add,declarations){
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
      law(1,'∀ n : Nat, '+fn+' n = '+a+' + n','fun n => by induction n with\n  | zero => rfl\n  | succ n ih => exact congrArg Nat.succ ih')
      law(2,a+' + 0 = '+a,'Eq.symm ('+name+'_law1 '+a+' 0)')
      law(3,'∀ n : Nat, '+a+' + Nat.succ n = Nat.succ ('+a+' + n)',
        'fun n => Eq.trans (Eq.symm ('+name+'_law1 '+a+' (n+1))) (congrArg Nat.succ ('+name+'_law1 '+a+' n))')
      break
    case 'one':case 'arithmetic':case 'fare':if(!ir.sample)throw Error('Missing fare sample');break
    case 'price':case 'branches':law(1,fn+' false = '+a);law(2,fn+' true = '+f);break
    case 'predNat':law(1,fn+' 0 = 0');law(2,'∀ n : Nat, '+fn+' (n+1) = n','fun _ => rfl');break
    case 'mulNat':case 'powNat':{
      const mul=ir.behavior==='mulNat'
      law(1,fn+' 0 = '+(mul?'0':'1'))
      const operation=mul?'+':'*',result=mul?'*':'^'
      const step=declarations.get(mul?'addNat':'mulNat')+(mul?'_law1':'_law3')
      law(2,'∀ n : Nat, '+fn+' (n+1) = '+fn+' n '+operation+' '+a,'fun n => '+step+' ('+fn+' n) '+a)
      law(3,'∀ n : Nat, '+fn+' n = '+a+' '+result+' n',
        'fun n => by induction n with\n  | zero => rfl\n  | succ n ih => exact Eq.trans ('+name+'_law2 '+a+' n) (congrArg (fun v => v '+operation+' '+a+') ih)')
      law(4,'∀ n : Nat, '+a+' '+result+' (n+1) = '+a+' '+result+' n '+operation+' '+a,
        'fun n => Eq.trans (Eq.symm ('+name+'_law3 '+a+' (n+1))) (Eq.trans ('+name+'_law2 '+a+' n) (congrArg (fun v => v '+operation+' '+a+') ('+name+'_law3 '+a+' n)))')
      break
    }
    case 'boolAnd':case 'boolOr':{
      let k=0
      for(const x of ['false','true'])for(const y of ['false','true'])
        law(++k,fn+' '+x+' '+y+' = '+(ir.behavior==='boolAnd'?'Bool.and':'Bool.or')+' '+x+' '+y)
      break
    }
    case 'flip':law(1,fn+' true = false');law(2,fn+' false = true');break
    case 'rec':case 'iterate':
      law(1,fn+' 0 = '+a)
      law(2,'∀ n : Nat, '+fn+' (n+1) = '+f+(ir.behavior==='rec'?' n':'')+' ('+fn+' n)','fun _ => rfl');break
    default:throw Error('No behavior specification '+ir.behavior)
  }
}

export function leanSource({sources,after},lessons,tasks){
  const available=lessons.map((_,i)=>i)
  const declarations=new Map(),referenceStep=referencePrinter(declarations)
  const lines=sources.map(f=>read(f,'utf8')),rows=[],checks=[]
  const declaredAxioms=new Map(),noChoice=new Set()
  function add(name,decl,kind='theorem'){
    if(/\b(sorry|admit|axiom|unsafe|native_decide)\b|…/.test(decl))throw Error(decl)
    lines.push(kind+' '+name+' '+decl,after?'':'#print axioms '+name)
    checks.push(name)
  }
  for(const t of tasks)for(const {index,proof:ir,judgments} of t.cases){
    const key='q_'+t.level.replaceAll('-','_')+'_'+t.task+'_'+index
    lines.push('\n-- '+key)
    const ctx=[ir.context,...ir.given.filter(v=>!v.local&&!v.constant).map(v=>'('+v.term+' : '+v.type+')')].filter(Boolean).join(' ')
    const first=checks.length,targets=[],alternatives=[]
    const base=lessons.find(l=>l.id===t.level).tasks.find(l=>l.taskId===t.task)
    // A wiring exercise can return both data and a proof of a named proposition.
    const props=[...ctx.matchAll(/\(([^():]+) : Prop\)/g)].flatMap(m=>m[1].split(' '))
    const kind=g=>base.taskKind==='proof'||props.includes(g.statement)?'theorem':'noncomputable def'
    // Check every trial, including any counterexamples unused in the reference.
    for(const v of ir.given)if(v.constant){
      if(/^s\d+-/.test(t.level)||v.axioms||v.origins)add(key+'_'+v.id,ctx+' : '+v.type+' := '+v.term,'noncomputable abbrev')
      if(v.axioms)declaredAxioms.set(key+'_'+v.id,v.axioms)
      if(v.trial)add(key+'_trial_'+v.id,ctx+' : '+v.trial.type+' := '+v.trial.term)
    }
    const {terms}=preview(ir,referenceStep)
    for(const [i,g] of ir.goals.entries()){
      const name=key+'_'+i
      let term=terms[g.root]
      if(ir.assessment==='subgoals'){
        // Inspect the exact requested proof state, then close it with the next task.
        const n=ir.nodes.find(n=>n.id===g.root),local=ir.facts[n.binds].name
        const [hyp,target]=judgments[i].split(' ⊢ ')
        const next=tasks.find(u=>u.level===t.level&&u.task==='1').cases[index].proof
        if(n.args[0]!==null)throw Error(key)
        term='by\n  intro '+local+'\n  guard_hyp '+hyp+'\n  guard_target = '+target+'\n  exact ('+preview(next,referenceStep).terms[next.goals[i].root]+') '+local
      }else if(!term||!ir.verification.local)throw Error(key)
      add(name,ctx+' : '+g.statement+' := '+term,kind(g))
      targets.push(name)
      if(ir.assessment==='noChoice')noChoice.add(name)
      if(ir.behavior)behavior(ir,name,ctx,i,add,declarations)
      if(base.creationCase===index)declarations.set(base.config.creates,name)
    }
    const alt=base.config.alternativeAnswer
    if(alt){
      const opened=playableTask(base,available)
      if(!validate(alt,opened))throw Error('Invalid alternative '+key)
      const answer=assess(alt,base.cases[index])
      if(!answer.pass)throw Error('Failed alternative '+key+' '+answer.first.msg)
      const printed=preview(answer.ir,referenceStep)
      ir.goals.forEach((g,i)=>{
        const name=key+'_alt_'+i
        add(name,ctx+' : '+g.statement+' := '+printed.terms[answer.ir.goals[i].root],kind(g))
        if(answer.ir.behavior)behavior(answer.ir,name,ctx,i,add,declarations)
        alternatives.push(name)
        if(ir.assessment==='noChoice')noChoice.add(name)
      })
    }
    const scope=t.scope?{scope:t.scope,assumptions:ir.given.filter(g=>!g.constant&&!g.local)
      .map(g=>({term:g.term,type:g.type}))}:{}
    rows.push({level:t.level,task:t.task,case:index+1,kind:ir.assessment,...scope,targets,...(alternatives.length?{alternatives}:{}),checks:checks.slice(first)})
  }
  if(after){
    const roots=checks.map(n=>'``'+n).join(',\n  ')
    lines.push('private def referenceNames : List Lean.Name := [\n  '+roots+']\n',read(after,'utf8').trimEnd())
  }
  return {source:lines.join('\n')+'\n',rows,checks,declaredAxioms,noChoice}
}
