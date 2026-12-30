// Replay the exact reference circuits as functions and proof terms. State the
// contracts over the original, unrestricted inputs (with just the task's own
// hypotheses), independently of the browser's parameterizations and examples.
import {readFileSync} from 'node:fs'
import {course,playableTask} from '../../dist/course/lessons.js'
import {assessTask,validate} from '../../dist/core/proof.js'
import {preview} from '../../dist/core/lean-preview.js'
import {proofPackage} from '../../dist/core/proof-package.js'
import {route} from '../course/route.mjs'

const prelude=new URL('./WorkshopPrelude.lean',import.meta.url)
const binary={and:'∧',or:'∨',imp:'→',iff:'↔',cut:'-'}
const comparison=['=','≠','<','≤']
const arg=s=>'('+s+')'
function formula(tree,env){
  if(!Array.isArray(tree)){
    if(typeof tree==='string'){
      if(!Object.hasOwn(env,tree))throw Error('Unbound contract variable '+tree)
      return env[tree]
    }
    return String(tree)
  }
  const [op,...children]=tree
  const args=children.map(child=>formula(child,env))
  const [a,b,c]=args
  switch(op){
    case 'apply':return arg(args.join(' '))
    case 'same':return arg(a+(isProposition(children[1])?' ↔ ':' = ')+b)
    case 'even':return arg(a+' % 2 == 0')
    case 'if':return '(Bool.rec (motive := fun _ => Nat) '+c+' '+b+' '+a+')'
    case 'length':return arg('List.length '+a)
    case 'sumList':return arg('List.sum '+a)
    case 'bits':return arg('q_lab_digits_1_0_0 '+a)
    case 'half':return arg(a+' / 2')
    case 'int':return arg('Int.ofNat '+a)
    case 'nat':return Array.isArray(children[0])&&children[0][0]==='abs'?a:arg('Int.toNat '+a)
    case 'rat':return arg((typeof children[0]==='number'?'':'↑')+a+' : Rat')
    case 'abs':return arg('Int.natAbs '+a)
    case 'neg':return arg('-'+a)
    case 'not':return arg('¬ '+a)
    case 'succ':return arg('Nat.succ '+a)
    case 'min':case 'max':return arg(op+' '+a+' '+b)
    case '/':return arg('('+a+' : Rat) / '+b)
    default:
      if(!binary[op]&&![...comparison,'+','-','*','^'].includes(op))throw Error('Missing Lean operator '+op)
      return arg(a+' '+(binary[op]||op)+' '+b)
  }
}
function isProposition(t){
  return Array.isArray(t)&&['not','imp','and','or','iff',...comparison].includes(t[0])
}
// The case analysis in the game may use more variables, e.g. b = a + d.
// No restriction on a or b carries over unless it is in the actual problem.
const hypotheses={
  'lab-clamp/1':'lo ≤ hi','lab-reduce/1':'0 < n',
  'lab-affine/1':'a ≠ 0','lab-affine/3':'a ≠ 0',
  'lab-inside/1':'a < b','lab-refine/1':'a < b','lab-refine/2':'a < b'
}
const special={
  'lab-inventory/1':'rfl',
  'lab-inventory/2':'simp [Nat.add_comm, Nat.two_mul]',
  'lab-overflow/1':'simp [q_lab_digits_1_0_0, Q.earlier, Nat.pow_succ]',
  'lab-edge/1':'cases n <;> simp <;> omega',
  'lab-reduce/1':'cases h : (n % 2 == 0) <;> simp at h ⊢ <;> omega',
  'lab-staircase/2':'cases h : (n % 2 == 0) <;> simp at h ⊢ <;> omega',
  'lab-refine/1':`have p := q_lab_inside_1_0_0_contract a b required
  exact ⟨p.1, q_lab_inside_1_0_0_contract _ _ p.2⟩`,
  'lab-cross/1':`simp only [Int.ofNat_sub, Int.natCast_add, Int.natCast_mul]
  have ha : (a.toNat : Int) - (-a).toNat = a := by omega
  have hb : (b.toNat : Int) - (-b).toNat = b := by omega
  grind`,
  'lab-product/1':`rw [← Rat.divInt_eq_div, ← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]`,
  'lab-reciprocal/1':`rw [← Rat.divInt_eq_div, Rat.div_def, Rat.one_mul, Rat.inv_def]`,
  'lab-divide/1':'exact (Rat.div_def a b).symm',
  'lab-common/1':`have ha : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  rw [← Rat.divInt_eq_div, ← Rat.divInt_add_divInt _ _ ha hb, Rat.num_divInt_den, Rat.num_divInt_den]`,
  'lab-opposite/1':'rw [← Rat.divInt_eq_div, ← Rat.neg_divInt, Rat.num_divInt_den]',
  'lab-square-sign/2':'simp only [show a * a % 2 = a % 2 from Q.squareRem a]'
}
const naturalCases=new Set(['lab-edge','lab-staircase','lab-order','lab-lower','lab-upper','lab-pay','lab-clamp','lab-reduce'])
function tactic(task,key,vars){
  if(special[key])return special[key]
  if(!Object.keys(vars).length)return 'decide +kernel'
  if(task.config.series.id===1){
    const split=Object.keys(vars).filter(k=>vars[k]==='Bool').map(v=>'cases '+v+' <;> ').join('')
    return split+'(try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind'
  }
  if(naturalCases.has(task.id))return 'first | omega | grind'
  return 'grind'
}

function statements(task,ir,names,add){
  const {rules,recurrence,models}=ir.workshop
  const inputs=ir.given.filter(g=>!g.constant)
  const vars=Object.fromEntries(inputs.map(g=>[g.term,g.type]))
  if(task.config.series.id===1&&models)Object.assign(vars,models[0].vars)
  const key=task.id+'/'+task.taskId,first=names[0]
  const ctx=Object.entries(vars).map(([x,t])=>' ('+x+' : '+t+')').join('')+
    (hypotheses[key]?' (required : '+hypotheses[key]+')':'')
  const env=Object.fromEntries(Object.keys(vars).map(x=>[x,x]))
  const fn=name=>[name,...inputs.map(g=>g.term)].join(' ')
  names.forEach((name,i)=>env['$'+i]=arg(fn(name)))
  if(recurrence){
    const f=fn(first)
    if(recurrence.shape==='list'){
      add(first+'_start',ctx+' : '+f+' [] = '+formula(recurrence.base,env)+' := rfl')
      const step=formula(recurrence.step,{...env,n:'n',r:arg(f+' xs')})
      add(first+'_step',ctx+' (n : Nat) (xs : List Nat) : '+f+' (n :: xs) = '+step+' := by first | rfl | apply Nat.add_comm')
      const result=task.config.creates==='lengthL'?'xs.length':'xs.sum'
      add(first+'_contract',ctx+' (xs : List Nat) : '+f+' xs = '+result+' := by\n  induction xs with\n  | nil => rfl\n  | cons n xs ih =>\n    rw ['+first+'_step, ih]\n    simp [Nat.add_comm]')
      return
    }
    if(recurrence.shape==='decrease'){
      add(first+'_start',ctx+' : '+f+' 0 = '+formula(recurrence.base,env)+' := by unfold '+first+'; rw [Q.earlier]; simp')
      const step=formula(recurrence.step,{...env,n:'n',h:f})
      add(first+'_step',ctx+' (n : Nat) (p : 0 < n) : '+f+' n = '+step+' := by\n  unfold '+first+'\n  rw [Q.earlier]\n  simp [Nat.ne_of_gt p, q_lab_reduce_1_0_0_law1 n p]')
      add(first+'_contract',ctx+' (n : Nat) : '+f+' n = if n = 0 then 0 else n.log2 + 1 := by'+`
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Nat.eq_zero_or_pos n with
    | inl h => rw [h, ${first}_start]; rfl
    | inr h =>
      rw [${first}_step n h, ih _ (q_lab_reduce_1_0_0_law1 n h), Nat.log2_def n]
      simp only [if_neg (Nat.ne_of_gt h)]
      split <;> split <;> omega`)
      return
    }
    add(first+'_start',ctx+' : '+f+' 0 = '+formula(recurrence.base,env)+' := rfl')
    const step=recurrence.type==='Bool'?'(Bool.not ('+f+' n))':formula(recurrence.step,{...env,n:'n',r:arg(f+' n')})
    add(first+'_step',ctx+' (n : Nat) : '+f+' (Nat.succ n) = '+step+' := rfl')
    const result={evenB:'(n % 2 == 0)',halfN:'n / 2',subN:'a - n'}[task.config.creates]||'2 * n + 1'
    const stepProof=recurrence.type==='Bool'?
      'apply Bool.eq_iff_iff.mpr; simp; omega':
      recurrence.parity?'cases h : (n % 2 == 0) <;> simp at h ⊢ <;> omega':'omega'
    add(first+'_contract',ctx+' (n : Nat) : '+f+' n = '+result+' := by\n  induction n with\n  | zero => rfl\n  | succ n ih =>\n    rw ['+first+'_step, ih]\n    '+stepProof)
    return
  }
  const tests=rules.map(r=>formula(r.test,env))
  add(first+'_contract',ctx+' : '+tests.join(' ∧ ')+' := by\n  unfold '+names.join(' ')+'\n  '+tactic(task,key,vars))
  if(task.id==='lab-reduce'){
    add(first+'_law1',' (n : Nat) (p : 0 < n) : n / 2 < n := ('+first+'_contract n p).2.2')
    add(first+'_law2',' (n : Nat) : 2 * (n / 2) + n % 2 = n := Q.divTwo n')
  }
  if(task.id==='lab-square-sign'&&task.taskId==='2')add(first+'_law1',' (n : Nat) : Q.mod2 (n * n) = n % 2 := Q.squareRem n')
  if(task.id==='lab-cross'){
    add(first+'_law1',' (x y : Int) : x * y = y * x := by'+`
  rw [← ${first}_contract x y, ← ${first}_contract y x]
  unfold ${first}
  grind`)
  }
  if(task.id==='lab-product'){
    add(first+'_law1',' (x y : Rat) : x * y = y * x := Rat.mul_comm x y')
    add(first+'_law2',' (x y z : Rat) : x * y * z = x * (y * z) := Rat.mul_assoc x y z')
    add(first+'_law3',' (a b c d : Int) : Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d) := Rat.divInt_mul_divInt a c')
  }
  if(task.id==='lab-unit')add(first+'_law1',' (x : Rat) : x * 1 = x := by grind')
  if(task.id==='lab-reciprocal')add(first+'_law1',' (x : Rat) : Rat.inv x = Q.frac (Q.den x) (Rat.num x) := by'+`
  change x⁻¹ = _
  rw [← Rat.one_mul x⁻¹, ← Rat.div_def, ← ${first}_contract]
  unfold ${first}
  rw [← Rat.divInt_eq_div]`)
}
function referenceStep(op,terms){
  if(op==='contra')return 'q_lab_deny_proof_2_0_0 _ _ '+terms.map(arg).join(' ')
  const name={leChain:'Nat.le_trans',leAnti:'Nat.le_antisymm',addComm:'q_lab_swap_1_0_0',betweenQ:'q_lab_inside_1_0_0'}[op]
  if(name)return name+' '+terms.map(arg).join(' ')
}
export function workshopSource(){
  const {lessons}=course(route())
  const rows=[],checks=[],packets=[]
  const lines=[readFileSync(prelude,'utf8')]
  function add(name,tail,kind='theorem'){
    if(!/^[a-zA-Z0-9_]+$/.test(name)||checks.includes(name))throw Error('Invalid declaration '+name)
    checks.push(name)
    lines.push(kind+' '+name+tail)
  }
  for(const level of lessons.filter(l=>l.config.proofWorkspace==='workshop'))for(const task of level.tasks){
    const key='q_'+level.id.replaceAll('-','_')+'_'+task.taskId+'_0',start=checks.length
    const first=task.cases[0]
    const inputs=first.given.filter(g=>!g.constant).map(g=>'('+g.term+' : '+g.type+')')
    const ctx=[first.context,...inputs].filter(Boolean).map(s=>' '+s).join('')
    lines.push('\n-- '+level.id+' / '+task.taskId)
    for(const [i,g] of first.given.entries())if(g.constant)
      add(key+'_s'+i,ctx+' : '+g.type+' := '+g.term,'noncomputable abbrev')
    for(const [id,law] of Object.entries(first.laws||{}))
      add(key+'_'+id,ctx+' : '+law.type+' := '+law.term,'noncomputable abbrev')
    function solution(board,stem,active){
      const report=assessTask(board,active)
      if(active.cases.length!==1||!validate(board,active)||!report.pass)throw Error('Invalid graph '+stem)
      packets.push(proofPackage(lessons,active,board))
      const {terms}=preview(report.ir,referenceStep)
      const names=report.ir.goals.map((g,i)=>{
        const name=stem+'_'+i,term=terms[g.root]
        if(!term||term.includes('…'))throw Error('Missing term '+name)
        add(name,ctx+' : '+g.statement+' := '+term,task.taskKind==='proof'?'theorem':'noncomputable def')
        return name
      })
      if(report.ir.workshop)statements(task,report.ir,names,add)
      return names
    }
    // The primary circuit must work on its own path. Alternatives may reuse
    // permitted parts from other branches that precede this task.
    const targets=solution(task.config.referenceAnswer,key,task)
    const alt=task.config.alternativeAnswer
    const alternatives=alt?solution(alt,key+'_alt',playableTask(task,task.bonuses.map(b=>b.index))):null
    rows.push({level:level.id,task:task.taskId,case:1,kind:task.taskKind,targets,...(alternatives?{alternatives}:{}),checks:checks.slice(start)})
  }
  lines.push('\n-- Check transitive axiom dependencies for every declaration.')
  for(const name of checks)lines.push('#print axioms '+name)
  return {source:lines.join('\n')+'\n',rows,checks,packets}
}
