import {ops} from './workshop/operators.js'
import {checkOperator} from './workshop/contracts.js'
import {computationKind} from './computation.js'

// A part has a fixed interface. A save supplies its implementation, never its type.
// The public goal and the abstract inputs must match the producing exercise.
const contracts={
  identity:['A → A'],constant:['A → B','B'],compose:['A → C','A → B','B → C'],
  flip:['Bool → Bool'],boolAnd:['Bool → Bool → Bool'],boolOr:['Bool → Bool → Bool'],
  iterate:['Nat → A','A','A → A'],one:['Nat'],predNat:['Nat → Nat'],
  addNat:['Nat → Nat','Nat'],mulNat:['Nat → Nat','Nat'],powNat:['Nat → Nat','Nat'],
  flipTwice:['∀ b : Bool, Bool.not (Bool.not b) = b'],
  left:['P','P ∧ Q'],right:['Q','P ∧ Q'],andSwap:['P ∧ Q → Q ∧ P'],
  contra:['P → False','P → Q','Q → False'],dne:['P','(P → False) → False'],
  symm:['y = x','A','A','x = y'],trans:['x = z','x = y','y = z'],
  congr:['f x = f y','A → B','A','x = y'],
  addEq:['a + c = b + d','a = b','c = d'],mulEq:['a * c = b * d','a = b','c = d'],
  addComm:['∀ b : Nat, a + b = b + a'],
  leChain:['a ≤ c','a ≤ b','b ≤ c'],leAnti:['a = b','a ≤ b','b ≤ a'],
  strong:['∀ n : Nat, P n','∀ n : Nat, Q.Before P n → P n']
}
// A general theorem can be specialized by a fixed arity card. The producers
// must close every object and every premise, with only certified laws in scope.
const closed={
  contra:['(P Q : Prop)','(P → Q) → (Q → False) → P → False'],
  addComm:['','∀ a : Nat, ∀ b : Nat, a + b = b + a'],
  leAnti:['(A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A]','∀ a : A, ∀ b : A, a ≤ b → b ≤ a → a = b'],
  leChain:['(A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A]','∀ a : A, ∀ b : A, ∀ c : A, a ≤ b → b ≤ c → a ≤ c']
}
// Equations certified together with a definition share its submission.
// They cannot be reassigned to another producer, or installed by a flag.
export function products(config){
  const keys=config.creates?[config.creates]:[]
  for(const key of config.consequences||[]){
    const law=ops[key]?.law
    if(!law?.lawNumber||config.id!==law.level||config.taskId!==law.task||
      (config.creates??null)!==law.parent||config.scope||config.assessment||
      !law.parent&&(!config.workshop||config.proofWorkspace!=='workshop'))
      throw Error('定律与来源任务不匹配 '+key)
    keys.push(key)
  }
  return keys
}
export function checkCreation(task){
  const {creates:kind,behavior,assessment,scope}=task.config
  const law=ops[kind]?.law
  if(law&&(law.lawNumber||law.level!==task.id||law.task!==task.taskId))throw Error('定理来源不匹配 '+kind)
  if(['iffChain','forkImp','mapAnd'].includes(kind)){
    const c=task.cases[0],spec=ops[kind]
    const context=kind==='mapAnd'?'(P Q R S : Prop)':'(P Q R : Prop)'
    if(c.context!==context||task.scope||task.taskKind!=='proof'||c.assessment!=='proof'||
        c.given.some(g=>g.local||g.constant)||JSON.stringify(c.given.map(g=>g.type))!==JSON.stringify(spec.inputs)||
        c.goals.length!==1||c.goals[0]!==spec.out)throw Error(spec.title+'需要两条规则和完整的证明')
    return 0
  }
  if(ops[kind]?.theorem||closed[kind]&&task.config.proofWorkspace==='workshop'){
    const c=task.cases[0],[context,type]=closed[kind]??['',ops[kind].out]
    if(c.context!==context||task.scope||task.taskKind!=='proof'||c.assessment!=='proof'||c.given.some(g=>!g.constant)||
      c.goals.length!==1||c.goals[0]!==type)throw Error('封装的定理必须是无额外假设的完整证明 '+kind)
    return 0
  }
  if(task.config.workshop){
    if(!checkOperator(task))throw Error('元件与产出任务不匹配 '+task.id+' / '+kind)
    return 0
  }
  const expected=computationKind(kind)||'proof'
  // Only the displayed proposition is submitted. Data exercises also check
  // every other case, which may include the fully polymorphic signature.
  const index=task.cases.findIndex((c,i)=>{
    if(i&&expected==='proof'||c.goals.length!==1||c.given.some(g=>g.local))return false
    const types=[...c.goals,...c.given.filter(g=>!g.constant).map(g=>g.type)]
    return JSON.stringify(types)===JSON.stringify(contracts[kind])
  })
  if(index<0||scope||assessment==='subgoals'||task.taskKind!==expected||
    (expected!=='proof'&&behavior!==kind)||
    (kind==='one'&&task.cases.some(c=>c.sample?.expected[0]!==1)))
    throw Error('元件与产出任务不匹配 '+task.id+' / '+kind)
  return index
}

// Retain only reachable instructions. Argument indices refer to the original
// exercise, so local variables in separate calls cannot capture one another.
export function program(ir){
  const byId=new Map(ir.nodes.map(n=>[n.id,n])),used=new Set()
  function visit(id){
    if(used.has(id))return
    used.add(id)
    byId.get(id)?.args.forEach(visit)
  }
  const root=ir.goals[0].root
  visit(root)
  return {root,nodes:ir.nodes.filter(n=>used.has(n.id)),inputs:ir.given.map(g=>g.constant?g.term:null)}
}
export function programsUsed(nodes,library){
  const programs={}
  function include({op}){
    if(!Object.hasOwn(library,op)||programs[op])return
    const body=programs[op]=library[op]
    body.nodes.forEach(include)
  }
  nodes.forEach(include)
  return programs
}
