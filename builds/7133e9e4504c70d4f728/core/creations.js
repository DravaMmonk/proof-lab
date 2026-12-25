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
export function checkCreation(task){
  const {creates:kind,behavior,assessment,scope}=task.config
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
