import {parts,primitives} from '../core/components.js'
import {ops} from '../core/workshop/operators.js'
import {findResult} from './library.js'

// Spell out the public Lean operation, never a circuit template such as $0.
// A checked example is evidence about one input, not a general Lean rule.
export function primitiveForm(kind){
  if(!Object.hasOwn(primitives,kind))return
  if(kind==='probe')return '只核验题目给出的实例'
  if(kind==='subst')return 'Eq.rec (motive := fun y _ => P y) hp h'
  if(kind==='ratio')return 'Rat.divInt a b'
  if(kind==='topQ')return 'Rat.num q'
  if(kind==='denQ')return 'Rat.den q'
  return ops[kind]?.print('a','b','c')??parts[kind][5]
}

// Only traverse the reachable part of each submitted solution. A challenge
// shortcut may give two people completely different source trees. Traverse
// breadth first so shared subproofs occur once, at their nearest distance.
export function originIndex(root,library){
  const rows=[],seen=new Map(),basic=new Set()
  function add(entry,depth){
    const key=entry.level.id+'@'+entry.task.taskId
    if(!seen.has(key)){
      seen.set(key,rows.length)
      rows.push({entry,depth,uses:[],via:new Map(),inputs:[],rules:[],missing:[]})
    }
    return seen.get(key)
  }
  add(root,0)
  for(const row of rows){
    const {ir}=row.entry.check
    const used=new Set(ir.used)
    function link(source,label){
      if(!source){row.missing.push(label||'前置成果');return}
      const index=add(source,row.depth+1)
      if(!row.via.has(index)){
        row.uses.push(index)
        row.via.set(index,new Set())
      }
      row.via.get(index).add(label||source.level.name)
    }
    function read(g){
      if(!g.origins)row.inputs.push(g)
      else for(const origin of g.origins)link(findResult(library,origin),g.label)
    }
    for(const g of ir.given)if(used.has(g.id))read(g)
    for(const kind of ir.rules){
      if(ir.laws?.[kind])read(ir.laws[kind])
      else if(Object.hasOwn(primitives,kind)){
        basic.add(kind)
        row.rules.push(kind)
      }else link(library.parts.get(kind),parts[kind][0])
    }
  }
  return {rows,basic:[...basic]}
}
