import {assessTask,validate} from '../core/proof.js'

// Intern reachable expressions in goal and pin order. Renumbering, moving or
// duplicating a gate leaves the expression unchanged. Bound variables refer
// to the enclosing binder, independent of its saved node ID.
export function solutionShape(board){
  const nodes=new Map(board.nodes.map(n=>[n.id,n]))
  const pins=new Map(),goals=[]
  for(const [pin,source] of Object.entries(board.links)){
    const [id,i]=pin.split('.')
    if(id[0]==='t')goals[Number(id.slice(1))]=source
    else{
      if(!pins.has(id))pins.set(id,[])
      pins.get(id)[i]=source
    }
  }
  const names=new Map(),seen=new Map(),terms=new Map()
  function read(id){
    if(!id||id[0]==='s')return id
    if(id[0]==='l')return 'l'+names.get('p'+id.slice(1))
    if(seen.has(id))return seen.get(id)
    const {kind,positions=[]}=nodes.get(id)
    if(kind==='bind')names.set(id,names.size)
    const args=(pins.get(id)||[]).map(read)
    const term=JSON.stringify([kind,[...positions].sort(),args])
    if(!terms.has(term))terms.set(term,terms.size)
    seen.set(id,terms.get(term))
    return terms.get(term)
  }
  return JSON.stringify([goals.map(read),[...terms.keys()]])
}

// A second route is a memento only. Only the active submission supplies
// results to later boards. Recheck both before displaying a restored pair.
export function keepOtherSolution(task,entry,previous){
  if(!task.config.alternativeAnswer||!entry||!previous||previous.reference||!validate(entry.board,task))return
  const current=solutionShape(entry.board)
  for(const slot of [previous,previous.other]){
    if(!slot||slot.reference||!validate(slot.board,task)||!assessTask(slot.board,task).pass)continue
    if(solutionShape(slot.board)===current)continue
    entry.other={name:slot.name,board:slot.board}
    return
  }
}
