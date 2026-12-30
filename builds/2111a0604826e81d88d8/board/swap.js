import {component} from '../core/components.js'
import {localId} from '../core/proof-ir.js'

// Work on the pending edit. Keeping the gate ID preserves all outgoing
// wires (including fan-out), saved positions and any observation.
export function swapPart(board,lesson,task,id,kind){
  const node=board.nodes.find(n=>n.id===id)
  if(!node)return '请先选中要替换的元件。'
  if(node.kind===kind)return null
  if(!lesson.deletable&&lesson.start.nodes.some(n=>n.id===id))return '本关的预置元件不能替换。'
  const [name,,,inputs]=component(kind,task)
  const socket=i=>id+'.'+i
  const wired=component(node.kind,task)[3].map((_,i)=>i).filter(i=>board.links[socket(i)])
  if(wired.length>inputs.length){
    const capacity=inputs.length?'只有 '+inputs.length+' 个输入端口':'没有输入端口'
    return '已接入 '+wired.length+' 根线，「'+name+'」'+capacity+'，无法保留全部接线。'
  }
  if(node.kind==='bind'){
    const local=localId(id)
    if(Object.values(board.links).includes(local))return '这个元件的局部输入仍有接线，替换会断开这些线。'
    for(const positions of Object.values(board.pos))delete positions[local]
  }
  // Keep socket indices where possible. Move a wire left only if it or a
  // later wire would fall outside the new card, preserving their order.
  wired.forEach((index,i)=>{
    const last=inputs.length-(wired.length-i)
    if(index<=last)return
    board.links[socket(last)]=board.links[socket(index)]
    delete board.links[socket(index)]
  })
  node.kind=kind
  delete node.positions
  return null
}
