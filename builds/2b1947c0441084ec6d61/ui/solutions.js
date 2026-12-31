import {assessTask,starter} from '../core/proof.js'
import {savedSubmission} from '../course/library.js'
import {lessons,session,data} from '../course/session.js'
import {go} from '../board/board.js'
import {addSlot} from './slots.js'
import {circuitDiagram} from './circuit.js'
import {dialog} from './dialogs.js'
import {esc,textBtn} from './dom.js'

function entry(){
  if(!data.developer&&session.lesson.config.alternativeAnswer)
    return savedSubmission(data,lessons[session.at],session.lesson)
}

export function solutionButton(){
  const slot=entry()
  if(!slot)return ''
  return textBtn('other-solution',slot.other?'对照两条线路':'尝试另一种解法','branch')
}

export function otherSolution(){
  const slot=entry()
  if(!slot)return
  if(slot.other){
    const both=[slot,slot.other].map(({name,board},i)=>{
      const report=assessTask(board,session.lesson)
      return '<div><h3>'+(i?'另一条':'当前提交')+' · '+esc(name)+'</h3>'+circuitDiagram(report)+'</div>'
    }).join('')
    dialog('两条路，同一个目标','<div class="paired-circuits">'+both+'</div>'+
      '<p class="sub">两份接线都通过了检验。后面的题目沿用当前提交的那一份。</p>','paired-solutions')
    return
  }
  const {group}=session
  const draft=group.saves.findIndex(s=>s.exploring&&!s.reference)
  if(draft>=0){
    group.index=draft
    go(session.at)
    return
  }
  let n=1
  while(group.saves.some(s=>s.name==='另解 '+n))n++
  const board=starter(session.lesson)
  addSlot('另解 '+n,board,true)
}
