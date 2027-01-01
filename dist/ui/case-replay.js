import {session,hardMode} from '../course/session.js'
import {workspace} from '../board/workspace.js'
import {$,esc,code} from './dom.js'
import {dialog} from './dialogs.js'
import {caseRows,conditionPanel} from './case-picker.js'
import {exampleOutput} from '../board/conditions.js'
import {caseObservation} from './experiment.js'

export function caseDetail(labels){
  stopReplay()
  const {lesson,task,caseIndex,report,checked}=session
  const {current,frames}=caseObservation(session)
  const passed=checked&&report.pass,hard=hardMode()
  const rows=caseRows(lesson,task,report,passed,hard)
  const note=!hard&&!passed&&exampleOutput(task)?
    '<p>旗帜标出一组符合条件的示例。你的线路只要满足全部条件就能通过。</p>':''
  const name=id=>{
    const letter=workspace.watched.get(id)
    return (letter?letter+' · ':'')+(labels.get(id)??id)
  }
  const row=(label,value)=>'<div><dt>'+esc(label)+'</dt><dd>'+code(value)+'</dd></div>'
  const sample=rows.map(r=>row(r.name,r.values[caseIndex])).join('')
  const outputs=report.ir.goals.map(({id})=>row('实际'+name(id),current.get(id)??'—')).join('')
  const readings=Array.from(current,([id,value])=>row(name(id),value)).join('')
  const steps=frames.map(({phase,text,values})=>{
    const detail=values.map(([id,value])=>esc(name(id))+' = '+code(value)).join('，')
    return '<li>'+(phase?'<b>'+phase+' '+code(text)+'</b>':'')+(detail?'<div>'+detail+'</div>':'')+'</li>'
  }).join('')
  dialog('案例详情','<dl>'+sample+outputs+'</dl>'+note+conditionPanel(task,hard,passed)+'<h3>计算过程</h3><ol>'+steps+
    '</ol><h3>全部读数</h3><dl>'+readings+'</dl>','reading case-detail'+(workspace.phone?' bottom-sheet':''))
}

// Paint over the existing readout without measuring cards or changing the circuit.
let replay=null
function clearFrame(){
  for(const card of replay.cards){
    card.classList.remove('case-lit')
    card.querySelector('.card-reading[data-step]')?.removeAttribute('data-step')
  }
  replay.cards.clear()
}
export function stopReplay(){
  if(!replay)return
  clearTimeout(replay.timer)
  clearFrame()
  replay.bubble.remove()
  $('pieces').classList.remove('case-playing')
  replay.button.setAttribute('aria-pressed','false')
  replay=null
}
export function toggleReplay(button){
  if(replay)return stopReplay()
  const {frames}=caseObservation(session)
  const bubble=document.createElement('div')
  bubble.className='case-bubble'
  bubble.setAttribute('aria-hidden','true')
  $('selection').prepend(bubble)
  $('pieces').classList.add('case-playing')
  button.setAttribute('aria-pressed','true')
  replay={button,bubble,cards:new Set()}
  let i=0
  function next(){
    if(i===frames.length)return stopReplay()
    clearFrame()
    const {text,values,phase,focus}=frames[i++]
    const offset=text.lastIndexOf(focus)
    const mark=document.createElement('strong')
    mark.textContent=focus
    bubble.replaceChildren(text.slice(0,offset),mark,text.slice(offset+focus.length))
    bubble.dataset.phase=phase
    for(const [id,value] of values){
      const card=$('node-'+id)
      if(!card)continue
      replay.cards.add(card)
      card.classList.add('case-lit')
      const reading=card.querySelector('.card-reading')
      if(reading)reading.dataset.step=value
    }
    replay.timer=setTimeout(next,phase?900:Math.max(180,Math.min(680,12000/frames.length)))
  }
  next()
}
