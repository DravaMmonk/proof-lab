import {all,esc,formulaMarkup} from '../ui/dom.js'
import {readings,constructionReports} from '../ui/experiment.js'
import {terminalColumns} from './flow.js'
import {circuitFaces} from './faces.js'

export function showReadings(root,lesson,report,index){
  const active=index==null?null:readings(lesson,report)[index]?.current
  for(const stack of all('.reading-space',root)){
    const value=active?.get(stack.closest('.node').dataset.id)
    for(const item of stack.children)item.classList.toggle('card-reading',item.dataset.value===value)
  }
}

export function socketAnchor(button){
  const anchor=document.createElement('span')
  anchor.className=button.className+' port-anchor'
  anchor.dataset.socket=button.dataset.port
  anchor.style.cssText=button.style.cssText
  anchor.setAttribute('aria-hidden','true')
  button.replaceWith(anchor)
  return anchor
}

function reserveReadings(root,lesson,report){
  const samples=readings(lesson,report)
  if(!samples.length)return
  for(const card of all('.node',root)){
    const values=new Set(samples.map(s=>s.current.get(card.dataset.id)))
    values.delete(undefined)
    if(!values.size)continue
    const field=card.querySelector('.terminal-text,.readout')
    const stack=document.createElement('span')
    stack.className='reading-space'
    stack.innerHTML=[...values].map(v=>'<span data-value="'+esc(v)+'">'+formulaMarkup(v)+'</span>').join('')
    field.append(stack)
  }
  // Center the formula in the space shared with the hidden reading.
  const shifts=all('.reading-space',root).map(el=>[el.parentElement,el.offsetHeight/2])
  for(const [field,shift] of shifts)field.style.setProperty('--reading-shift',shift+'px')
}

// A saved circuit and the live editor must reserve the same space for
// example values. Keep preview IDs and controls out of the live document.
export function mountFaces(root,{lesson,board,task,report,checked},{hard,compact,preview}){
  const target=preview?document.createElement('template'):root
  function show(example,result){
    const model=circuitFaces(lesson,board,example,result,checked,hard)
    const {inputs,outputs}=terminalColumns(model.wiring.expected.ir)
    root.style.setProperty('--inputs',inputs)
    root.style.setProperty('--outputs',outputs)
    target.innerHTML=model.html
    if(preview){
      for(const button of all('button',target.content))socketAnchor(button)
      for(const node of all('.node',target.content)){
        node.removeAttribute('id')
        node.removeAttribute('tabindex')
      }
      root.replaceChildren(target.content)
    }
    if(lesson.hasCases&&!compact)reserveReadings(root,lesson,result||model.wiring.expected)
    return model
  }
  if(lesson.taskKind!=='construction'||lesson.cases.length===1)return show(task,report)
  const sizes=new Map()
  const reports=constructionReports(lesson,board,task,report)
  // Measure every example before painting, leaving the selected one mounted.
  let model
  for(const other of [...lesson.cases.filter(c=>c!==task),task]){
    model=show(other,reports.get(other))
    for(const el of root.children){
      const id=el.dataset.id,old=sizes.get(id),style=getComputedStyle(el)
      sizes.set(id,{
        w:Math.max(old?.w||0,Math.ceil(parseFloat(style.width))),
        h:Math.max(old?.h||0,Math.ceil(parseFloat(style.height)))
      })
    }
  }
  for(const el of root.children){
    const {w,h}=sizes.get(el.dataset.id)
    el.style.width=w+'px'
    el.style.minHeight=h+'px'
  }
  return model
}
