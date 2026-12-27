import {readFileSync} from 'node:fs'
import {foundations} from './foundations.mjs'
import {arithmetic} from './arithmetic.mjs'
import {parts} from '../../dist/core/components.js'
import {installRules} from './rules.mjs'
import {ops} from '../../dist/core/workshop/operators.js'

// Lean-checked proof bank and executable design problems share one route.
// The bank remains replayable independently of chapter order and display names.
export function bank(){
  const read=file=>JSON.parse(readFileSync(new URL('../../dist/levels/'+file,import.meta.url)))
  return read('index.json').map(read)
}
const mandatory=new Set(('02-03 03-03 03-morgan 04-06 05-places 08-dne 09-member 09-meet 06-inj 09-relation 09-quot 07-option 07-and 07-or 07-twice 07-invariant '+
  's2-1-pred s2-1-zero s2-1-gap s2-2-count s2-2-mul s2-2-power s2-2-comm s2-2-add s2-2-addEq s2-2-mulEq s2-3-minimum s2-3-min s2-6-list s2-6-prefix s2-6-strong s2-6-half s2-6-fix s2-6-parity s2-6-shrink s2-6-min s2-6-sqrt').split(' '))
const replacements={'s2-6-list':'lab-inventory','s2-3-minimum':'lab-meet-order','s2-1-zero':'lab-successor','07-twice':'lab-switch-proof','s2-2-comm':'lab-swap'}
const dataTools=['app','bind','constant','identity','compose','flip','boolAnd','boolOr','choose','recur','iterate',
  'succ','predNat','one','addNat','mulNat','powNat',...Object.keys(ops).filter(k=>!ops[k].theorem)]
// Use catalog order so the tray doesn't give away the order of the wires.
const catalog=Object.keys(parts)
function shelf(task){
  if(task.components.canAdd===false)return []
  const used=new Set(task.referenceAnswer.nodes.map(n=>n.kind))
  for(const [a,b] of [['left','right'],['inl','inr']]){
    if(used.has(a)||used.has(b))used.add(a).add(b)
  }
  return [...catalog,...Object.keys(task.components.laws||{})].filter(k=>used.has(k))
}
function replaceText(target,changes,fields){
  for(const [key,value] of Object.entries(changes)){
    if(!fields.includes(key)||typeof value!=='string')throw Error('Invalid course text field '+key)
    target[key]=value
  }
}
function readLesson(step,byId){
  const id=typeof step==='string'?step:step.fromBank
  const level=structuredClone(id?byId.get(id):step)
  if(!level)throw Error('Missing '+id)
  if(!step.fromBank)return level
  replaceText(level.encyclopedia,step.encyclopedia,['formula','definition'])
  for(const [taskId,changes] of Object.entries(step.tasks)){
    const task=level.tasks.find(t=>t.taskId===taskId)
    if(!task)throw Error('Missing '+id+'/'+taskId)
    if(changes.example&&task.introFigure&&task.introFigure.caption===task.example)task.introFigure.caption=changes.example
    const {hints,...text}=changes
    if(hints){
      if(!Array.isArray(hints)||!hints.every(h=>typeof h==='string'&&h.trim()))throw Error('Invalid hints '+id)
      task.hints=hints
    }
    replaceText(task,text,['intro','objective','example','outro'])
  }
  return level
}
export function route(raw=bank()){
  const byId=new Map(raw.map(l=>[l.id,l]))
  const result=[],known=new Set()
  let last
  for(const [s,chapters] of [[1,foundations],[2,arithmetic]]){
    for(const [index,steps] of Object.entries(chapters)){
      // The two logic chapters draw on the same bank but have distinct map IDs.
      const id=Number(index),bankId=s===1&&id>=4?id-1:id
      const {series,chapter:source}=raw.find(l=>l.series.id===s&&l.chapter.id===bankId)
      const title=s===1&&id===3?'命题、蕴含与假设':s===1&&id===4?'合取、析取与复合推理':source.title
      const chapter={...source,id,title}
      for(const step of steps){
        const l=readLesson(step,byId)
        // Keep the producers. Their old follow-ups handed out every instance
        // of a truth table or a fully specialized congruence proof.
        if(['07-and','s2-2-mulEq'].includes(l.id))l.tasks=l.tasks.slice(0,1)
        if(l.id==='03-neg')l.tasks=l.tasks.slice(-1)
        if(l.id==='05-refl')l.tasks=l.tasks.slice(1)
        if(l.chapter&&(l.chapter.id!==bankId||l.series.id!==s))throw Error(l.id)
        Object.assign(l,{chapter,series})
        if(mandatory.has(l.id))l.tutorial??=l.encyclopedia.title
        l.phase??=l.tutorial?(l.tasks.some(t=>t.creates)?'build':'learn'):'practice'
        const required=new Set(last?[last]:[])
        for(const id of (l.requires||[]).map(id=>replacements[id]||id))if(!result.some(v=>v.id===id&&v.tutorial))required.add(id)
        l.requires=[...required]
        const toolkit=new Set(known)
        for(const t of l.tasks){
          const c=t.components
          c.unlock??=c.recommended
          if(l.id==='s2-1-unit')c.unlock.push('zero')
          for(const k of c.unlock)toolkit.add(k)
          if(t.workshop)c.only??=dataTools.filter(k=>toolkit.has(k))
          else if(t.behavior&&!c.only){
            c.dataOnly=true
            c.only=[...toolkit].filter(k=>!Object.hasOwn(ops,k)||['low','high','zero'].includes(k))
          }
          if(l.phase==='master')t.hints=[]
        }
        if(l.tutorial){
          last=l.id
          for(const k of toolkit)known.add(k)
          for(const t of l.tasks)if(t.creates)known.add(t.creates)
        }
        result.push(l)
      }
    }
  }
  // The general final theorem has the same interface as the square-root
  // lemma consumed by real analysis. Resolve the proof to the new producer.
  const end=result.at(-1)
  if(end.id==='lab-sqrt'){
    end.id='s2-6-sqrt'
    end.tasks[1].inputs.at(-1).term='q_s2_6_sqrt_1_0_0'
    last=end.id
  }
  for(const l of raw.filter(l=>l.series.id>=3)){
    const copy=structuredClone(l)
    // The archive still has theorem inputs. The playable route presents
    // these rules in the tray and keeps problem data on the board.
    if(l.id==='s5-7-split')copy.tasks[0].hints[0]='两段积分各有一个数值。关于可积性的已知条件里包含哪两份证据？'
    if(l.id==='s8-5-twist')copy.tasks[0].hints[0]='两条结论都含有 L 函数。哪条规则把 L 函数和级数联系起来？'
    if(l.id==='s9-4-audit')copy.tasks[1].intro='两份草稿现在都能当作推理元件使用。画布上的接线能得到结论，却依赖选择公理。打开「查看依赖」检查两份草稿，再从托盘中选取合适的元件替换。'
    copy.requires=[...new Set([last,...(l.requires||[]).map(id=>replacements[id]||id).filter(id=>byId.get(id)?.series.id>=3||!result.find(x=>x.id===id)?.tutorial)])]
    result.push(copy)
  }
  for(const level of result){
    installRules(level)
    for(const task of level.tasks)task.components.recommended=shelf(task)
  }
  return result
}
