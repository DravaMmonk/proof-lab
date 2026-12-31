import {readFileSync} from 'node:fs'
import {foundations} from './foundations.mjs'
import {arithmetic} from './arithmetic.mjs'
import {parts} from '../../dist/core/components.js'
import {curriculum} from './curriculum.mjs'
import {pace,prepareBoard} from './pacing.mjs'
import {resultName,citedResults} from '../../dist/course/lessons.js'
import {installRules} from './rules.mjs'
import {ops} from '../../dist/core/workshop/operators.js'
import {placeTasks} from '../proof-world-layout.mjs'

// Lean-checked proof bank and executable design problems share one route.
// The bank remains replayable independently of chapter order and display names.
export function bank(){
  const read=file=>JSON.parse(readFileSync(new URL('../../dist/levels/'+file,import.meta.url)))
  return read('index.json').map(read)
}
const dataTools=['app','bind','constant','identity','compose','flip','boolAnd','boolOr','choose','recur','iterate',
  'succ','predNat','one','addNat','mulNat','powNat',...Object.keys(ops).filter(k=>!ops[k].theorem)]
// Use catalog order so the tray doesn't give away the order of the wires.
const catalog=Object.keys(parts)
function shelf(task){
  if(task.components.canAdd===false)return []
  // An authored toolkit includes alternatives that the reference never uses.
  if(task.components.only&&!task.components.dataOnly)return [...task.components.only]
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
function assemble(raw){
  const byId=new Map(raw.map(l=>[l.id,l]))
  const result=[]
  for(const [s,chapters] of [[1,foundations],[2,arithmetic]]){
    for(const [index,steps] of Object.entries(chapters)){
      // Two authoring groups draw on the same logic chapter in the bank.
      const id=Number(index),bankId=s===1&&id>=4?id-1:id
      const {series,chapter:source}=raw.find(l=>l.series.id===s&&l.chapter.id===bankId)
      const chapter={...source,id}
      for(const step of steps){
        const l=readLesson(step,byId)
        // Keep the producers. Their old follow-ups handed out every instance
        // of a truth table or a fully specialized congruence proof.
        if(['07-and','s2-2-mulEq'].includes(l.id))l.tasks=l.tasks.slice(0,1)
        if(l.id==='03-neg')l.tasks=l.tasks.slice(-1)
        if(l.id==='05-refl')l.tasks=l.tasks.slice(1)
        if(l.chapter&&(l.chapter.id!==bankId||l.series.id!==s))throw Error(l.id)
        Object.assign(l,{chapter,series})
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
  }
  for(const l of raw.filter(l=>l.series.id>=3)){
    const copy=structuredClone(l)
    // The archive still has theorem inputs. The playable route presents
    // these rules in the tray and keeps problem data on the board.
    if(l.id==='s5-7-split')copy.tasks[0].hints[0]='两段积分各有一个数值。关于可积性的已知条件里包含哪两份证据？'
    if(l.id==='s8-5-twist')copy.tasks[0].hints[0]='两条结论都含有 L 函数。哪条规则把 L 函数和级数联系起来？'
    if(l.id==='s9-4-audit')copy.tasks[1].intro='两份草稿现在都能当作推理元件使用。画布上的接线能得到结论，却依赖选择公理。打开「查看依赖」检查两份草稿，再从托盘中选取合适的元件替换。'
    result.push(copy)
  }
  return result
}

// A shortcut in an alternative solution never makes its producer compulsory.
// The reference solution, initial board and cited proofs must work on their own.
function prerequisites(level,concepts,providers,results){
  const needed=new Set(concepts)
  function require(source){
    if(source&&source!==level.id)needed.add(source)
  }
  for(const task of level.tasks){
    for(const board of [task.initialBoard,task.referenceAnswer]){
      for(const {kind} of board.nodes)require(providers.get(kind.replace(/^bind\d+$/,'bind')))
    }
    const cases=[task,...task.additionalCases||[]]
    const inputs=cases.flatMap(c=>c.inputs).concat(Object.values(task.components.laws||{}))
    for(const input of inputs){
      if(input.role!=='constant'&&!input.constant)continue
      for(const name of citedResults(input.term))require(results.get(name))
    }
    for(const kind of [...task.components.unlock,task.creates,...task.consequences||[]])if(kind)providers.set(kind,level.id)
    cases.forEach((c,i)=>c.outputs.forEach((_,j)=>results.set(resultName(level.id,task.taskId,i,j),level.id)))
  }
  return [...needed]
}

// Reduce each graph separately. A practice stop can shorten a route on
// the map without becoming a new premise of an already checked proof.
function direct(id,parents,ancestors){
  const inherited=new Set()
  for(const parent of parents){
    if(!ancestors.has(parent))throw Error('Missing prerequisite '+parent+' for '+id)
    for(const prior of ancestors.get(parent))inherited.add(prior)
  }
  ancestors.set(id,new Set([...inherited,...parents]))
  return parents.filter(p=>!inherited.has(p))
}

export function curriculumRoute(raw=bank()){
  const all=assemble(raw)
  const remaining=new Map(all.map(l=>[l.id,l]))
  const result=[],main=new Set(),known=new Set(),providers=new Map(),results=new Map()
  const knowledge=new Map(),routes=new Map()
  // The map numbers chapters within each series independently of the bank.
  let series,chapterId
  for(const {title,steps} of curriculum){
    const first=remaining.get(steps[0].id)
    if(!first)throw Error('Missing chapter start '+steps[0].id)
    const source=first.chapter
    if(series!==first.series.id){
      series=first.series.id
      chapterId=0
    }
    const chapter={id:++chapterId,title:title??source.title}
    for(const {id,topic,applies,requires,phase,after} of steps){
      const l=remaining.get(id)
      if(!l||l.series.id!==series||l.chapter.id!==source.id)throw Error('Invalid course position '+id)
      l.chapter=chapter
      remaining.delete(id)
      pace(l)
      if(topic){
        l.tutorial=topic
        if(phase)l.phase=phase
        main.add(id)
      }else{
        if(!applies.length||applies.some(k=>!main.has(k)))throw Error('Missing prior concept for '+id)
        delete l.tutorial
        l.applies=applies
      }
      if(l.series.id<=2||topic)l.phase??=topic?(l.tasks.some(t=>t.creates)?'build':'learn'):'practice'
      for(const task of l.tasks){
        // The opening chapter asks for exactly the wiring on the page.
        // Keep the historical variants in the independent reference bank.
        if(series===1&&chapter.id===1){
          task.presentation.showCases=false
          delete task.additionalCases
        }
        // Some archived diagrams use the original chapter title as their caption.
        for(const item of task.introFigure?.items||[]){
          if(item.description===source.title)item.description=chapter.title
        }
        const c=task.components
        c.unlock??=c.recommended
        if(id==='s2-1-unit')c.unlock.push('zero')
        for(const k of c.unlock)known.add(k)
        // Only the catalogue filter is set here. Optional tools still need a
        // checked submission and are added by playableTask when earned.
        if(id==='lab-again-twice')c.canAdd=c.canDelete=false
        if(task.workshop&&!c.only){
          c.dataOnly=true
          c.only=dataTools.filter(k=>known.has(k))
        }else if(task.behavior&&!c.only){
          c.dataOnly=true
          c.only=[...known].filter(k=>!Object.hasOwn(ops,k)||['low','high','zero'].includes(k))
        }
        if(l.phase==='master')task.hints=[]
      }
      installRules(l)
      for(const task of l.tasks){
        prepareBoard(l.id,task)
        task.components.recommended=shelf(task)
        if(task.creates)known.add(task.creates)
      }
      const parents=direct(id,prerequisites(l,topic?requires:applies,providers,results),knowledge)
      if(after)l.after=after
      const entrances=after&&!parents.includes(after)?[...parents,after]:parents
      l.requires=direct(id,entrances,routes)
      if(l.requires.length!==parents.length||parents.some(p=>!l.requires.includes(p)))l.proofRequires=parents
      result.push(l)
    }
  }
  if(remaining.size||result.length!==all.length)throw Error('Unplanned levels '+[...remaining.keys()].join(', '))
  return result
}

export function route(raw){
  const levels=curriculumRoute(raw)
  placeTasks(levels)
  return levels
}
