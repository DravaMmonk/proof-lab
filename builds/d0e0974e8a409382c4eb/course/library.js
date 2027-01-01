import {assessTask,validate,choiceSource} from '../core/proof.js'
import {program} from '../core/creations.js'
import {parts,derived} from '../core/components.js'
import {playableTask} from './lessons.js'
import {recordTask,taskKey,solved} from './progress.js'
import {keepOtherSolution} from './solutions.js'
import {resultInputs} from './result-inputs.js'

// Rebuild from submitted boards in course order. A completion flag or an
// unlocked chapter cannot stand in for an implementation.
const keyOf=({level,task})=>level+'@'+task
export const findResult=(library,origin)=>library.results.get(keyOf(origin))
export function usesPreview(ir,library){
  return ir.rules.some(k=>library.parts.get(k)?.reference||ir.laws?.[k]?.reference)||
    ir.given.some(g=>ir.used.includes(g.id)&&g.origins?.some(o=>findResult(library,o)?.reference))
}

// Add numeric practice cases to the player's circuit without renumbering
// the archived Lean declarations, or changing the source of a saved part.
function practiceCases({id,taskId,taskKind,cases}){
  if(taskKind!=='construction')return cases
  const {behavior}=cases[0],pack=behavior==='pack',power=id==='s2-2-machine'
  const single={apply:[1,1],chain:[0,2],passConst:[1,0],passBoth:[0,5]}[behavior]
  if(!single&&!pack&&!power&&behavior!=='partial'&&behavior!=='one'&&id!=='s2-1-stride')return cases
  const template=pack?cases.find(c=>c.given[0].type==='Nat'):cases.find(c=>c.sample)
  if(!template)return cases
  const key=c=>c.given.map(g=>g.term).join(',')
  const seen=new Set(cases.map(key)),result=cases.slice()
  for(let i=0;result.length<20&&i<25;i++){
    const given=template.given.map(g=>({...g}))
    const c={...template,given}
    if(pack){
      given[0].term=String(i)
      c.goalTerms=['Option.some '+i]
    }else if(single){
      const [index,increment]=single
      given[index].term=String(i)
      c.sample={label:'x = '+i,expected:[i+increment]}
    }else if(behavior==='partial'){
      const a=i%5,n=Math.floor(i/5)
      given[1].term=String(n)
      given[2].term=String(a)
      c.sample={label:'a = '+a+'，n = '+n,argument:2,expected:[Math.max(0,a-n),Math.max(0,a-2)]}
    }else if(power){
      const a=i%5,n=Math.floor(i/5)
      given[0].term=String(a)
      given[1].term=String(n)
      c.sample={label:'a = '+a+'，n = '+n,expected:[a**n+1]}
    }else{
      given.at(-1).term=String(i)
      const value=behavior==='one'?1:taskId==='back'?Math.max(0,i-1):2*i+1
      c.sample={label:'n = '+i,expected:[value]}
    }
    if(seen.has(key(c)))continue
    seen.add(key(c))
    result.push(c)
  }
  return result
}

export function withLibrary(task,state,library){
  const current=playableTask(task,state.done,library.parts)
  const blocked={},classical=[],programs={}
  const constructive=task.config.components.disabled?.includes('em')
  const forbidden='本关禁用排中律，不能间接引用。'
  // A restricted tray may omit a part used inside another earned definition.
  for(const [kind,entry] of library.parts)if(entry.program)programs[kind]=entry.program
  for(const kind of current.tools){
    if(!derived.includes(kind))continue
    const entry=library.parts.get(kind)
    if(!entry)blocked[kind]='请先完成「'+parts[kind][0]+'」的来源任务。'
    else if(entry.classical&&constructive)blocked[kind]=forbidden
    else if(entry.classical)classical.push(kind)
  }
  const cases=practiceCases(current).map(c=>{
    function resolve(g){
      if(!g.origins)return g
      const dependencies=g.origins.map(o=>findResult(library,o))
      if(dependencies.some(e=>!e))return {...g,blocked:'请先完成「'+(g.label||'前置成果')+'」的来源任务。'}
      const classical=dependencies.some(e=>e.classical)
      if(classical&&constructive)return {...g,blocked:forbidden}
      const value={...g,classical,reference:dependencies.some(e=>e.reference)}
      if(g.sampleResult){
        const origin=g.origins[0]
        const result=dependencies[0].check.examples[origin.case][origin.goal]
        if(result.term!==g.term||result.type!==g.type)return {...value,blocked:'前置案例的输出已变化，请重新检验。'}
        value.term=result.term
        value.type=result.type
      }
      return value
    }
    const given=c.given.map(resolve)
    const laws=c.laws&&Object.fromEntries(Object.entries(c.laws).map(([k,g])=>{
      const law=resolve(g)
      if(law.blocked)blocked[k]=law.blocked
      if(law.classical||law.axioms?.includes('Classical.choice'))classical.push(k)
      return [k,law]
    }))
    return {...c,given,...(laws?{laws}:{}),blocked,classical,...(c.behavior||c.workshop?{programs}:{})}
  })
  return {...current,cases,blocked}
}

export function savedSubmission(state,level,task){
  if(!solved(state,level,task)||task.config.assessment==='subgoals')return
  const slot=state.notebook?.[taskKey(level,task)]
  if(slot&&!slot.reference&&validate(slot.board,task))return slot
}

export function personalSolution(state,level,task){
  const slot=savedSubmission(state,level,task)
  if(!slot)return
  const check=assessTask(slot.board,task,task.cases[task.creationCase??0])
  if(check.pass)return {slot,check}
}

// Old observation cards just returned their input. Splice it into every
// consumer, including fan-out and chains, without changing player card IDs.
function removeProbes(board){
  if(!Array.isArray(board?.nodes)||!board.links)return
  const probes=new Set(board.nodes.filter(n=>n?.kind==='testWire').map(n=>n.id))
  if(!probes.size)return
  const {links}=board
  for(const [socket,source] of Object.entries(links)){
    if(!probes.has(source))continue
    let id=source
    for(let i=0;probes.has(id)&&i<probes.size;i++)id=links[id+'.0']
    if(id&&!probes.has(id))links[socket]=id
    else delete links[socket]
  }
  for(const id of probes){
    delete links[id+'.0']
    for(const layout of Object.values(board.pos||{}))if(layout)delete layout[id]
  }
  board.nodes=board.nodes.filter(n=>!probes.has(n?.id))
}
function upgradeLogicBoards(state){
  for(const slot of Object.values(state.notebook))removeProbes(slot?.board)
  for(const set of Object.values(state.sets||{})){
    if(Array.isArray(set?.saves))for(const slot of set.saves)removeProbes(slot?.board)
  }
  // The original second promise exercise is now the first door exercise.
  const oldDoor='lab-claims@2',door='lab-access'
  for(const slots of [state.sets,state.notebook]){
    if(slots?.[oldDoor]&&!slots[door]){
      slots[door]=slots[oldDoor]
      delete slots[oldDoor]
    }
  }
  if(state.taskAt['lab-claims']==='2'){
    if(state.at==='lab-claims')state.at=door
    state.taskAt['lab-claims']='1'
    state.taskAt[door]??='1'
  }
}

// One replay on profile load. A completed chapter or a saved cursor cannot
// waive an exercise. A missing producer reopens its task and dependent route.
// Drafts and submitted circuits stay intact so a repaired chain can be replayed.
export function resumeCourse(state,lessons){
  state.taskAt??={}
  state.notebook??={}
  state.taskDone??=[]
  if(lessons.some(l=>l.id==='lab-access'))upgradeLogicBoards(state)
  // A split task keeps its old notebook/draft key. Move only the cursor.
  for(const level of lessons)for(const task of level.tasks){
    const inputs=task.config.inputs
    if(inputs?.some(g=>g.priorRule)){
      const key=taskKey(level,task),entry=state.notebook[key]
      for(const slot of [entry,entry?.other,...state.sets?.[key]?.saves||[]])
        if(slot?.board)slot.board=resultInputs(slot.board,inputs)
    }
    const previous=task.config.formerLevel
    if(!previous?.includes('@'))continue
    const [id,step]=previous.split('@')
    if(state.taskAt[id]!==step)continue
    if(state.at===id){
      state.at=level.id
      state.taskAt[level.id]=task.taskId
    }else state.taskAt[level.id]??=task.taskId
    delete state.taskAt[id]
  }
  if(state.developer){
    const passed=new Set(state.done)
    state.done=lessons.flatMap((l,i)=>passed.has(l.id)?[i]:[])
    return
  }
  replayJournal(state,lessons)
}

function replayJournal(state,lessons){
  state.taskAt??={}
  state.waived=[]
  state.retained=[]
  state.previousWorkshops=[]
  state.open=false
  state.grants=[]
  const journal=new Set([...state.taskDone,...Object.keys(state.notebook)])
  state.taskDone=[]
  state.done=[]
  buildLibrary(lessons,state,lessons.length-1,journal)
}

// Changing a valid choice (e.g. which interior point to return) can
// invalidate a later solution that used a stronger, incidental property.
// Replay on replacement or repair, without touching any saved circuits.
export function submitSolution(state,lessons,index,task,board,name){
  const level=lessons[index]
  const key=taskKey(level,task)
  const replacing=state.notebook?.[key]
  const repair=replacing&&!solved(state,level,task)
  recordTask(state,level,index,task,board,name)
  if(state.developer)return []
  if(replacing&&name&&!repair)keepOtherSolution(task,state.notebook[key],replacing)
  // A new prerequisite can sit before a whole sequence of existing submissions.
  // Once it is complete, check those boards again before choosing the next task.
  if(!replacing){
    // A task moved to the front can temporarily hide a valid later answer.
    const waiting=level.tasks.some(t=>!solved(state,level,t)&&state.notebook?.[taskKey(level,t)])
    if(!waiting&&(!state.done.includes(index)||!lessons.some((l,i)=>l.proofRequires.includes(index)&&
      !state.done.includes(i)&&state.notebook?.[taskKey(l,l.tasks[0])])))return []
  }else if(!repair&&!task.products.length&&!task.citedBy)return []
  const before=state.done
  replayJournal(state,lessons)
  return before.filter(i=>!state.done.includes(i))
}

export function buildLibrary(lessons,state,limit=lessons.length-1,journal){
  const library={parts:new Map(),results:new Map()}
  for(let index=0;index<=limit;index++){
    const level=lessons[index]
    if(journal&&level.proofRequires.some(i=>!state.done.includes(i)))continue
    for(const base of level.tasks){
      const {products}=base
      if(journal){
        const key=taskKey(level,base)
        if(!journal.has(key))break
        state.taskDone.push(key)
        if(base.config.assessment==='subgoals')continue
      }else{
        if(!products.length&&!base.citedBy)continue
        if(!state.developer&&!solved(state,level,base))continue
      }
      const task=withLibrary(base,state,library)
      let solution=personalSolution(state,level,task)
      if(!solution&&state.developer){
        const board=base.config.referenceAnswer
        const check=assessTask(board,task,task.cases[task.creationCase??0])
        if(check.pass)solution={check,reference:true}
      }
      if(journal&&!solution){
        state.taskDone.pop()
        state.taskAt[level.id]=base.taskId
        break
      }
      if(journal&&solution?.slot?.other){
        const {slot}=solution,other=slot.other
        delete slot.other
        keepOtherSolution(task,slot,other)
      }
      if(!solution||!products.length&&!base.citedBy)continue
      const {ir}=solution.check
      const reference=!!solution.reference||usesPreview(ir,library)
      const entry={...solution,index,level,task:base,reference,classical:!!choiceSource(ir)}
      library.results.set(keyOf({level:level.id,task:base.taskId}),entry)
      if(!products.length)continue
      if(!state.done.includes(index)&&solution.slot&&state.previousWorkshops?.includes(level.id))entry.retained=true
      if(!journal&&!state.developer&&!state.done.includes(index)&&!entry.retained)continue
      if(base.config.creates&&base.taskKind!=='proof')entry.program=program(ir)
      for(const kind of products){
        if(kind===base.config.creates)library.parts.set(kind,entry)
        else{
          const {program:unused,...proof}=entry
          library.parts.set(kind,{...proof,consequence:true})
        }
      }
    }
    if(journal){
      if(level.tasks.every(t=>solved(state,level,t)))state.done.push(index)
      else for(const kind of level.rewards)library.parts.delete(kind)
    }
  }
  return library
}
