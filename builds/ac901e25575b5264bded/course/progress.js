import {starred} from './advanced.js'
import {validate,assess} from '../core/proof.js'
import {restoreJointGoals} from './merged-boards.js'
import {resultInputs} from './result-inputs.js'

// Keep the original key for boards, notebook entries and completed tasks.
export const taskKey=(level,task)=>task.config?.formerLevel??(task.taskId==='1'?level.id:level.id+'@'+task.taskId)

// A chapter can absorb a whole level, or split several of its tasks into
// distinct levels. Match the original cursor once, before changing any ID.
export function restoreCursor(state,lessons){
  const at=state.at,selected=state.taskAt[at]??'1'
  if(at==='s2-1-stride')state.at='lab-timer'
  for(const level of lessons)for(const task of level.tasks){
    const previous=task.config.formerLevel
    if(!previous)continue
    const [id,step='1']=previous.split('@')
    if(at===previous&&previous.includes('@')||at===id&&selected===step){
      state.at=level.id
      state.taskAt[level.id]=task.taskId
    }else if(state.taskAt[id]===step)state.taskAt[level.id]??=task.taskId
    if(id!==level.id&&state.taskAt[id]===step)delete state.taskAt[id]
  }
}

export function restoreLevelIds(state,lessons){
  state.taskDone??=[...state.done]
  state.taskAt??={}
  restoreJointGoals(state,lessons)
  restoreCursor(state,lessons)
  if(state.at==='09-chain')state.at='09-final'
  if(state.at==='s2-1-recur')state.at='s2-1-all'
  const done=new Set(state.done)
  for(const level of lessons)for(const task of level.tasks){
    const previous=task.config.formerLevel
    if(!previous)continue
    if(state.grants.includes(previous)&&!state.grants.includes(level.id))state.grants.push(level.id)
    if(done.has(level.id)&&!state.taskDone.includes(previous)&&state.taskAt[level.id]==null)
      state.taskAt[level.id]=task.taskId
  }
  // Old routes can have evidence of a later milestone but no entry for its new prerequisite.
  const known=new Set([...done,...state.taskDone])
  if(!state.developer&&state.at)known.add(state.at)
  const waived=new Set()
  // Preserve routes that already crossed a new workshop, without awarding its parts.
  const added=new Set(['07-and','07-or','07-twice','07-toggle','s2-1-unit','s2-1-pred','s2-1-stride',
    's2-2-mul','s2-2-power','s2-2-machine','s2-3-minimum','s2-6-prefix'])
  for(const l of lessons)if(!added.has(l.id)&&known.has(l.id))
    for(const i of l.proofAncestors)if(added.has(lessons[i].id)&&!done.has(lessons[i].id))waived.add(lessons[i].id)
  for(const [later,earlier] of [
    ['07-bool','07-fare'],['07-select','07-fare'],['08-dne','08-conflict'],['08-dne','08-branch'],
    ['08-em','08-conflict'],['08-em','08-branch'],
    ['08-refute','08-em'],['01-02','01-letters'],['05-subst','05-refl'],
    ['s2-6-strong','s2-6-list'],['s2-3-order','s2-3-move'],
    // The instance checker used to be introduced on three independent paths.
    ['s4-1-inverse','s3-1-witness'],['s5-1-completion','s3-1-witness']
  ])if(known.has(later)&&!done.has(earlier))waived.add(earlier)
  state.waived=[...waived]
  state.done=lessons.flatMap((l,i)=>done.has(l.id)?[i]:[])
}
export const solved=(state,level,task)=>state.taskDone.includes(taskKey(level,task))
export function resumeTasks(state,lessons){
  // Earlier saves completed only the original task. Preserve access to later levels.
  state.taskDone??=state.done.map(i=>lessons[i].id)
  state.taskAt??={}
  const legacy=!state.notebook
  for(const level of lessons)for(const t of level.tasks){
    const key=taskKey(level,t)
    if(!solved(state,level,t)||state.notebook?.[key])continue
    const group=state.sets?.[key],slots=group?.saves||[]
    const proof=state.proofs?.[key]
    const example=slots.some(s=>s.reference&&(!proof||JSON.stringify(s.board)===JSON.stringify(proof)))
    if(example)continue
    // Older profiles had no journal. Freeze the passed board once, never a later draft.
    const slot=legacy&&slots[group?.index]
    const board=proof||slot?.board
    if(board){
      state.notebook??={}
      state.notebook[key]={name:slot?.name||'原通关线路',board:migrateCircuit(board,t)}
    }
  }
  state.notebook??={}
  delete state.proofs
  // A previously completed full proof already discharged the new preparatory exercise.
  for(const i of state.done){
    const level=lessons[i]
    if(!level.tasks.some(t=>!t.config.preparation&&t.config.assessment!=='subgoals'&&solved(state,level,t)))continue
    for(const task of level.tasks){
      if(!task.config.preparation&&task.config.assessment!=='subgoals')break
      if(solved(state,level,task))continue
      state.taskDone.push(taskKey(level,task))
      if(!task.config.preparation)state.taskAt[level.id]=task.taskId
    }
  }
  const retained=new Set(state.retained||[])
  // A route waiver alone never earns a component. Keep an independent
  // record of workshops completed before a follow-up was added.
  const workshops=new Set(state.previousWorkshops||[])
  state.done=state.done.filter(i=>{
    const l=lessons[i]
    const first=l.tasks.find(t=>!solved(state,l,t))
    if(!first)return true
    // Reopen a previously cleared level at its first new exercise. This
    // only runs during migration, so later task selections still stick.
    state.taskAt[l.id]=first.taskId
    if(l.rewards.length&&l.tasks.filter(t=>t.products.length).every(t=>solved(state,l,t)))workshops.add(l.id)
    retained.add(l.id)
    if(lessons[i+1])retained.add(lessons[i+1].id)
    return false
  })
  state.retained=[...retained]
  state.previousWorkshops=[...workshops]
  // Earlier completions still satisfy prerequisites without credit for the new tasks.
  const previousPasses=[
    ['01-03'],['01-04','02-04'],['02-nested','02-fixed-id'],['02-05'],['07-option'],
    ['08-em','08-refute'],['07-fare','07-bool'],
    // Later tasks still cite the original proof, now followed by extra practice.
    ['s2-2-add'],['s2-6-half'],['s8-6-dual']
  ]
  for(const id of workshops)previousPasses.push([id])
  for(const [level,...rest] of previousPasses){
    if(!retained.has(level)||![level,...rest].every(key=>state.taskDone.includes(key)))continue
    state.waived??=[]
    if(!state.waived.includes(level))state.waived.push(level)
  }
}
export function recordTask(state,level,index,task,board,personalName){
  const key=taskKey(level,task)
  state.taskDone??=[]
  if(board&&personalName&&task.config.assessment!=='subgoals'){
    state.notebook??={}
    const pinned=state.notebook[key]?.pinned
    state.notebook[key]={name:personalName,board:structuredClone({...board,pos:{}}),...(pinned?{pinned}:{})}
  }
  if(!state.taskDone.includes(key))state.taskDone.push(key)
  if(!state.done.includes(index)&&level.tasks.every(t=>solved(state,level,t)))state.done.push(index)
}
export const hasGrant=(state,level)=>state.developer&&(state.open||state.grants.includes(level.id))
export function missingPrerequisite(state,lessons,i){
  const l=lessons[i]
  if(hasGrant(state,l))return
  // Only these optional detours originally preceded the second task of their prerequisite.
  const early=l.id==='06-embed'?'06-inj':l.id==='s2-2-mulEq'?'s2-2-product':null
  const missing=j=>!state.done.includes(j)&&!state.waived?.includes(lessons[j].id)&&
    !(lessons[j].id===early&&state.retained?.includes(early)&&state.taskDone.includes(early))
  // Course travel has exactly one door. Reordering an exercise must
  // neither open a shortcut to a distant chapter nor trap a checked board.
  const first=taskKey(l,l.tasks[0])
  const checked=state.taskDone?.includes(first)&&state.notebook?.[first]
  if(!checked){
    const stop=l.requires.find(missing)
    if(stop!==undefined)return stop
  }
  // Replayed journals can have gaps. A retained path never awards a
  // missing definition. The player can return to its producing exercise.
  return l.proofAncestors.find(missing)
}
export function canEnter(state,lessons,i){
  return !!lessons[i]&&missingPrerequisite(state,lessons,i)===undefined
}
export function nextTutorial(state,lessons,after=-1){
  return lessons.findIndex((l,i)=>i>after&&!l.optional&&!state.done.includes(i)&&canEnter(state,lessons,i))
}
export function tutorialProgress(state,lessons){
  const total=lessons.filter(l=>!l.optional).length
  const done=state.done.filter(i=>lessons[i]&&!lessons[i].optional).length
  return {done,total}
}
// Completion is recorded once, after every task in the level has passed.
export function routeProgress(state,lessons,start=0,count=lessons.length-start){
  const passed=new Set(state.done)
  const main={done:0,total:0},side={done:0,total:0},stars={done:0,total:0}
  for(let i=start;i<start+count;i++){
    const level=lessons[i],route=level.optional?side:main
    route.total++
    if(passed.has(i))route.done++
    if(starred(level)){
      stars.total++
      if(passed.has(i))stars.done++
    }
  }
  return {main,side,stars}
}
// The directory is a suggested itinerary. Exploration follows the spatial
// paths and available prerequisites instead of imposing a chapter order.
export function nextUnfinished(state,lessons,after=-1){
  const next=lessons.findIndex((l,i)=>i>after&&!state.done.includes(i)&&canEnter(state,lessons,i))
  // Do not loop back to an exercise the player has just skipped.
  return next<0?nextTutorial(state,lessons):next
}
export function taskStatus(state,level,index,available){
  if(solved(state,level,level.tasks[index]))return 'done'
  return available&&(hasGrant(state,level)||level.tasks.slice(0,index).every(t=>solved(state,level,t)))?'ready':'locked'
}

export const actions=[
  ['finishLevel','仅通关当前关卡'],
  ['unlockChapter','解锁本章所有关卡'],
  ['finishChapter','通关本章'],
  ['unlockSeries','解锁本系列'],
  ['finishSeries','通关本系列'],
  ['unlockAll','解锁全部']
]

export function targets(lessons,current,choice){
  if(!actions.some(([key])=>key===choice))throw Error('请选择操作。')
  if(choice==='finishLevel')return lessons.filter(l=>l.id===current.id)
  const series=l=>l.config.series?.id??1
  return lessons.filter(l=>choice==='unlockAll'||(series(l)===series(current)&&
    (!choice.endsWith('Chapter')||l.chapterIndex===current.chapterIndex)))
}

export function applyProgress(state,lessons,current,choice){
  if(!state.developer)throw Error('开发者模式未开启。')
  const selected=targets(lessons,current,choice)
  if(choice.startsWith('unlock')){
    if(choice==='unlockAll')state.open=true
    else state.grants=[...new Set([...state.grants,...selected.map(l=>l.id)])]
    return selected.length
  }
  if(choice.startsWith('finish')){
    // Validate the entire batch before writing a single save.
    for(const l of selected)for(const task of l.tasks){
      const answer=task.config.referenceAnswer
      if(!validate(answer,task)||!task.cases.every(t=>assess(answer,t).pass))
        throw Error(l.number+' 的参考答案未通过验证，未更改进度。')
    }
    for(const l of selected)for(const task of l.tasks){
      const group=state.sets[taskKey(l,task)]??={saves:[],index:0}
      const answer=task.config.referenceAnswer
      if(group.saves[group.index]&&!group.saves[group.index].reference)group.returnIndex=group.index
      const existing=group.saves.findIndex(s=>s.reference&&JSON.stringify(s.board)===JSON.stringify(answer))
      if(existing<0){
        let name='参考答案',index=2
        while(group.saves.some(s=>s.name===name))name='参考答案 '+index++
        group.index=group.saves.push({name,reference:true,board:structuredClone(answer)})-1
      }else group.index=existing
      recordTask(state,l,lessons.indexOf(l),task,answer)
    }
  }
  return selected.length
}

// Developer examples stay in the profile without becoming the active personal board.
export function selectPersonalSlot(group,task){
  if(!group?.saves[group.index]?.reference)return
  const saved=group.saves[group.returnIndex]
  let index=saved&&!saved.reference?group.returnIndex:group.saves.findIndex(s=>!s.reference)
  if(index<0){
    let n=1
    while(group.saves.some(s=>s.name==='方案 '+n))n++
    index=group.saves.push({name:'方案 '+n,board:structuredClone(task.start)})-1
  }
  group.index=index
  delete group.returnIndex
}
export function resetProgress(state,lessons){
  Object.assign(state,{done:[],taskDone:[],taskAt:{},notebook:{},retained:[],previousWorkshops:[],waived:[],grants:[],open:false})
  for(const level of lessons)for(const task of level.tasks)
    selectPersonalSlot(state.sets[taskKey(level,task)],task)
}

// Each About window owns one gesture. Extra taps invalidate the current run.
export function aboutGesture(){
  let count=0,last=-Infinity
  return {
    tap(now){count=now-last<1500?count+1:1;last=now},
    interrupt(){count=0},
    close(now){return count===5&&now>=last&&now-last<=3000}
  }
}

// Legacy input indexes refer to the old ordering, before removal of the
// preassigned local cards. A repeated migration must leave new circuits alone.
const previousLocals={
  '02-01':[0],'02-02':[0],'02-03':[2],'02-05':[2],
  '03-project':[1,2],'03-03':[0],'03-06':[0],'04-03':[0],'04-06':[0]
}
export function migrateCircuit(board,lesson){
  board=resultInputs(board,lesson.config?.inputs)
  const indices=previousLocals[lesson.config?.formerLevel??lesson.id]
  if(!indices||!Array.isArray(board?.nodes)||!board.links||!board.pos)return board
  if(board.nodes.some(n=>n?.kind==='bind'))return board
  const count=lesson.cases[0].given.length
  const refs=new Set([...Object.values(board.links),...Object.values(board.pos).flatMap(p=>Object.keys(p||{}))])
  if(!board.nodes.some(n=>/^bind\d+$/.test(n?.kind))&&
    ![...refs].some(id=>/^s\d+$/.test(id)&&+id.slice(1)>=count))return board
  const b=structuredClone(board),remap={}
  for(let j=0,next=0;j<indices.length+count;j++){
    const src='s'+j
    if(!indices.includes(j)){remap[src]='s'+next++;continue}
    let binder=b.nodes.find(n=>n?.kind==='bind'+j)
    if(!binder&&!refs.has(src))continue
    if(!binder){binder={id:'p'+b.uid++,kind:'bind'};b.nodes.push(binder)}
    for(const n of b.nodes)if(n?.kind==='bind'+j)n.kind='bind'
    remap[src]='l'+binder.id.slice(1)
  }
  for(const [k,v] of Object.entries(b.links))b.links[k]=remap[v]??v
  for(const [mode,pos] of Object.entries(b.pos))if(pos)
    b.pos[mode]=Object.fromEntries(Object.entries(pos).map(([k,v])=>[remap[k]??k,v]))
  return b
}

// Upgrade only untouched developer examples that still contain retired inputs.
const retiredExamples={
  '01-05@2':{"nodes":[{"kind":"app","id":"p0"},{"kind":"app","id":"p1"}],"links":{"p0.0":"s0","p0.1":"s2","p1.0":"p0","p1.1":"s1","t0.0":"p1"},"uid":2,"pos":{}},
  's2-6-shrink@1':{"nodes":[{"id":"p0","kind":"app"}],"links":{"p0.0":"s1","p0.1":"s0","t0.0":"p0"},"uid":1,"pos":{}},
  's2-4-times@1':{"nodes":[{"id":"p0","kind":"trans"},{"id":"p1","kind":"symm"}],"links":{"p0.0":"s1","p1.0":"s0","p0.1":"p1","t0.0":"p0"},"uid":2,"pos":{}},
  's2-4-difference@2':{"nodes":[{"id":"p0","kind":"symm"},{"id":"p1","kind":"trans"}],"links":{"p1.0":"s0","p1.1":"s1","p0.0":"p1","t0.0":"p0"},"uid":2,"pos":{}},
  's2-1-back@2':{"nodes":[{"id":"p0","kind":"refl"},{"id":"p1","kind":"predNat"}],"links":{"p1.0":"s0","p0.0":"p1","t0.0":"p0"},"uid":2,"pos":{}},
  's2-1-step@2':{"nodes":[{"id":"p0","kind":"refl"},{"id":"p1","kind":"succ"},{"id":"p2","kind":"succ"}],"links":{"p2.0":"s0","p1.0":"p2","p0.0":"p1","t0.0":"p0"},"uid":3,"pos":{}},
  '04-dependent@1':{"nodes":[{"id":"p0","kind":"bind"},{"id":"p1","kind":"witness"},{"id":"p2","kind":"refl"}],"links":{"p1.0":"l0","p2.0":"l0","p1.1":"p2","p0.0":"p1","t0.0":"p0"},"uid":3,"pos":{}},
  '01-03@1':{nodes:[],links:{'t0.0':'s2'},uid:0,pos:{}},
  's2-2-assoc@1':{"nodes":[{"id":"p0","kind":"trans"},{"id":"p1","kind":"app"}],"links":{"p0.0":"s0","p1.0":"s2","p1.1":"s1","p0.1":"p1","t0.0":"p0"},"uid":2,"pos":{}},
  's2-2-pow@2':{"nodes":[{"id":"p0","kind":"trans"},{"id":"p1","kind":"trans"}],"links":{"p0.0":"s0","p1.0":"s1","p1.1":"s2","p0.1":"p1","t0.0":"p0"},"uid":2,"pos":{}},
  's2-5-unique@1':{"nodes":[{"id":"p0","kind":"trans"},{"id":"p1","kind":"app"},{"id":"p2","kind":"trans"},{"id":"p3","kind":"symm"},{"id":"p4","kind":"app"}],"links":{"p1.0":"s2","p1.1":"s1","p0.0":"p1","p3.0":"s4","p2.0":"p3","p4.0":"s3","p4.1":"s0","p2.1":"p4","p0.1":"p2","t0.0":"p0"},"uid":5,"pos":{}}
}
export function restoreBoard(slot,lesson){
  const old=retiredExamples[lesson.id+'@'+lesson.taskId]
  if(slot.reference&&old&&JSON.stringify(slot.board)===JSON.stringify(old)){
    slot.legacyBoard??=slot.board
    slot.board=structuredClone(lesson.config.referenceAnswer)
  }
  const b=migrateCircuit(slot.board,lesson)
  if(validate(b,lesson)){slot.board=b;return}
  // Keep the original for recovery when an old board used future components.
  slot.legacyBoard??=slot.board
  const copy=structuredClone(b)
  if(Array.isArray(copy?.nodes)&&copy.links&&copy.pos){
    const removed=new Set(copy.nodes.filter(n=>n&&!lesson.tools.includes(n.kind)).map(n=>n.id))
    copy.nodes=copy.nodes.filter(n=>n&&!removed.has(n.id))
    for(const [k,v] of Object.entries(copy.links))if(removed.has(k.split('.')[0])||removed.has(v))delete copy.links[k]
    for(const pos of Object.values(copy.pos))for(const id of removed)delete pos[id]
    if(validate(copy,lesson)){slot.board=copy;return}
  }
  slot.board=structuredClone(lesson.start)
}
