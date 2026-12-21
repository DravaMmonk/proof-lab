import {validate,assess} from '../core/proof.js'

// Keep the original key for boards, notebook entries and completed tasks.
export const taskKey=(level,task)=>task.config?.formerLevel??(task.taskId==='1'?level.id:level.id+'@'+task.taskId)

export function restoreLevelIds(state,lessons){
  state.taskDone??=[...state.done]
  state.taskAt??={}
  const done=new Set(state.done)
  for(const level of lessons)for(const task of level.tasks){
    const previous=task.config.formerLevel
    if(!previous)continue
    if(state.at===previous){
      state.at=level.id
      state.taskAt[level.id]=task.taskId
    }
    if(state.grants.includes(previous)&&!state.grants.includes(level.id))state.grants.push(level.id)
    if(done.has(level.id)&&!state.taskDone.includes(previous))
      state.taskAt[level.id]=task.taskId
  }
  // Keep later chapters accessible without awarding the new exercises.
  const waived=new Set()
  if(done.has('07-bool')||done.has('07-select')){
    waived.add('07-fare')
    waived.add('07-price')
  }
  if(done.has('08-dne'))for(const id of ['08-cases','08-intro','08-conflict','08-branch'])waived.add(id)
  if(done.has('08-refute')&&(done.has('09-member')||done.has('08-equivalence')||done.has('08-morgan')))waived.add('08-deny')
  state.waived=[...waived].filter(id=>!done.has(id))
  state.done=lessons.flatMap((l,i)=>done.has(l.id)?[i]:[])
}
export const solved=(state,level,task)=>state.taskDone.includes(taskKey(level,task))
export function resumeTasks(state,lessons){
  // Earlier saves completed only the original task. Preserve access to later levels.
  state.taskDone??=state.done.map(i=>lessons[i].id)
  state.taskAt??={}
  for(const level of lessons)for(const t of level.tasks){
    const key=taskKey(level,t)
    if(state.proofs?.[key])state.proofs[key]=migrateCircuit(state.proofs[key],t)
  }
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
  state.done=state.done.filter(i=>{
    const l=lessons[i]
    if(l.tasks.every(t=>solved(state,l,t)))return true
    retained.add(l.id)
    if(lessons[i+1])retained.add(lessons[i+1].id)
    return false
  })
  state.retained=[...retained]
  // Earlier completions still satisfy prerequisites without credit for the new tasks.
  for(const id of ['01-03','01-04','02-05']){
    if(!retained.has(id)||!state.taskDone.includes(id)||id==='01-04'&&!state.taskDone.includes('02-04'))continue
    state.waived??=[]
    if(!state.waived.includes(id))state.waived.push(id)
  }
  // The original Option exercise unlocked the rest of chapter 8 by itself.
  if(retained.has('07-option')&&state.taskDone.includes('07-option')&&!state.waived?.includes('07-option')){
    state.waived??=[]
    state.waived.push('07-option')
  }
}
export function recordTask(state,level,index,task,board,personalName){
  const key=taskKey(level,task)
  state.taskDone??=[]
  if(board&&personalName&&task.config.assessment!=='subgoals'){
    state.notebook??={}
    state.notebook[key]={name:personalName,board:structuredClone({...board,pos:{}})}
  }
  if(board&&level.rewards.length){
    state.proofs??={}
    state.proofs[key]=structuredClone(board)
  }
  if(!state.taskDone.includes(key))state.taskDone.push(key)
  if(!state.done.includes(index)&&level.tasks.every(t=>solved(state,level,t)))state.done.push(index)
}
export const hasGrant=(state,level)=>state.developer&&(state.open||state.grants.includes(level.id))
export function canEnter(state,lessons,i){
  const l=lessons[i]
  return !!l&&(hasGrant(state,l)||l.ancestors.every(j=>state.done.includes(j)||state.waived?.includes(lessons[j].id)))
}
export function nextMain(state,lessons,after=-1){
  const ready=(l,i)=>!l.optional&&!state.done.includes(i)&&canEnter(state,lessons,i)
  const next=lessons.findIndex((l,i)=>i>after&&ready(l,i))
  return next<0?lessons.findIndex(ready):next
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

// Completed reference slots are retained, but a fresh run opens a personal board.
export function resetProgress(state,lessons){
  Object.assign(state,{done:[],taskDone:[],taskAt:{},proofs:{},notebook:{},retained:[],waived:[],grants:[],open:false})
  for(const level of lessons)for(const task of level.tasks){
    const group=state.sets[taskKey(level,task)]
    if(!group?.saves[group.index]?.reference)continue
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
