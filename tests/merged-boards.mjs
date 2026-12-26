import assert from 'node:assert/strict'
import {lessons,puzzle} from './helpers/course.mjs'
import {assess,validate} from '../dist/core/proof.js'
import {restoreLevelIds} from '../dist/course/progress.js'
import {retiredBoards} from '../dist/course/merged-boards.js'

const task=id=>lessons.find(l=>l.id===id).tasks[0]
// A redesigned exercise cannot reinterpret the saved ports of its predecessor.
{
  const old={name:'旧方案',board:puzzle(['left'],{'p0.0':'s0'})}
  const sets=Object.fromEntries(['s2-1-gap','07-option@nonempty'].map(key=>[key,{saves:[old,{...old,reference:true}],index:0}]))
  const saved=retiredBoards({sets,notebook:{'s2-1-gap':old}})
  assert.equal(saved.length,2)
  const gap=saved.find(b=>b.level==='s2-1-gap')
  assert.equal(gap.taskId,'1')
  assert.equal(gap.sources.s0,'h : P n ∧ P (Nat.succ n)')
  assert.equal(gap.targets['t0.0'],'P (Nat.succ n) ∧ P (Nat.succ (Nat.succ n))')
  assert.deepEqual(gap.saves,[old])
  assert.deepEqual(gap.notebook,old)
  assert.equal(saved.find(b=>b.level==='07-option').taskId,'nonempty')
  assert.notEqual(task('s2-1-gap').taskId,gap.taskId)
}
const slot=(kinds,links,name='方案')=>({name,board:puzzle(kinds,links)})
const group=(...saves)=>({index:0,saves})
const midpoint=()=>slot(['app','app'],{'p0.0':'s2','p0.1':'p1','p1.0':'s1','p1.1':'s0','t0.0':'p0'})
const general=()=>slot(['app','app'],{'p1.0':'s2','p1.1':'s1','p0.0':'p1','p0.1':'s0','t0.0':'p0'})
const state={
  done:[],grants:[],taskDone:['09-relation','09-relation@2','s2-5-dense'],
  taskAt:{'09-relation':'3','s2-5-dense':'2'},
  sets:{
    '09-relation':group(slot(['refl','app'],{'p1.0':'s0','p1.1':'s1','p0.0':'p1','t0.0':'p0'})),
    '09-relation@2':group(slot(['symm'],{'p0.0':'s0','t0.0':'p0'}),slot(['symm'],{},'草稿')),
    '09-relation@3':group(slot(['trans'],{'p0.0':'s0','p0.1':'s1','t0.0':'p0'})),
    's2-5-dense':group(midpoint()),'s2-5-dense@2':group(midpoint()),
    's2-6-list':group(general(),{...general(),reference:true})
  }
}
restoreLevelIds(state,lessons)
for(const id of ['09-relation','s2-5-dense']){
  const t=task(id)
  assert.equal(state.taskAt[id],'1')
  assert(!state.taskDone.includes(id))
  assert(!state.sets[id+'@2'])
  assert(assess(state.sets[id].saves[0].board,t.cases[0]).pass)
  assert(state.sets[id].saves.every(s=>validate(s.board,t)))
}
const draft=state.sets['09-relation'].saves[1]
assert.equal(draft.name,'草稿')
assert(!draft.board.links['t1.0']&&draft.board.links['t2.0'])
const [mine,example]=state.sets['s2-6-list'].saves
assert.equal(mine.board.links['t1.0'],'p0')
assert(!mine.board.links['t0.0'])
assert(assess(example.board,task('s2-6-list').cases[0]).pass)
const before=structuredClone(state)
restoreLevelIds(state,lessons)
assert.deepEqual(state,before)

// Finishing just the first part used to save a pass without creating another slot.
for(const id of ['09-relation','s2-5-dense']){
  const t=task(id)
  const first=id==='s2-5-dense'?midpoint():slot(['refl','app'],{'p1.0':'s0','p1.1':'s1','p0.0':'p1','t0.0':'p0'})
  const player={done:[],grants:[],taskDone:[id],sets:{[id]:group(first)}}
  const original=structuredClone(first)
  restoreLevelIds(player,lessons)
  assert(!player.taskDone.includes(id))
  assert.deepEqual(player.sets[id].saves[0],original)
  assert(!assess(first.board,t.cases[0]).pass)
  // Editing the first task of a new playthrough must not undo its pass.
  player.taskDone.push(id)
  restoreLevelIds(player,lessons)
  assert(player.taskDone.includes(id))
}

// A personal proof in the notebook survives even if the active slots are drafts.
{
  const id='s2-5-dense',second=id+'@2'
  const player={done:[],grants:[],taskDone:[id,second],notebook:{[id]:midpoint(),[second]:midpoint()}}
  restoreLevelIds(player,lessons)
  assert(player.taskDone.includes(id))
  assert(!player.notebook[second])
  const t=task(id),board=player.notebook[id].board
  assert(validate(board,t))
  assert(assess(board,t.cases[0]).pass)
}

// A new draft can legitimately contain the old wiring in the wrong goal.
{
  const id='s2-6-list',player={done:[],grants:[],sets:{}}
  restoreLevelIds(player,lessons)
  player.sets[id]=group(general())
  restoreLevelIds(player,lessons)
  assert.deepEqual(player.sets[id].saves[0],general())
}

// The former first task shares a level name with a surviving second task.
{
  const draft=slot(['symm'],{'p0.0':'s2','t0.0':'p0'})
  const player={sets:{'04-04':group({...draft,reference:true}),'04-05':group(draft)}}
  assert.deepEqual(retiredBoards(player),[])
  player.sets['04-04'].saves.push(draft)
  const [entry]=retiredBoards(player)
  assert.equal(entry.sources.s2,'h : x = y')
  assert.equal(entry.targets['t0.0'],'y = x')
  assert.deepEqual(entry.saves,[draft])
}

// The old 5-1 required all three goals. Split drafts and checked work independently.
{
  const id='05-refl',level=lessons.find(l=>l.id===id)
  const solved=slot(['refl','refl','app','refl'],{
    'p0.0':'s0','t0.0':'p0','p1.0':'s1','t1.0':'p1',
    'p2.0':'s2','p2.1':'s0','p3.0':'p2','t2.0':'p3'
  })
  const draft=structuredClone(solved)
  delete draft.board.links['p2.1']
  const player={jointGoals:true,done:[id],grants:[],sets:{[id]:group(draft,solved)},notebook:{[id]:solved}}
  restoreLevelIds(player,lessons)
  assert.deepEqual(player.taskDone,[id,id+'@2',id+'@3'])
  level.tasks.forEach((task,i)=>{
    const key=player.taskDone[i],saves=player.sets[key].saves
    assert(saves.every(s=>validate(s.board,task)))
    for(const c of task.cases){
      assert.equal(assess(saves[0].board,c).pass,i!==2)
      assert(assess(saves[1].board,c).pass)
      assert(assess(player.notebook[key].board,c).pass)
    }
  })
  const [archive]=retiredBoards(player)
  assert.deepEqual(archive.saves,[draft,solved])
  assert.equal(archive.targets['t2.0'],'f a = f a')
  const fresh={done:[],grants:[],sets:{[id]:group(draft)}}
  restoreLevelIds(fresh,lessons)
  assert.deepEqual(fresh.taskDone,[])
  fresh.taskDone.push(id)
  fresh.sets[id+'@2']=group(slot(['refl'],{}))
  const before=structuredClone(fresh)
  restoreLevelIds(fresh,lessons)
  assert.deepEqual(fresh,before)
}
