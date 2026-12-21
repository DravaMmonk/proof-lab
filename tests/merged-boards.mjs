import assert from 'node:assert/strict'
import {lessons,puzzle} from './helpers/course.mjs'
import {assess,validate} from '../dist/core/proof.js'
import {restoreLevelIds} from '../dist/course/progress.js'

const task=id=>lessons.find(l=>l.id===id).tasks[0]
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
