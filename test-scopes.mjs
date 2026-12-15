import {scopeColors} from './dist/scope-colors.js'
import {course} from './dist/lessons.js'
import {assess} from './dist/proof.js'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=f=>JSON.parse(readFileSync('dist/levels/'+f))
const {lessons}=course(read('index.json').map(read))
let total=0,nested=0,shared=0
for(const level of lessons)for(const lesson of level.tasks)for(const task of lesson.cases){
  const board=lesson.config.referenceAnswer
  const r=assess(board,task),locals=Object.entries(r.locals)
  if(!locals.length)continue
  total++
  const palette=scopeColors(board.nodes,locals)
  assert.equal(new Set(palette.byLocal.values()).size,locals.length)
  for(const [key,{owner}] of locals){
    assert(Number.isFinite(palette.byLocal.get(key)))
    assert.equal(palette.byLocal.get(key),palette.byOwner.get(owner))
  }
  if(locals.length>1){
    nested++
    const remaining=scopeColors(board.nodes.filter(n=>n.id!==locals[0][1].owner),locals.slice(1),palette.byOwner)
    for(const [key] of locals.slice(1))assert.equal(remaining.byLocal.get(key),palette.byLocal.get(key))
  }
  for(const v of Object.values(r.values))if(v.scope.size>1)shared++
}
assert(nested&&shared)
console.log({total,nested,shared})
