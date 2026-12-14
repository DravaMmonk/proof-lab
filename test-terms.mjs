import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {course} from './dist/lessons.js'
import {assess} from './dist/proof.js'
import {termIndex} from './dist/term-index.js'
const read=f=>JSON.parse(readFileSync('dist/levels/'+f))
const levels=course(read('index.json').map(read)).lessons.filter(l=>l.features.named)
assert.equal(levels[0].id,'02-01')
let count=0
for(const level of levels)for(const lesson of level.tasks)for(const task of lesson.cases){
  const ref=lesson.config.referenceAnswer
  for(const board of [lesson.start,ref,...Object.keys(ref.links).map(key=>{
    const links={...ref.links};delete links[key];return {...ref,links}
  })]){
    const r=assess(board,task),{rows,names}=termIndex(task,board,r)
    assert.equal(new Set(rows.map(row=>row.term+' : '+row.type)).size,rows.length)
    if(count===0)assert(rows.some(row=>row.term==='A'&&row.type==='Type'&&row.ports.has('t0.0')))
    if(count===1)assert(rows.some(row=>row.term==='x'&&row.local&&row.ports.has('p0.0')))
    assert(rows.length)
    for(const row of rows)assert(row.term&&row.type&&!row.term.includes('undefined'))
    for(const id of Object.keys(r.ports))assert(names[id])
    for(const [key,source] of Object.entries(board.links))if(!key.startsWith('t'))assert.equal(names[key],names[source])
    count++
  }
}
console.log(count,'type lookup checks')
