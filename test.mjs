import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {course,findEntries,parts} from './dist/lessons.js'
import {validate,infer} from './dist/proof.js'
import {layoutFor} from './dist/viewport.js'
import {picture,partArt} from './dist/art.js'

for(const [width,height,layout,short] of [
  [390,844,'phone'], [390,640,'phone'], [390,639,'larger'], [389,844,'larger'],
  [375,812,'larger'], [812,375,'larger'], [844,390,'rotate'], [844,320,'rotate',390],
  [744,1133,'phone'], [1024,768,'rotate'], [1132,744,'rotate'], [1133,744,'desk'],
  [1133,600,'desk'], [1133,599,'rotate'], [1280,720,'desk'], [1920,1080,'desk']
])assert.equal(layoutFor(width,height,short),layout,width+' × '+height)

const read=f=>JSON.parse(readFileSync(new URL('./dist/levels/'+f,import.meta.url)))
const {lessons,chapters}=course(read('index.json').map(read))
let pages=0,cases=0
for(const lesson of lessons){
  assert(validate(lesson.start,lesson),lesson.id)
  for(const task of lesson.cases){
    assert.equal(infer(lesson.start,task).results.length,task.goals.length)
    cases++
  }
  const {introPages=[],introFigure,encyclopedia}=lesson.config
  pages+=introPages.length+1
  for(const page of introPages)assert(page.title&&page.formula&&page.body&&page.caption)
  for(const {icon} of [...introPages,...introFigure.items]){
    const svg=Object.hasOwn(parts,icon)?partArt(parts[icon]):picture(icon)
    assert(!svg.includes('undefined'),lesson.id+' '+icon)
  }
  assert(findEntries(lessons,encyclopedia.title).total)
}
const all=findEntries(lessons,' ')
assert.equal(all.total,lessons.length)
assert.equal(all.groups.flatMap(s=>s.chapters).length,chapters.length)
assert.equal(findEntries(lessons,'eQ. syMm').groups[0].chapters[0].entries[0].id,'04-04')
assert.equal(findEntries(lessons,'A -> B').total,findEntries(lessons,'A → B').total)
assert(findEntries(lessons,'见证').total)
assert.equal(findEntries(lessons,'无匹配的词条').total,0)
const extra=structuredClone(lessons[0])
extra.config.series={id:2,title:'Another series'}
assert.equal(findEntries([...lessons,extra],'').groups.length,all.groups.length+1)
console.log('Checked 16 viewport cases, '+lessons.length+' levels, '+cases+' examples, '+pages+' introduction pages and glossary search.')
