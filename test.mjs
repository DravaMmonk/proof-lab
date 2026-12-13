import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {course,findEntries,parts,componentLabels,inventory,compile} from './dist/lessons.js'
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

// One circuit per lesson, shared across its cases. These fixtures stay outside dist.
const circuits={
 '01-01':'s1 s0 s2',
 '01-02':'s1 s2 s0',
 '01-03':'s2 s0 s1',
 '01-04':'app s0 s1;p0',
 '01-05':'app s1 s0;app s2 p0;p1',
 '01-06':'app s0 s2;app p0 s1;p1',
 '02-01':'bind0 s0;p0',
 '02-02':'bind0 s1;p0',
 '02-03':'app s0 s2;app s1 p0;bind2 p1;p2',
 '02-04':'app s1 s0;p0',
 '02-05':'app s0 s2;app s1 p0;bind2 p1;p2',
 '02-06':'app s0 s1;app s2 s1;app p0 p1;p2',
 '03-01':'pair s1 s0;p0',
 '03-02':'left s0;right s0;p1 p0',
 '03-03':'left s0;right s0;pair p1 p0;bind0 p2;p3',
 '03-04':'inr s0;p0',
 '03-05':'right s0;inl p0;p1',
 '03-06':'right s0;left s0;app p0 p1;bind0 p2;p3',
 '04-01':'app s0 s2;p0',
 '04-02':'witness s1 s2;p0',
 '04-03':'refl s0;bind0 p0;p1',
 '04-04':'symm s2;p0',
 '04-05':'symm s1;trans s0 p0;p1',
 '04-06':'refl s0;witness s0 p0;bind0 p1;p2'
}
for(const lesson of lessons){
  const rows=circuits[lesson.id].split(';'),goals=rows.pop().split(' ')
  const links={}
  const nodes=rows.map((row,i)=>{
    const [kind,...inputs]=row.split(' '),id='p'+i
    inputs.forEach((src,j)=>links[id+'.'+j]=src)
    return {kind,id}
  })
  goals.forEach((src,i)=>links['t'+i+'.0']=src)
  const board={nodes,links,uid:nodes.length,pos:{}}
  assert(validate(board,lesson),lesson.id)
  for(const [i,task] of lesson.cases.entries()){
    assert(infer(board,task).pass,lesson.id+' case '+(i+1))
  }
}
const repeated=['app','left','app','app'].map((kind,i)=>({id:'p'+i,kind}))
const names=nodes=>nodes.map(n=>componentLabels(nodes,lessons[0].cases[0]).get(n.id))
assert.deepEqual(names(repeated),['函数应用 1','取左','函数应用 2','函数应用 3'])
assert.deepEqual(names(repeated.slice(1)),['取左','函数应用 1','函数应用 2'])
assert.deepEqual(names(repeated.slice(0,2)),['函数应用','取左'])
console.log('Shared circuits passed every case. Duplicate naming and deletion passed.')

const knownAt=(level,last)=>inventory(lessons,lessons[level],i=>i<=last)
assert.deepEqual(knownAt(0,0),[])
assert.deepEqual(knownAt(3,3),[{kind:'app',reason:''}])
assert.deepEqual(knownAt(0,3),knownAt(3,3))
assert(knownAt(0,6).find(e=>e.kind==='bind').reason)
assert(knownAt(8,8).some(e=>e.kind==='bind2'&&!e.reason))
assert.equal(knownAt(0,23).length,Object.keys(parts).length)
for(const [i,l] of lessons.entries()){
  const available=knownAt(i,i).filter(e=>!e.reason).map(e=>e.kind)
  assert(l.tray.every(k=>available.includes(k)),l.id)
  assert.equal(l.restriction,'')
  for(const {kind,reason} of knownAt(i,23)){
    if(reason)continue
    const count=componentLabels([{kind,id:'p0'}],l.cases[0]).size
    assert.equal(count,1)
    const b={nodes:[{kind,id:'p0'}],links:{'p0.0':'s0','p0.1':'s0'},uid:1,pos:{}}
    if(parts[kind]?.[3].length!==2)delete b.links['p0.1']
    assert(validate(b,l),l.id+' '+kind)
    for(const task of l.cases)assert.doesNotThrow(()=>infer(b,task))
  }
}
const limited=compile({...lessons[4].config,components:{recommended:['app','left'],only:['app','left'],disabled:['left']}})
assert.deepEqual(limited.tools,['app'])
assert(limited.restriction.includes('仅可使用')&&limited.restriction.includes('禁用取左'))
assert(inventory(lessons,limited,()=>true).find(e=>e.kind==='left').reason)
assert(!validate({nodes:[{kind:'left',id:'p0'}],links:{},uid:1,pos:{}},limited))
console.log('Catalog progression, earlier levels, local bindings, restrictions and cross-level placement passed.')
