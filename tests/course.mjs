import {lessons,chapters} from './helpers/course.mjs'
import assert from 'node:assert/strict'
import {illustration} from '../dist/ui/intro-figure.js'
import {layoutFor} from '../dist/ui/viewport.js'
import {route} from '../tools/course/route.mjs'
import {course,findEntries,componentLabels,inventory,playableTask,compile} from '../dist/course/lessons.js'
import {validate,infer,assess} from '../dist/core/proof.js'
import {ops} from '../dist/core/workshop/operators.js'
import {parts} from '../dist/core/components.js'
import {partArt,picture} from '../dist/assets/art.js'
import {stages} from '../dist/course/landmarks.js'
import {pages as planPages,series as syllabus,directory} from '../dist/developer/curriculum.js'
import {guideKeys,projection,reviewCount,syncReview} from '../dist/developer/design-guide.js'

for(const [width,height,layout,short] of [
  [390,844,'phone'], [390,640,'phone'], [390,639,'phone'], [389,844,'phone'],
  [320,520,'phone'], [320,519,'larger'], [319,640,'larger'], [360,560,'phone'],
  [375,812,'phone'], [812,375,'rotate'], [844,390,'rotate'], [844,320,'rotate',390],
  [744,1133,'phone'], [1023,768,'rotate'], [1024,768,'desk'], [1132,744,'desk'], [1133,744,'desk'],
  [1133,600,'desk'], [1133,599,'rotate'], [1280,720,'desk'], [1920,1080,'desk']
])assert.equal(layoutFor(width,height,short),layout,width+' × '+height)

const icons=Object.values(parts).map(part=>partArt(part).split('<path').slice(1).join())
assert(icons.every(icon=>icon&&!icon.includes('undefined')))
assert.equal(new Set(icons).size,icons.length)

const kinds=id=>lessons.find(l=>l.id===id).tasks.map(t=>t.taskKind)
assert.deepEqual(kinds('01-04'),['construction','proof','proof'])
assert.deepEqual(kinds('02-nested'),['proof','proof','definition'])
assert.deepEqual(kinds('02-03'),['definition','construction'])
assert.deepEqual(kinds('09-quot'),['proof','proof','definition'])
assert.deepEqual(kinds('07-option'),['construction','definition','proof'])
assert.deepEqual(kinds('s2-6-fix'),['definition','proof'])
const missingKind=structuredClone(lessons[0].config)
delete missingKind.tasks[0].taskKind
assert.throws(()=>compile(missingKind),/题型无效/)
let pages=0,cases=0
for(const level of lessons)for(const lesson of level.tasks){
  assert(validate(lesson.start,lesson),lesson.id)
  assert.equal(lesson.kindLabel,{construction:'构造',definition:'定义',proof:'证明'}[lesson.taskKind])
  if(lesson.presentation.mode==='match')assert.equal(lesson.taskKind,'construction')
  if(lesson.taskKind==='definition')assert.match(lesson.task,/定义/)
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
assert.deepEqual(all.groups.flatMap(s=>s.chapters.map(c=>c.number)),chapters.map((_,i)=>i+1))
const frame=findEntries(lessons,'10-15').groups[0].chapters[0]
assert.equal(frame.number,10)
assert.equal(frame.entries[0].id,'s2-2-frame')
assert.equal(findEntries(lessons,'eQ. syMm').groups[0].chapters[0].entries[0].id,'04-04')
assert.equal(findEntries(lessons,'A -> B').total,findEntries(lessons,'A → B').total)
assert(findEntries(lessons,'见证').total)
assert(findEntries(lessons,'¬(c < a)').total)
assert(findEntries(lessons,'爆炸定理').total)
assert.equal(findEntries(lessons,'无匹配的词条').total,0)
const extra=structuredClone(lessons[0])
extra.config.series={id:99,title:'Another series'}
assert.equal(findEntries([...lessons,extra],'').groups.length,all.groups.length+1)
console.log('Checked 16 viewport cases, '+lessons.length+' levels, '+cases+' examples, '+pages+' introduction pages and glossary search.')

// The exported circuit must solve every case without changing the wiring.
for(const level of lessons)for(const lesson of level.tasks){
  const board=lesson.config.referenceAnswer
  assert(validate(board,lesson),lesson.id)
  for(const [i,task] of lesson.cases.entries()){
    assert(assess(board,task).pass,lesson.id+' case '+(i+1))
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
for(const level of lessons.filter(l=>l.number.startsWith('1-'))){
  assert.equal(level.presentation.mode,'match')
  assert.deepEqual(inventory(lessons,level),[])
  assert.deepEqual(level.config.tasks[0].referenceAnswer.nodes,[])
}
const functions=lessons.filter(l=>l.number.startsWith('2-'))
for(const [i,level] of functions.entries()){
  const known=i<3?['app']:['app','bind']
  if(i>=4)known.push('identity','constant')
  if(i>=8){
    const earned=playableTask(level,[lessons.indexOf(functions[7])])
    assert(earned.tools.includes('compose'))
    assert(!level.tools.includes('compose'))
  }
  assert.deepEqual(level.known,known,level.number)
  const kinds=new Set(level.config.tasks[0].referenceAnswer.nodes.map(n=>n.kind))
  assert.deepEqual(kinds,new Set(i<3?['app']:i<5?['bind']:['app','bind']),level.number)
}
assert.deepEqual(knownAt(0,3),[])
assert.equal(inventory(lessons,playableTask(lessons.at(-1),lessons.map((_,i)=>i))).length,Object.keys(parts).filter(k=>!ops[k]).length)
for(const [i,l] of lessons.entries()){
  const available=knownAt(i,i).filter(e=>!e.reason).map(e=>e.kind)
  assert(l.tray.every(k=>available.includes(k)),l.id)
  if(['08-deny','08-equivalence'].includes(l.id))assert(!l.tools.includes('em')&&!l.tools.includes('dne'))
  else assert.equal(l.restriction,'')
  for(const {kind,reason} of knownAt(i,23)){
    if(reason)continue
    const count=componentLabels([{kind,id:'p0'}],l.cases[0]).size
    assert.equal(count,1)
    const b={nodes:[{kind,id:'p0'}],links:{'p0.0':'s0','p0.1':'s0'},uid:1,pos:{}}
    if(!parts[kind][3].length)b.links={}
    if(parts[kind]?.[3].length!==2)delete b.links['p0.1']
    if(!l.cases[0].given.length)b.links={}
    assert(validate(b,l),l.id+' '+kind)
    for(const task of l.cases)assert.doesNotThrow(()=>infer(b,task))
  }
}
const limited=compile({...lessons[4].tasks[0].config,version:1,components:{recommended:['app','left'],only:['app','left'],disabled:['left']}})
assert.deepEqual(limited.tools,['app'])
assert.equal(limited.restriction,'本关仅可使用给定的元件。')
assert.deepEqual(limited.tray,['app'])
assert(inventory(lessons,limited,()=>true).find(e=>e.kind==='left').reason)
assert(!validate({nodes:[{kind:'left',id:'p0'}],links:{},uid:1,pos:{}},limited))
console.log('Catalog progression, earlier levels, local bindings, restrictions and cross-level placement passed.')
// The syllabus follows the playable course, including the chapter split.
const live=course(route())
for(const level of live.lessons)for(const task of level.tasks){
  const html=illustration({...level,...task},task.cases[0])
  assert.match(html,/<figure [^>]*>.*<svg /s,level.id)
  assert(!html.includes('undefined'),level.id)
  const items=task.config.introFigure?.items??[]
  if(items.length>1){
    assert(html.includes('intro-comparison'),level.id)
    assert.equal(html.match(/<small>/g).length,items.length)
  }else assert(!html.includes('intro-comparison'),level.id)
  if(level.id==='s9-4-circle'){
    assert.match(html,/aria-label="P → R，R → P。还缺什么？"/)
    assert(html.includes('试着同时给 P 和 R 选同一个命题'))
    assert(!html.includes(task.config.introHeading))
  }
}
const sections=planPages(live.lessons)
assert.deepEqual(syllabus.map(s=>s.chapters.length),[15,12,4,4,6,4,3,5,4])
assert(syllabus.every(s=>s.chapters.every(c=>c.en&&c.title&&c.topics.length>=3)))
assert.deepEqual(live.chapters.map(c=>[c.series.id,c.series.title,c.id,c.title]),
  syllabus.flatMap(s=>s.chapters.map((c,i)=>[s.id,s.title,i+1,c.title])))
for(const [i,c] of live.chapters.entries()){
  assert.equal(c.number,i+1)
  const levels=live.lessons.slice(c.start,c.start+c.count)
  assert(levels.every(l=>l.optional===!l.config.tutorial))
  assert(levels.every((l,j)=>l.number===(i+1)+'-'+(j+1)&&l.config.chapter.id===c.id))
  assert(sections[c.series.id][1].includes('<b>'+String(i+1).padStart(2,'0')+'</b><span>'+c.title))
}
assert.equal(sections.length,27)
assert.equal(sections[10][1].match(/class="plan-step"/g).length,23)
assert.equal(sections[13][1].match(/<small>/g).length,11)
assert.equal(sections[1][1].match(/class="live"/g).length,15)
assert(sections[0][1].includes('57 个章节'))
assert(sections[9][1].includes('单侧估计')&&!sections[9][1].includes('开放研究目标'))
const milestones=stages.map(([id])=>live.lessons.findIndex(l=>l.id===id))
assert(milestones.every((index,i)=>index>=0&&(!i||milestones[i-1]<index)))
for(const i of milestones){
  const l=live.lessons[i]
  assert(sections[10][1].includes('data-page="'+l.config.series.id+'" data-chapter="'+l.chapter.id+'">'+l.number))
}
assert(live.lessons.every(l=>sections[l.config.series.id][1].includes(l.number+' '+l.name)))
for(const l of live.lessons.filter(l=>l.config.landmark))assert(stages.some(([id])=>id===l.id))
console.log('Curriculum: 9 series, 57 chapters, 23 milestones, 11 extensions and live lesson counts passed.')

assert.deepEqual(sections.slice(14,18).map(([name])=>name),['语言与教学','元件来源','自动化路线','00　证明工坊'])
assert.equal(sections[10][1].match(/<small>/g).length,stages.length)
assert.equal(sections[16][1].match(/查看系列/g).length,9)
assert(sections[12][1].includes('所有支线都可以跳过'))
assert(!sections.some(([,html])=>html.includes('独立挑战')))
assert(sections[0][1].includes('217 个主线任务 · 339 个支线任务'))
assert(sections[1][1].includes('应用 1-3 命题作为证明的类型'))
assert(sections[12][1].includes('★ 阶段挑战')&&sections[12][1].includes('★ 元件拓展'))
assert(sections[1][1].includes('存在消去')&&sections[1][1].includes('归纳 II')&&sections[2][1].includes('强归纳与递降')&&!sections[1][1].includes('定义与复用'))
assert(sections[17][1].includes('不计入九个数学系列'))
const links=sections.flatMap(([,html])=>Array.from(html.matchAll(/data-page="(.*?)"/g),m=>m[1]))
assert(links.every(id=>id==='series'||sections[+id]||+id===sections.length))
assert(links.includes(String(sections.length)))

const toc=directory(),ids=toc.flatMap(([,items])=>items)
assert.deepEqual([...ids].sort((a,b)=>a-b),sections.map((_,i)=>i).concat(sections.length))
assert.equal(sections[18][0],"证明结构与 Lean 接入")
assert(sections[18][1].includes("离线核对"))
const guides=sections.slice(19).map(([,body])=>body)
assert.equal(sections[ids[0]][0],'设计宣言')
assert.equal(toc[0][1].length,guides.length)
assert.equal(guideKeys.length,guides.length)
for(const body of guides)for(const [,key] of body.matchAll(/data-guide="(.*?)"/g))assert(guideKeys.includes(key))
assert(!guides.join('').includes('历史关卡'))
const studies=guides[guideKeys.indexOf('studies')]
for(const id of ['s3-2-factor','s4-8-radicals','s5-2-uniform','s6-5-identity','s7-1-alias','s8-9-rvm','s9-5-line']){
  const lesson=live.lessons.find(l=>l.id===id)
  assert(studies.includes(lesson.number+'　'+lesson.name))
}
for(let rank=0;rank<4;rank++)assert(guides[1].includes('P'+rank))
assert.equal(guides.at(-1).match(/class="gd-field"/g).length,9)
assert(projection(false).includes('结论　P')&&projection(true).includes('结论　Q'))
const checklistInputs=Array.from(guides.at(-1).matchAll(/data-check="(.*?)"/g),m=>({dataset:{check:m[1]}}))
const reviewOutput={},reviewRoot={querySelector:()=>reviewOutput,querySelectorAll:()=>checklistInputs}
const checkedItems=new Set(checklistInputs.map(i=>i.dataset.check))
assert.equal(checkedItems.size,reviewCount)
syncReview(reviewRoot,checkedItems)
assert(checklistInputs.every(x=>x.checked)&&reviewOutput.textContent.includes('试玩'))
checkedItems.delete('P0-2')
syncReview(reviewRoot,checkedItems)
assert(reviewOutput.textContent.includes('P0'))
console.log('Design guide, navigation, example, checklist and review priorities passed.')
