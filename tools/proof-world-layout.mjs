import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

import {curriculum} from './course/curriculum.mjs'

// Geography and the authored path have the same educational neighborhoods.
// A region can move without changing a citation in the proof bank.
const names=['','数学基础','算术','初等数论','抽象代数','实分析','复分析','傅里叶分析','解析数论','数学前沿']
export const groves=[]
for(const c of curriculum){
  const topic=c===curriculum.at(-1)?'黎曼猜想':names[c.series]
  if(groves.at(-1)?.[0]!==topic)groves.push([topic,[]])
  groves.at(-1)[1].push([c.title,c.steps.map(s=>s.id).join(' ')])
}
export const homes=new Map()
for(const [topic,trees] of groves)for(const [tree,ids] of trees)for(const id of ids.split(' ')){
  assert(!homes.has(id),'Duplicate home for '+id)
  homes.set(id,{topic,tree})
}
export const order=new Map(groves.slice(0,-1).flatMap(([,trees])=>trees.map(([name])=>name)).map((name,i)=>[name,i]))

// The atlas has one address per level. Its individual task circuits share
// that address and remain ordered inside the same outline.
export function worldLayouts(levels){
  const plans=JSON.parse(readFileSync(new URL('./course/atlas-plan.json',import.meta.url)))
  function resolve(rows){
    const cells=new Map(),width=rows[0].split(' ').length
    rows.forEach((row,y)=>{
      const ids=row.split(' ')
      assert.equal(ids.length,width)
      ids.forEach((id,x)=>{
        if(id==='.')return
        assert(!cells.has(id),id)
        cells.set(id,[x,y])
      })
    })
    assert.equal(cells.size,levels.length,'Regenerate the map with node tools/arrange-world.mjs')
    const slots=levels.map(l=>{
      assert(cells.has(l.id),'No location for '+l.id)
      return cells.get(l.id)
    })
    for(const l of levels)for(const prev of l.requires){
      const id=typeof prev==='number'?levels[prev].id:prev
      const [x,y]=cells.get(l.id),[u,v]=cells.get(id)
      assert(Math.abs(x-u)+Math.abs(y-v)===1,'Disconnected entrance '+id+' → '+l.id)
    }
    return {width,height:rows.length,slots}
  }
  return {desktop:resolve(plans.desktop),portrait:resolve(plans.portrait)}
}

export function placeTasks(levels){
  assert(homes.size===levels.length&&levels.every(l=>homes.has(l.id)),'Review the world topics')
  const {desktop,portrait}=worldLayouts(levels)
  const boxes=JSON.parse(readFileSync(new URL('./course/atlas-boxes.json',import.meta.url)))
  for(const [i,level] of levels.entries()){
    level.location=[desktop.slots[i],portrait.slots[i]]
    for(const task of level.tasks)task.openingBoxes=boxes[level.id+'@'+task.taskId]
  }
}
