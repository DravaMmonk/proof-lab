import assert from 'node:assert/strict'
import test from 'node:test'
import {workbenchPan} from '../dist/board/world-pan.js'
import {workspace} from '../dist/board/workspace.js'

test('crossing is a preview until release and only commits a playable destination once',t=>{
  const box=(top,bottom)=>({style:{},offsetHeight:bottom-top,getBoundingClientRect:()=>({top,bottom,height:bottom-top,width:600})})
  const elements={board:box(0,480),tools:box(0,60),shelf:box(470,470),world:box(0,480),
    dock:{querySelector:()=>box(420,480)}}
  globalThis.document={getElementById:id=>elements[id]}
  t.after(()=>{delete globalThis.document})
  const camera={x:0,y:0,z:1},size={w:600,h:480,cx:300,cy:240}
  Object.assign(workspace,{phone:false,size,camera})
  const extent={left:300,right:800,top:-180,bottom:180}
  const source={step:1},target={number:'1-4.2',sections:[{source}],status:'ready',
    extent,strips:[extent],w:500,h:360}
  const classes=new Set()
  const hint={hidden:true,style:{},classList:{add:key=>classes.add(key),remove:key=>classes.delete(key)}},entered=[]
  const pan=workbenchPan({
    scene:()=>({tiles:[target],center:{u:0,v:0}}),hint,
    switchTo:(part,mode)=>entered.push([part,mode]),
    animate:(_,update)=>update(1),refresh(){}
  })
  const move=x=>pan.move({camera},x,0)
  move(-420)
  assert.equal(hint.hidden,false)
  assert.equal(hint.style.top,'30px')
  assert(classes.has('target'))
  assert(hint.textContent.includes(target.number))
  assert.equal(entered.length,0)
  move(-120)
  assert(hint.hidden)
  pan.release()
  assert.equal(elements.world.style.translate,'')
  move(-420)
  pan.cancel()
  assert.equal(hint.style.top,'')
  assert.equal(classes.size,0)
  assert(hint.hidden)
  pan.release()
  target.status='locked'
  move(-420)
  assert(hint.textContent.includes('未解锁'))
  pan.release()
  assert.equal(entered.length,0)
  target.status='ready'
  move(-420)
  pan.release()
  pan.release()
  assert.deepEqual(entered,[[source,'drag']])
  assert.deepEqual(camera,{x:0,y:0,z:1})
  assert(hint.hidden)
  assert.equal(hint.style.top,'')
  assert.equal(classes.size,0)
})
