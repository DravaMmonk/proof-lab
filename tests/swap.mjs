import test from 'node:test'
import assert from 'node:assert/strict'
import {swapPart} from '../dist/board/swap.js'
import {validate} from '../dist/core/proof.js'

const task={given:['a','b','c'].map(term=>({type:'Bool',term})),goals:['Bool','Bool']}
const lesson={cases:[task],tools:['boolAnd','boolOr','flip','identity','assocN','bind','subst'],
  start:{nodes:[]},deletable:true,canAdd:true}
function circuit(kind,links={}){
  return {nodes:[{id:'p0',kind}],links:{...links,'t0.0':'p0','t1.0':'p0'},uid:1,
    pos:{phone:{p0:[12,34]},desk:{p0:[42,60]}}}
}
function swap(board,kind){
  assert.equal(swapPart(board,lesson,task,'p0',kind),null)
  assert.ok(validate(board,lesson))
}

test('tray replacement keeps sparse inputs, fan-out and positions, moving only wires that must move',()=>{
  const board=circuit('boolAnd',{'p0.1':'s1'})
  swap(board,'boolOr')
  assert.deepEqual(board,circuit('boolOr',{'p0.1':'s1'}))
  swap(board,'flip')
  assert.deepEqual(board,circuit('flip',{'p0.0':'s1'}))
  swap(board,'boolAnd')
  assert.deepEqual(board,circuit('boolAnd',{'p0.0':'s1'}))
  const sparse=circuit('assocN',{'p0.1':'s1','p0.2':'s2'})
  swap(sparse,'boolAnd')
  assert.deepEqual(sparse,circuit('boolAnd',{'p0.0':'s1','p0.1':'s2'}))
})

test('too few sockets or a locked starting card rejects the entire edit',()=>{
  const board=circuit('boolAnd',{'p0.0':'s0','p0.1':'s0'})
  const before=structuredClone(board)
  assert.match(swapPart(board,lesson,task,'p0','flip'),/2 根线.*1 个输入端口/)
  assert.match(swapPart(board,lesson,task,'p0','identity'),/没有输入端口/)
  const fixed={...lesson,deletable:false,start:before}
  assert.match(swapPart(board,fixed,task,'p0','boolOr'),/预置元件/)
  assert.deepEqual(board,before)
})

test('replacement protects the bound variable and discards only obsolete card metadata',()=>{
  const board=circuit('bind',{'p0.0':'l0'})
  for(const layout of Object.values(board.pos))layout.l0=[90,10]
  const before=structuredClone(board)
  assert.match(swapPart(board,lesson,task,'p0','flip'),/局部输入/)
  assert.deepEqual(board,before)
  delete board.links['p0.0']
  swap(board,'subst')
  assert.deepEqual(board,circuit('subst'))
  board.nodes[0].positions=[0,2]
  swap(board,'identity')
  assert.deepEqual(board,circuit('identity'))
})
