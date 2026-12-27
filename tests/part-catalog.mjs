import test from 'node:test'
import assert from 'node:assert/strict'
import {parts} from '../dist/core/components.js'
import {topics,catalogEntries,catalogGroups} from '../dist/ui/part-catalog.js'

const entries=catalogEntries(Object.keys(parts).map(kind=>({kind})),{},{parts:new Map()})
const keys=groups=>groups.flatMap(([,items])=>items.map(i=>i.kind))
const search=query=>keys(catalogGroups(entries,{query}))

test('each part has one topic and can be found by its displayed name',()=>{
  assert.deepEqual(Object.values(topics).flat().sort(),Object.keys(parts).sort())
  assert.deepEqual(search(''),Object.values(topics).flat())
  for(const {kind,def} of entries)assert.equal(search(def[0])[0],kind)
})
test('lookup includes notation, aliases, multiple words and local abstractions',()=>{
  for(const kind of ['pAnd','left','right','pair']){
    assert(search('合取').includes(kind))
    assert(search('∧').includes(kind))
  }
  assert(search('假设').includes('bind'))
  assert(search('逻辑 取左').includes('left'))
  assert(search('<=').includes('leChain'))
  assert(search('->').includes('pIf'))
  assert(search('<->').includes('pIff'))
  assert(search('↔︎').includes('iffChain'))
  assert(search('当且仅当').includes('iffChain'))
  assert.deepEqual(search('未收录的名称'),[])
  const local=catalogEntries([{kind:'bind1'}],{given:[{},{term:'b',type:'Bool'}]},{parts:new Map()})
  assert.deepEqual(keys(catalogGroups(local,{query:'抽象 b'})),['bind1'])
})
test('source, lesson number and availability filters preserve the given inventory',()=>{
  const items=[{kind:'app'},{kind:'left',reason:'本关限制使用'},{kind:'right'}]
  const entry={task:{taskKind:'proof'},level:{number:'4-5',name:'从合取中取证'}}
  const lib={parts:new Map([['left',entry],['right',{...entry,reference:true}]])}
  const list=catalogEntries(items,{},lib)
  const find=filters=>keys(catalogGroups(list,filters))
  assert.deepEqual(find({source:'basic'}),['app'])
  assert.deepEqual(find({source:'earned'}),['left'])
  assert.deepEqual(find({source:'proof',query:'4-5',usable:true}),['right'])
  assert.deepEqual(find({source:'earned',usable:true}),[])
  assert.deepEqual(find({query:'从合取中取证'}),['right','left'])
  assert.deepEqual(find({query:'逆否'}),[])
})
