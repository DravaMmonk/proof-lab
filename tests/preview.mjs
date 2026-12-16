import assert from 'node:assert/strict'
import {createServer} from 'node:http'
import {once} from 'node:events'
import {handle} from '../tools/preview/preview.mjs'

const server=createServer(handle).listen(0,'127.0.0.1')
await once(server,'listening')
async function read(path){
  const response=await fetch('http://127.0.0.1:'+server.address().port+'/'+path)
  assert.equal(response.status,200,path)
  return response.text()
}
try{
  const desktop=await read('desk/course/profiles.js')
  const mobile=await read('mobile/course/profiles.js')
  assert.match(desktop,/'qed\.profiles\.v1'/)
  assert.equal(mobile,desktop.replaceAll("'qed.","'preview.phone.qed."))
  const html=await read('desk/')
  const {release,version}=JSON.parse(await read('desk/release.json'))
  assert(html.includes('data-release="'+release+'"'))
  assert(html.includes('data-version="'+version+'"'))
  for(const view of ['desk','mobile']){
    const watcher=await read(view+'/ui/release.js')
    assert.match(watcher,/new EventSource/)
    assert.doesNotMatch(watcher,/showModal/)
  }
  const events=await fetch('http://127.0.0.1:'+server.address().port+'/events')
  assert.equal(events.headers.get('content-type'),'text/event-stream')
  const reader=events.body.pipeThrough(new TextDecoderStream()).getReader()
  try{
    let message=''
    while(!message.includes('data: ')){
      const {value,done}=await reader.read()
      assert(!done)
      message+=value
    }
    assert(message.includes('data: '+release))
  }finally{await reader.cancel()}
  for(const [,file] of html.matchAll(/(?:src|href)="([^"]+)"/g))await read('mobile/'+file)
  const levels=JSON.parse(await read('mobile/levels/index.json'))
  for(const file of levels)assert(JSON.parse(await read('mobile/levels/'+file)).id)
  console.log('Preview assets, course paths, release markers and separate profile keys passed.')
}finally{
  server.close()
}
