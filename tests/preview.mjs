import {remoteAccess} from '../tools/preview/remote-access.mjs'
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
  for(const path of ['','phone','desktop']){
    const page=await read(path)
    assert(page.includes('<meta name="apple-mobile-web-app-title" content="证明完毕">'))
    assert(page.includes('<link rel="apple-touch-icon" sizes="180x180" href="/mobile/assets/apple-touch-icon.png">'))
  }
  const icon=await fetch('http://127.0.0.1:'+server.address().port+'/mobile/assets/apple-touch-icon.png')
  assert.equal(icon.headers.get('content-type'),'image/png')
  assert.equal(icon.status,200)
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

const invite={code:'test-invite',until:Date.now()+60000}
const remote=createServer(remoteAccess('test-session','test-probe',invite)).listen(0,'127.0.0.1')
await once(remote,'listening')
try{
  const url='http://127.0.0.1:'+remote.address().port
  for(const path of ['/phone','/old-session','/mobile/']){
    const response=await fetch(url+path,{headers:{Cookie:'__Host-preview=expired'}})
    assert.equal(response.status,404)
    assert.equal(response.headers.get('cache-control'),'no-store')
    assert.match(response.headers.get('content-type'),/text\/html/)
    const html=await response.text()
    assert.match(html,/请重新扫码/)
    assert(!html.includes('test-session'))
  }
  const temporary=await fetch(url+'/test-invite',{redirect:'manual'})
  assert.equal(temporary.status,303)
  const guest=temporary.headers.get('set-cookie').split(';')[0]
  assert(!guest.includes('test-session'))
  invite.until=0
  assert.equal((await fetch(url+'/test-invite',{redirect:'manual'})).status,404)
  assert.equal((await fetch(url+'/phone',{headers:{Cookie:guest}})).status,200)
  const link=await fetch(url+'/test-session',{redirect:'manual'})
  assert.equal(link.status,303)
  assert.equal(link.headers.get('location'),'/phone')
  assert.match(link.headers.get('set-cookie'),/Secure; HttpOnly; SameSite=Lax; Path=\/; Max-Age=86400/)
  const cookie=link.headers.get('set-cookie').split(';')[0]
  const view=await fetch(url+'/phone',{headers:{Cookie:cookie}})
  assert.equal(view.status,200)
  assert.match(await view.text(),/id="mobile"/)
}finally{
  remote.close()
}
