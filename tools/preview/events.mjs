import {watch} from 'node:fs'
import {buildRelease} from '../../stamp.mjs'

const clients=new Set()
let watcher,timer,heartbeat

function publish(targets=clients){
  try{
    const {release}=JSON.parse(buildRelease()['release.json'])
    for(const client of targets)client.write('data: '+release+'\n\n')
  }catch(error){
    // A multi-file save can temporarily leave the course incomplete.
    console.warn(error.message)
  }
}

export function subscribe(root,res){
  res.writeHead(200,{'Content-Type':'text/event-stream','Cache-Control':'no-store, no-transform'})
  res.write('retry: 2000\n\n')
  if(!watcher){
    watcher=watch(root,{recursive:true},()=>{
      clearTimeout(timer)
      timer=setTimeout(publish,400)
    })
    heartbeat=setInterval(()=>{
      for(const client of clients)client.write(': keepalive\n\n')
    },20000)
  }
  clients.add(res)
  res.on('close',()=>{
    clients.delete(res)
    if(clients.size)return
    watcher.close()
    watcher=null
    clearTimeout(timer)
    clearInterval(heartbeat)
  })
  publish([res])
}
