// Served as ui/release.js only by the preview server.
import {workspace} from '../board/workspace.js'
import {session,storeFailed} from '../course/session.js'

export const gameVersion=document.documentElement.dataset.version

export function watchRelease(){
  const current=document.documentElement.dataset.release
  let stream,retry
  function refresh(){
    if(document.hidden||storeFailed||session.busy||workspace.gesture){
      retry=setTimeout(refresh,500)
      return
    }
    location.reload()
  }
  function connect(){
    if(document.hidden||stream)return
    stream=new EventSource('/events')
    stream.onmessage=({data})=>{
      if(data===current)return
      stream.close()
      refresh()
    }
  }
  function disconnect(){
    clearTimeout(retry)
    stream?.close()
    stream=null
  }
  document.addEventListener('visibilitychange',()=>document.hidden?disconnect():connect())
  window.addEventListener('pagehide',disconnect)
  window.addEventListener('pageshow',connect)
  connect()
}
