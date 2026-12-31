import {icon} from '../assets/art.js'
import {$} from './dom.js'
import {workspace} from '../board/workspace.js'
import {session,storeFailed} from '../course/session.js'

const gameVersion=document.documentElement.dataset.version
// Only check a small same-origin manifest. A failed check never interrupts play.
function watchRelease(){
  const current=document.documentElement.dataset.release
  let checking=false,skipped='',pending='',lastCheck=-Infinity
  const banner=document.createElement('dialog')
  banner.className='play-dialog update-notice bottom-sheet'
  banner.setAttribute('aria-labelledby','update-title')
  banner.setAttribute('closedby','none')
  banner.innerHTML='<div><header><h2 id="update-title">有新版本</h2></header><section><p>刷新后即可使用最新版本。</p><div class="dialog-actions"><button type="button" class="btn">'+icon('close')+'<span>忽略</span></button><button type="button" class="btn is-primary">'+icon('reset')+'<span>刷新</span></button></div></section></div>'
  banner.addEventListener('cancel',e=>e.preventDefault())
  banner.addEventListener('keydown',e=>{if(e.key==='Escape'){e.preventDefault();e.stopPropagation()}})
  const [later,reload]=banner.querySelectorAll('button')
  later.onclick=()=>{skipped=pending;banner.close()}
  reload.onclick=()=>{
    // Edits are saved as they happen. Avoid overwriting a newer save from another tab.
    if(storeFailed&&!window.confirm('进度未能保存，刷新可能丢失当前方案。仍要刷新吗？'))return
    const url=new URL(location.href)
    url.searchParams.set('release',pending)
    location.replace(url)
  }
  async function check(){
    if(document.hidden||checking||banner.open||performance.now()-lastCheck<5000)return
    checking=true
    lastCheck=performance.now()
    const controller=new AbortController()
    const timeout=setTimeout(()=>controller.abort(),10000)
    try{
      const res=await fetch('./release.json',{cache:'no-store',signal:controller.signal})
      if(!res.ok)return
      const {release,version}=await res.json()
      if(typeof release!=='string'||!/^[0-9a-f]{20}$/.test(release))return
      if(release===current||release===skipped||document.hidden||session.busy||workspace.gesture||
          workspace.map.traveling||document.querySelector('dialog[open]'))return
      pending=release
      banner.querySelector('h2').textContent=/^0\.\d+\.\d+$/.test(version)&&version!==gameVersion
        ?'发现新版本 v'+version:'有新版本'
      document.body.append(banner)
      banner.showModal()
    }catch{}finally{clearTimeout(timeout);checking=false}
  }
  setInterval(check,60000)
  document.addEventListener('visibilitychange',check)
  window.addEventListener('pageshow',check)
  window.addEventListener('online',check)
  check()
}

export {gameVersion,watchRelease}
