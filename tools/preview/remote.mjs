import {execFileSync,spawn} from 'node:child_process'
import {randomBytes} from 'node:crypto'
import {once} from 'node:events'
import {createServer} from 'node:http'
import {homedir} from 'node:os'
import {join} from 'node:path'
import {setTimeout as delay} from 'node:timers/promises'
import {handle} from './preview.mjs'

const key=randomBytes(24).toString('base64url')
const probe=randomBytes(16).toString('hex')
const cookie='__Host-preview='+key
const server=createServer((req,res)=>{
  res.setHeader('Cache-Control','no-store')
  res.setHeader('Referrer-Policy','no-referrer')
  if(req.url==='/ready'){
    res.writeHead(204,{'X-Preview':probe})
    return res.end()
  }
  if(req.url==='/'+key){
    res.writeHead(303,{'Set-Cookie':cookie+'; Secure; HttpOnly; SameSite=Lax; Path=/',Location:'/phone'})
    return res.end()
  }
  if(!req.headers.cookie?.split(/;\s*/).includes(cookie)){
    res.writeHead(404)
    return res.end()
  }
  return handle(req,res)
})

// Keep the QR display off the tunnel, even when the LAN preview is already running.
const page='http://127.0.0.1:8962'
let url,png
const display=createServer((req,res)=>{
  if(req.headers.host!==new URL(page).host||req.url!=='/'){
    res.writeHead(404)
    return res.end()
  }
  res.setHeader('X-Proof-Lab','remote-preview')
  if(!url){
    res.writeHead(202,{'Content-Type':'text/plain; charset=utf-8'})
    return res.end('正在连接 Cloudflare，请查看启动预览的终端窗口。')
  }
  res.writeHead(200,{'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-store'})
  res.end(`<!doctype html><html lang="zh-CN"><meta charset="utf-8"><title>证明完毕 · 远程预览</title>
    <style>body{font:17px system-ui;text-align:center;background:#f5f5ef;color:#163830;margin:6vh auto}
    img{width:min(54vh,90vw);border-radius:20px}p{line-height:1.7}a{color:inherit}</style>
    <h1>证明完毕</h1><p>用 iPhone 相机扫码，打开手机预览</p>
    <img alt="手机预览二维码" src="data:image/png;base64,${png}">
    <p><a href="${url}" rel="noreferrer">打开预览</a> · 持码者可访问，请勿公开分享<br>保持终端开启，按 Control+C 停止预览</p></html>`)
})
function showCode(link){
  png=execFileSync('qrencode',['-s','10','-o','-',link]).toString('base64')
  url=link
  console.log('二维码页面  '+page+'\n手机链接  '+url+'\n请勿公开分享。按 Control+C 停止预览。')
  spawn('open',[page])
}

display.listen(8962,'127.0.0.1')
try{
  await once(display,'listening')
}catch(error){
  if(error.code!=='EADDRINUSE')throw error
  const existing=await fetch(page,{method:'HEAD',redirect:'error',signal:AbortSignal.timeout(2000)})
  if(existing.headers.get('X-Proof-Lab')!=='remote-preview')throw error
  if(existing.status===200)execFileSync('open',[page])
  else console.log('已有远程预览正在连接，请查看原终端窗口，无需重复启动。')
  process.exit(0)
}

const host='https://proof-lab-preview.rough-queen-3993.workers.dev'
const token=join(homedir(),'.cloudflared','proof-lab-preview.token')
server.listen(8963,'127.0.0.1')
await once(server,'listening')
console.log('正在连接 Cloudflare 固定隧道…')
const tunnel=spawn('cloudflared',['tunnel','--loglevel','warn','run','--token-file',token],{stdio:'inherit'})
for(const signal of ['SIGINT','SIGTERM','SIGHUP'])process.on(signal,()=>process.exit(0))
process.on('exit',()=>tunnel.kill())
tunnel.on('error',error=>{console.error(error.message);process.exit(1)})
tunnel.on('close',(code,signal)=>{
  console.error('Cloudflare 隧道已关闭。',signal??code)
  process.exit(1)
})
await checkAddress(host)

async function checkAddress(host){
  let reason
  const deadline=Date.now()+120000
  while(true){
    await delay(4000)
    try{
      const response=await fetch(host+'/ready',{signal:AbortSignal.timeout(5000),redirect:'error'})
      if(response.status===204&&response.headers.get('X-Preview')===probe)break
      reason='HTTP '+response.status
    }catch(error){reason=error.cause?.code||error.message}
    if(Date.now()>=deadline-4000){
      console.error('Cloudflare 固定地址暂不可用，请稍后重试。',reason)
      process.exit(1)
    }
  }
  showCode(host+'/'+key)
}
