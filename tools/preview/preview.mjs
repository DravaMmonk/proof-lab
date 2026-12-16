import {subscribe} from './events.mjs'
import {buildRelease} from '../../stamp.mjs'
import {createServer} from 'node:http'
import {networkInterfaces} from 'node:os'
import {readFile,realpath} from 'node:fs/promises'
import {fileURLToPath} from 'node:url'
import {extname,resolve,sep} from 'node:path'
import {spawn} from 'node:child_process'

const root=await realpath(fileURLToPath(new URL('../../dist/',import.meta.url)))
const types={'.html':'text/html; charset=utf-8','.css':'text/css','.js':'text/javascript','.json':'application/json','.svg':'image/svg+xml','.woff2':'font/woff2','.woff':'font/woff','.png':'image/png','.zip':'application/zip','.lean':'text/plain','.txt':'text/plain'}
export async function handle(req,res){
  function send(status,body='',type='text/plain'){
    res.writeHead(status,{'Content-Type':type,'Cache-Control':'no-store','X-Content-Type-Options':'nosniff','X-Frame-Options':'SAMEORIGIN'})
    res.end(req.method==='HEAD'?undefined:body)
  }
  if(!['GET','HEAD'].includes(req.method))return send(405)
  try{
    const path=decodeURIComponent(req.url.split('?')[0])
    if(path==='/events'&&req.method==='GET')return subscribe(root,res)
    if(path==='/'||path==='/phone'||path==='/desktop')return send(200,await readFile(new URL('preview.html',import.meta.url)),types['.html'])
    const match=path.match(/^\/(desk|mobile)\/(.*)$/)
    if(!match)return send(404)
    const relative=match[2]||'index.html'
    if(relative==='ui/release.js')return send(200,await readFile(new URL('reload.js',import.meta.url)),types['.js'])
    const file=await realpath(resolve(root,relative))
    if(!file.startsWith(root+sep)||!types[extname(file)])return send(404)
    let data=['index.html','changelog.json','release.json','generated/course.json'].includes(relative)
      ?buildRelease()[relative]:await readFile(file)
    // Give each simultaneous playthrough its own local save, without changing dist.
    if(match[1]==='mobile'&&relative==='course/profiles.js')
      data=data.toString().replaceAll("'qed.","'preview.phone.qed.")
    send(200,data,types[extname(file)])
  }catch{send(404)}
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const ip=Object.entries(networkInterfaces()).filter(([name])=>/^en\d+$/.test(name))
    .flatMap(([,list])=>list).find(i=>i.family==='IPv4'&&!i.internal&&/^(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)/.test(i.address))?.address
  const port=8961
  // Tailscale Serve needs a stable loopback target independent of the LAN address.
  for(const host of ['127.0.0.1',ip].filter(Boolean)){
    const server=createServer(handle)
    server.on('error',e=>{console.error(e.message);process.exit(1)})
    server.listen(port,host,()=>{
      const url='http://'+host+':'+port
      console.log((host===ip?'局域网':'本机')+'  '+url+'/  手机竖屏  '+url+'/phone')
      if(host===(ip||'127.0.0.1')&&process.platform==='darwin')spawn('open',[url+'/']).on('error',()=>console.log('请在浏览器中打开上方地址'))
    })
  }
  console.log('请保持窗口开启。按 Control+C 停止预览。')
}
