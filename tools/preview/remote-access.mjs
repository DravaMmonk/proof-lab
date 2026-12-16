import {handle} from './preview.mjs'

const scanAgain=`<!doctype html><html lang="zh-CN">
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>证明完毕 · 请重新扫码</title>
<style>body{color-scheme:light dark;font:17px/1.7 system-ui;max-width:28em;margin:15vh auto;padding:0 24px}h1{font-size:1.4em}</style>
<h1>请重新扫码打开预览</h1>
<p>这个浏览器还未获得访问权限，或上次预览已经结束。</p>
<p>请用手机扫描 Mac 上当前的预览二维码，在同一浏览器中打开。单独复制 /phone 地址无法授权。</p></html>`

export function remoteAccess(key,probe){
  const cookie='__Host-preview='+key
  return (req,res)=>{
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
      res.writeHead(404,{'Content-Type':'text/html; charset=utf-8','X-Content-Type-Options':'nosniff'})
      return res.end(req.method==='HEAD'?undefined:scanAgain)
    }
    return handle(req,res)
  }
}
