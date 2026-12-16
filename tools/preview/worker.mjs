// Only forward preview reads to the single service bound to this Worker.
export default {
  async fetch(request,env){
    if(!['GET','HEAD'].includes(request.method))return new Response(null,{status:405})
    const {pathname,search}=new URL(request.url)
    const headers=new Headers()
    const cookie=request.headers.get('Cookie')?.match(/(?:^|;\s*)__Host-preview=[\w-]+/)?.[0].replace(/^;\s*/,'')
    if(cookie)headers.set('Cookie',cookie)
    try{
      return await env.PREVIEW.fetch('http://preview.internal'+pathname+search,{
        method:request.method,headers,redirect:'manual'
      })
    }catch{
      return new Response('远程预览未连接。请在 Mac 上启动 remote-preview.command。',{
        status:503,headers:{'Cache-Control':'no-store','Content-Type':'text/plain; charset=utf-8'}
      })
    }
  }
}
