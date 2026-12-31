import assert from 'node:assert/strict'
import {mkdtempSync,readFileSync,rmSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import {route} from '../tools/course/route.mjs'
import {stagePages} from '../tools/pages.mjs'

const site=mkdtempSync(join(tmpdir(),'proof-pages-'))
const read=path=>readFileSync(path,'utf8')
try{
  stagePages(site)
  const {release}=JSON.parse(read(join(site,'release.json')))
  const html=read(join(site,'index.html'))
  const prefix='builds/'+release+'/'
  assert(html.includes("import('./"+prefix+"game.js')"))
  assert(html.includes("fetch('./"+prefix+"generated/course.json')"))
  for(const [,path] of html.matchAll(/(?:href|src)="([^"]+)"/g)){
    assert(path.startsWith(prefix),path)
    assert(read(join(site,path)).length)
  }
  const build=join(site,prefix)
  assert(html.includes('<h1 id="startup-title">'+read(join(build,'assets/icon.svg')).trim()))
  assert(html.includes('rel="apple-touch-icon" sizes="180x180" href="'+prefix+'assets/apple-touch-icon.png"'))
  const png=readFileSync(join(build,'assets','apple-touch-icon.png'))
  assert.deepEqual([png.readUInt32BE(16),png.readUInt32BE(20)],[180,180])
  const seen=new Set(),deferred=new Set()
  function checkModule(path){
    if(seen.has(path))return
    seen.add(path)
    const js=read(path)
    for(const [,file] of js.matchAll(/import\(['"]([^'"]+\.js)['"]\)/g))
      deferred.add(join(path,'..',file))
    for(const [,file] of js.matchAll(/(?:from|import)\s+['"]([^'"]+\.js)['"]/g))
      checkModule(join(path,'..',file))
  }
  checkModule(join(build,'game.js'))
  assert(seen.has(join(build,'course/session.js')))
  const preloads=Array.from(html.matchAll(/rel="modulepreload" href="([^"]+)"/g),m=>join(site,m[1]))
  assert.deepEqual(preloads.sort(),[...seen].sort())
  for(const path of deferred)checkModule(path)
  const levels=route()
  assert.equal(read(join(build,'generated/course.json')),JSON.stringify(levels)+'\n')
  console.log(seen.size+' modules and '+levels.length+' levels staged under '+prefix)
}finally{rmSync(site,{recursive:true,force:true})}
