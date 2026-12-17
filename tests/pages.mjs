import assert from 'node:assert/strict'
import {mkdtempSync,readFileSync,rmSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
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
  assert(html.includes('rel="apple-touch-icon" sizes="180x180" href="'+prefix+'assets/apple-touch-icon.png"'))
  const png=readFileSync(join(build,'assets','apple-touch-icon.png'))
  assert.deepEqual([png.readUInt32BE(16),png.readUInt32BE(20)],[180,180])
  const seen=new Set()
  function checkModule(path){
    if(seen.has(path))return
    seen.add(path)
    const js=read(path)
    for(const [,file] of js.matchAll(/(?:from |import\()'([^']+\.js)'/g))
      checkModule(join(path,'..',file))
  }
  checkModule(join(build,'game.js'))
  assert(seen.has(join(build,'course/session.js')))
  const levels=JSON.parse(read('dist/levels/index.json'))
  assert.deepEqual(JSON.parse(read(join(build,'generated/course.json'))),
    levels.map(file=>JSON.parse(read('dist/levels/'+file))))
  console.log(seen.size+' modules and '+levels.length+' levels staged under '+prefix)
}finally{rmSync(site,{recursive:true,force:true})}
