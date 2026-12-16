// Stage a static site without changing the working copy or rewriting JS imports.
import {cpSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'

export function stagePages(target){
  const {release}=JSON.parse(readFileSync('dist/release.json'))
  const prefix='builds/'+release+'/'
  const html=readFileSync('dist/index.html','utf8')
    .replaceAll('href="styles/','href="'+prefix+'styles/')
    .replaceAll('href="assets/','href="'+prefix+'assets/')
    .replaceAll('src="assets/','src="'+prefix+'assets/')
    .replace("fetch('./generated/course.json')","fetch('./"+prefix+"generated/course.json')")
    .replace("import('./game.js')","import('./"+prefix+"game.js')")
  mkdirSync(target,{recursive:true})
  writeFileSync(join(target,'index.html'),html)
  for(const name of ['release.json','LICENSE.txt','changelog.json','generated'])
    cpSync('dist/'+name,join(target,name),{recursive:true})
  for(const name of ['assets','styles','board','core','course','developer','ui','game.js','changelog.json','generated/course.json'])
    cpSync('dist/'+name,join(target,prefix,name),{recursive:true})
}
if(process.argv[1]===fileURLToPath(import.meta.url))stagePages(process.argv[2])
