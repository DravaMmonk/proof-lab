import {checkRelease} from './verification-inputs.mjs'
checkRelease()
// Run before deploying the static directory. Identical builds keep their release ID.
import {createHash} from 'node:crypto'
import {readdirSync,readFileSync,writeFileSync} from 'node:fs'
const digest=createHash('sha256')
function scan(dir){
  for(const entry of readdirSync(dir,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name,'en'))){
    const path=dir+'/'+entry.name
    if(entry.isDirectory()){scan(path);continue}
    if(path==='dist/release.json'||path.endsWith('.zip'))continue
    const bytes=path==='dist/index.html'?readFileSync(path,'utf8').replace(/data-release="[a-f0-9]*"/,'data-release=""'):readFileSync(path)
    digest.update(path+'\0').update(bytes).update('\0')
  }
}
scan('dist')
const release=digest.digest('hex').slice(0,20)
const page=readFileSync('dist/index.html','utf8')
if(!page.includes('data-release='))throw Error('Missing release marker')
writeFileSync('dist/index.html',page.replace(/data-release="[a-f0-9]*"/,'data-release="'+release+'"'))
writeFileSync('dist/release.json',JSON.stringify({release})+'\n')
