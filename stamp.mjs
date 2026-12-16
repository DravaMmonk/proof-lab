import {checkRelease} from './tools/verification/verification-inputs.mjs'
import {changelog} from './versions.mjs'
import {createHash} from 'node:crypto'
import {existsSync,readdirSync,readFileSync,writeFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'

const dist=new URL('./dist/',import.meta.url)
const read=name=>readFileSync(new URL(name,dist),'utf8')

// Shared by static builds and the LAN preview. Never write to the checkout
// while serving a request. Hash the generated log, not the prior snapshot.
export function buildRelease(){
  const log=changelog(JSON.parse(read('changelog.json')))
  const version=log.entries[0].version
  const json=JSON.stringify(log,null,2)+'\n'
  const html=read('index.html').replace(/data-release="[a-f0-9]*"/,'data-release=""')
    .replace(/data-version="[^"]*"/,'data-version="'+version+'"')
  if(!html.includes('data-release=""')||!html.includes('data-version='))throw Error('Missing release marker')
  const bundle='generated/course.json'
  const configs=JSON.parse(read('levels/index.json')).map(file=>JSON.parse(read('levels/'+file)))
  const course=JSON.stringify(configs)+'\n'
  const digest=createHash('sha256')
  function scan(dir){
    for(const entry of readdirSync(new URL(dir,dist),{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name,'en'))){
      const path=dir+entry.name
      if(entry.isDirectory()){scan(path+'/');continue}
      if(path===bundle||path==='release.json'||path.endsWith('.zip'))continue
      const bytes=path==='index.html'?html:path==='changelog.json'?json:readFileSync(new URL(path,dist))
      digest.update('dist/'+path+'\0').update(bytes).update('\0')
    }
  }
  scan('')
  digest.update(course)
  const release=digest.digest('hex').slice(0,20)
  return {
    [bundle]:course,
    'changelog.json':json,
    'index.html':html.replace('data-release=""','data-release="'+release+'"'),
    'release.json':JSON.stringify({release,version})+'\n'
  }
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  checkRelease()
  for(const [name,content] of Object.entries(buildRelease())){
    if(!existsSync(new URL(name,dist))||content!==read(name))writeFileSync(new URL(name,dist),content)
  }
}
