import {execFileSync} from 'node:child_process'
import {existsSync,readFileSync} from 'node:fs'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'

const project=fileURLToPath(new URL('.',import.meta.url))
const remote='refs/remotes/origin/main'
const placeholder='正在整理本次更新内容。'
function git(cwd,...args){
  return execFileSync('git',args,{cwd,encoding:'utf8',stdio:['ignore','pipe','pipe']}).trimEnd()
}

// The stamp itself is not a new edit. Still count real edits to index.html.
function edited(cwd){
  const status=git(cwd,'status','--porcelain','--','.',
    ':(exclude)dist/release.json',':(exclude)dist/changelog.json',':(exclude)dist/index.html')
  if(status)return true
  if(!git(cwd,'status','--porcelain','--','dist/index.html'))return false
  const strip=s=>s.replace(/ data-(release|version)="[^"]*"/g,'').trimEnd()
  const path=join(cwd,'dist/index.html')
  if(!existsSync(path))return true
  try{return strip(readFileSync(path,'utf8'))!==strip(git(cwd,'show','HEAD:dist/index.html'))}
  catch{return true}
}

// Only a reviewed batch can advance the minor version. Keep its decision
// through retries and CI stamping, then consume it at the push boundary.
export function changelog(snapshot,cwd=project){
  const entries=snapshot.entries.filter(e=>!e.pending)
  const draft=snapshot.entries.find(e=>e.pending)
  const base=entries[0]
  if(!base||entries.some(e=>!/^0\.\d+\.\d+$/.test(e.version)))throw Error('测试版号必须为 0.b.c')
  if(!existsSync(join(cwd,'.git')))return snapshot
  if(git(cwd,'rev-parse','--is-shallow-repository')==='true'){
    try{git(cwd,'cat-file','-e',base.commit+'^{commit}')}catch{return snapshot}
  }
  const lines=git(cwd,'log','--first-parent','--reverse','--format=%H%x09%cs',base.commit+'..HEAD')
  const commits=lines.split('\n').filter(Boolean).map(line=>{
    const [sha,date]=line.split('\t')
    return {sha,date}
  })
  // Use successful updates of origin/main only. Rejected pushes, retries
  // without new commits and gh-pages deployments do not close a batch.
  const pushes=new Map()
  if(commits.length&&git(cwd,'for-each-ref','--format=%(refname)',remote)===remote){
    const tip=git(cwd,'rev-parse',remote)
    const refs=git(cwd,'reflog','show','--date=short','--format=%H%x09%gD%x09%gs',remote)
    pushes.set(tip,undefined)
    for(const line of refs.split('\n')){
      const [sha,ref,action]=line.split('\t')
      if(action==='update by push')pushes.set(sha,ref.match(/\d{4}-\d{2}-\d{2}/)?.[0])
    }
  }
  // An explicitly requested same-version repair closes at its own push.
  if(base.republish){
    if(!commits.length||!pushes.has(commits[0].sha))return {entries}
    const {republish,...published}=base
    entries[0]={...published,commit:commits.shift().sha}
  }
  let batch=[]
  function record(published){
    const last=batch.at(-1)
    const previous=entries[0]
    const notes=previous===base?draft:null
    const [,minor,patch]=previous.version.split('.').map(Number)
    const count=Math.max(1,batch.length)
    const advance=notes?.minor===true
    // Commit subjects are internal. Player-facing summaries are reviewed per push.
    entries.unshift({
      version:advance?`0.${minor+1}.${count-1}`:`0.${minor}.${patch+count}`,
      date:pushes.get(last?.sha)||last?.date||notes?.date||new Date().toLocaleDateString('sv-SE'),
      ...(published?{commit:last.sha}:{pending:true}),
      ...(!published&&advance?{minor:true}:{}),
      changes:notes?.changes??[placeholder]
    })
    batch=[]
  }
  for(const commit of commits){
    batch.push(commit)
    if(pushes.has(commit.sha))record(true)
  }
  if(batch.length||edited(cwd))record(false)
  return {entries}
}
