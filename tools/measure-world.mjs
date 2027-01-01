// Capture the opening layouts offline. The published game never mounts a
// second editor or inspects the reference solution to draw an unopened task.
import {createRequire} from 'node:module'
import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
import {createServer} from 'node:http'
import {mkdtemp,rm,writeFile} from 'node:fs/promises'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {handle} from './preview/preview.mjs'

async function measure(){
  const {session,lessons,data}=await import('./course/session.js')
  const {withLibrary,buildLibrary}=await import('./course/library.js')
  const {workspace}=await import('./board/workspace.js')
  const {render,resetPanels}=await import('./board/board.js')
  const {position}=await import('./board/layout.js')
  const {closeAll}=await import('./ui/dialogs.js')
  closeAll()
  await document.fonts.ready
  data.developer=data.open=true
  session.library=buildLibrary(lessons,data)
  const entries=[]
  for(const [at,level] of lessons.entries())for(const [taskIndex,base] of level.tasks.entries()){
    const lesson={...level,...withLibrary(base,data,session.library)}
    const board=structuredClone(base.start),group={index:0,saves:[{board,name:'Opening'}]}
    Object.assign(session,{at,taskIndex,lesson,task:lesson.cases[0],caseIndex:0,board,group,checked:false})
    workspace.phoneCasesOpen=false
    resetPanels(true)
    if(!render(true,true))throw Error('Cannot measure '+base.id)
    const boxes={}
    for(const el of document.querySelectorAll('#pieces .node')){
      const id=el.dataset.id
      boxes[id]=[...position(id),el.offsetWidth,el.offsetHeight]
    }
    entries.push([level.id+'@'+base.taskId,boxes])
  }
  return entries
}

const temp=await mkdtemp(join(tmpdir(),'proof-layout-'))
const preview=createServer(handle)
await new Promise(resolve=>preview.listen(0,'127.0.0.1',resolve))
const url='http://127.0.0.1:'+preview.address().port+'/desk/'
async function run(...args){
  const {stdout}=await promisify(execFile)(process.env.PLAYWRIGHT_CLI||'playwright-cli',
    ['--session=measure-'+process.pid,'--raw',...args],{cwd:temp,maxBuffer:4000000})
  return stdout
}
// Use the same browser as the interaction checks when explicitly supplied.
let browser,page
async function capture(width,height){
  if(page){
    await page.setViewportSize({width,height})
    await page.waitForSelector('#pieces .node')
    await page.waitForTimeout(250)
    return page.evaluate(measure)
  }
  await run('resize',String(width),String(height))
  const result=await run('run-code',`async page=>{
    await page.waitForSelector('#pieces .node')
    await page.waitForTimeout(250)
    return page.evaluate(${measure})
  }`)
  if(!result.startsWith('['))throw Error(result.slice(0,800))
  return JSON.parse(result)
}
try{
  if(process.env.PROOF_BROWSER_PATH){
    const {chromium}=createRequire(import.meta.url)('playwright')
    browser=await chromium.launch({executablePath:process.env.PROOF_BROWSER_PATH})
    page=await browser.newPage({viewport:{width:1366,height:768}})
    page.on('pageerror',console.error)
    await page.goto(url)
  }else await run('open',url)
  const sizes=new Map()
  for(const [w,h] of [[1366,768],[390,844]]){
    const rows=await capture(w,h)
    console.log(w,h,rows.length,'opening layouts')
    for(const [id,boxes] of rows){
      if(!sizes.has(id))sizes.set(id,[])
      sizes.get(id).push(boxes)
    }
  }
  const records=[...sizes].map(([id,value])=>'  '+JSON.stringify(id)+':'+JSON.stringify(value))
  await writeFile(new URL('./course/atlas-boxes.json',import.meta.url),'{\n'+records.join(',\n')+'\n}\n')
}finally{
  preview.close()
  if(browser)await browser.close()
  else if(!process.env.PROOF_BROWSER_PATH)await run('close')
  await rm(temp,{recursive:true})
}
