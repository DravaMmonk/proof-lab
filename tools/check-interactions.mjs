// Optional browser regression run. Use a new, isolated client and a loopback preview.
import assert from 'node:assert/strict'
import {createServer} from 'node:http'
import {createRequire} from 'node:module'
import {handle} from './preview/preview.mjs'

const engine=process.argv[2]||'chromium'
assert(['chromium','webkit'].includes(engine))
const playwright=createRequire(import.meta.url)('playwright')
const browser=await playwright[engine].launch({executablePath:process.env.PROOF_BROWSER_PATH})
const server=createServer(handle)
const url=()=>'http://127.0.0.1:'+server.address().port+'/desk/'
const phone={width:440,height:956}
let page
const errors=[]
const first=selector=>page.locator(selector).first()
const tap=command=>first('[data-do="'+command+'"]').tap()
const visible=selector=>first(selector).waitFor({state:'visible'})
const intro=()=>visible('dialog.preface[open]')
const frames=()=>page.evaluate(()=>new Promise(done=>requestAnimationFrame(()=>requestAnimationFrame(()=>done()))))
async function center(selector){
  const {x,y,width,height}=await first(selector).boundingBox()
  return {x:x+width/2,y:y+height/2}
}
async function startup(){
  page=await browser.newPage({viewport:{width:320,height:520},isMobile:true,hasTouch:true,reducedMotion:'reduce'})
  page.on('pageerror',error=>errors.push(error.message))
  const requests=new Set()
  const duplicates=[]
  page.on('request',request=>{
    const path=new URL(request.url()).pathname
    if(!/\.(js|json|css|woff2)$/.test(path))return
    if(requests.has(path))duplicates.push(path)
    requests.add(path)
  })
  const styles=Promise.withResolvers(),course=Promise.withResolvers()
  await page.route('**/styles/base.css',async route=>{
    await styles.promise
    await route.continue()
  })
  await page.route('**/generated/course.json',async route=>{
    await course.promise
    await route.fulfill({status:503})
  })
  await page.goto(url(),{waitUntil:'domcontentloaded'})
  const toggle=page.getByRole('switch',{name:'输入开关'})
  const output=first('#startup output b')
  // A stalled stylesheet must not block the first interactive frame.
  assert.equal(await output.textContent(),'真')
  await toggle.tap()
  assert.equal(await toggle.getAttribute('aria-checked'),'true')
  assert.equal(await output.textContent(),'假')
  styles.resolve()
  // The keyboard still works once the game handlers are listening.
  await page.waitForFunction(()=>document.querySelector('#startup progress')?.value===2)
  await toggle.press('Space')
  assert.equal(await toggle.getAttribute('aria-checked'),'false')
  assert.equal(await output.textContent(),'真')
  assert.equal(await page.evaluate(()=>localStorage.length),0)
  course.resolve()
  await visible('#startup-retry')
  assert.match(await first('#startup [role=status]').textContent(),/加载失败/)
  await page.unrouteAll()
  requests.clear()
  await first('#startup-retry').tap()
  await intro()
  assert.equal(await page.locator('#startup').count(),0)
  assert.equal(await first('#game').evaluate(el=>getComputedStyle(el).display),'grid')
  assert.deepEqual(duplicates,[])
  await page.close()
}
async function open(mobile){
  const viewport=mobile?phone:{width:1024,height:600}
  page=await browser.newPage({viewport,screen:viewport,hasTouch:true,isMobile:mobile,deviceScaleFactor:mobile?3:1})
  page.setDefaultTimeout(15000)
  page.on('pageerror',error=>errors.push(error.message))
  await page.route('**/*.css',async route=>{
    const response=await route.fetch()
    const body=(await response.text()).replace(/env\(safe-area-inset-top[^)]*\)/g,'62px')
      .replace(/env\(safe-area-inset-bottom[^)]*\)/g,'34px')
    await route.fulfill({response,body})
  })
  await page.addInitScript(()=>Object.defineProperty(navigator,'standalone',{value:true}))
  await page.goto(url())
  await intro()
  await page.evaluate(async()=>{
    await document.fonts.ready
    const course=await import('./course/session.js')
    const {session,lessons}=course
    const {workspace}=await import('./board/workspace.js')
    const {go}=await import('./board/board.js')
    const {position}=await import('./board/layout.js')
    const {closeAll}=await import('./ui/dialogs.js')
    const byId=id=>document.getElementById(id)
    const visit=(number,step)=>{
      course.data.developer=course.data.open=true
      go(lessons.findIndex(l=>l.number===number||l.id===number),false,step)
      if(session.lesson.number!==number&&session.lesson.id!==number)throw Error('Could not load '+number)
      closeAll()
    }
    const preview=()=>['left','top'].map(key=>parseFloat(byId('node-p0').style[key]))
    const overlaps=[]
    document.addEventListener('beforetoggle',e=>{
      if(e.newState==='open'&&e.target.matches('dialog.preface')&&
          (workspace.map.traveling||workspace.map.browsing||document.querySelector('.travel-layer,.travel-paper')))overlaps.push(session.lesson.number)
    },true)
    window.lab={session,workspace,visit,position,preview,byId,overlaps}
  })
}
async function rotate(landscape){
  await page.setViewportSize(landscape?{width:phone.height,height:phone.width}:phone)
  await first('#screen-notice').waitFor({state:landscape?'visible':'hidden'})
}
async function openingCards(){
  const placement=()=>page.evaluate(()=>{
    const bounds=selector=>document.querySelector(selector).getBoundingClientRect()
    const input=bounds('#node-s0'),output=bounds('#node-t0')
    // Short screens may fit the whole circuit at a different zoom.
    const {phone,camera}=lab.workspace
    const span=phone?output.top-input.top:output.left-input.left
    const clearance=phone?input.top-bounds('#tools .board-zoom').bottom:input.left-bounds('#board').left
    return {phone,clearance,top:input.top,span:span/camera.z}
  })
  const original=page.viewportSize()
  const start=await placement()
  await page.setViewportSize({...original,height:original.height+180})
  await frames()
  await visit('1-1')
  const tall=await placement()
  for(const {phone,clearance} of [start,tall]){
    if(phone)assert(clearance>=18&&clearance<35,'Unexpected space under the toolbar '+clearance)
    else assert(Math.abs(clearance-42)<1,'Unexpected left margin '+clearance)
  }
  if(!start.phone)assert(tall.top>start.top+60)
  assert(Math.abs(tall.span-start.span)<1)
  await page.setViewportSize(original)
  await frames()
  await visit('1-1')
}
async function profile(){
  await tap('close')
  const camera=await page.evaluate(()=>lab.workspace.camera)
  for(const action of ['settings','profiles','newProfile'])await tap(action)
  await page.fill('#name','新玩家')
  await page.setViewportSize({width:phone.width,height:480})
  await frames()
  await page.evaluate(()=>lab.byId('name').dispatchEvent(new KeyboardEvent('keydown',{key:'Enter',isComposing:true,bubbles:true})))
  assert(await first('#name').isVisible())
  assert(!await first('#screen-notice').isVisible())
  await page.keyboard.press('Enter')
  await page.setViewportSize(phone)
  await intro()
  await tap('close')
  await rotate(true)
  await rotate(false)
  await frames()
  assert.deepEqual(await page.evaluate(()=>lab.workspace.camera),camera)
}
async function pass(links){
  for(const [from,to] of links){
    await first('[data-port="s'+from+'"]').tap()
    await first('[data-port="t'+to+'.0"]').tap()
  }
  await tap('submit')
  await visible('dialog.success[open]')
  assert(!await page.evaluate(()=>lab.workspace.map.traveling||lab.workspace.map.browsing))
  await tap('continue')
  await page.keyboard.press('Enter')
}
async function onMap(view='local'){
  await page.waitForFunction(mode=>lab.byId('atlas').dataset.view===mode&&
    lab.workspace.map.browsing&&!lab.workspace.map.traveling,view)
  await frames()
  const counts=page.locator('#atlas-tools .progress-count')
  const values=await counts.allTextContents()
  assert.equal(values.length,2)
  assert.match(values[0],/^\d+\/406$/)
  assert.match(values[1],/^\d+\/52$/)
  assert.deepEqual(await counts.evaluateAll(keys=>keys.map(el=>el.querySelector('svg path')&&el.getAttribute('aria-label'))),
    ['通关 '+values[0],'摘星 '+values[1]])
  assert(await first('#atlas-tools').evaluate(bar=>bar.getBoundingClientRect().right<=innerWidth))
  assert(await page.locator('#atlas-tools .world-key,#tools [data-do="map"]').evaluateAll(keys=>
    keys.length>=3&&keys.every(key=>key.getAttribute('aria-label')&&key.querySelector('svg')&&
      !key.title&&!key.textContent)))
}
async function checkAtlasFootprint(){
  const result=await page.evaluate(()=>{
    const canvas=lab.byId('proof-map'),ctx=canvas.getContext('2d')
    const {width:w,height:h}=canvas
    const alpha=(x,y)=>ctx.getImageData(Math.floor(x*w),Math.floor(y*h),1,1).data[3]
    const bar=lab.byId('atlas-tools').getBoundingClientRect()
    return {
      center:alpha(.5,.5),corners:[.06,.94].flatMap(x=>[alpha(x,.06),alpha(x,.94)]),
      underBar:alpha(.5,bar.bottom/canvas.clientHeight),
      transform:getComputedStyle(canvas).transform,
      clear:[canvas,lab.byId('proof-light'),lab.byId('atlas-art')].every(el=>!el.style.opacity)
    }
  })
  assert(result.center>220)
  assert.deepEqual(result.corners,[0,0,0,0])
  assert.equal(result.underBar,0)
  assert.equal(result.transform,'none')
  assert(result.clear)
  await page.touchscreen.tap(12,page.viewportSize().height-12)
  await frames()
  assert(!await page.evaluate(()=>lab.workspace.map.traveling||!lab.workspace.map.browsing))
  assert(await first('#atlas-hint').isHidden())
}
async function inEditor(){
  await page.waitForFunction(()=>!lab.workspace.map.browsing&&!lab.workspace.map.traveling)
  await frames()
}
async function enterPreview(number){
  const {x,y}=await center('#map-faces [data-task="'+number+'"] .node')
  await page.touchscreen.tap(x,y)
}
async function dragMiddle(number,arrow){
  const {width,height}=page.viewportSize(),touch=width<height&&engine==='chromium'
  // The visible tasks can have very different sizes. Use the level
  // reached with one arrow as the reference for drag and snap.
  const offset=()=>first('#map-faces').evaluate(el=>{
    const {x,y}=el.getBoundingClientRect()
    return {x,y}
  })
  await page.emulateMedia({reducedMotion:'reduce'})
  await frames()
  await page.keyboard.press(arrow)
  await frames()
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),number)
  const reference=await offset()
  await page.keyboard.press('Home')
  await frames()
  await page.emulateMedia({reducedMotion:'no-preference'})
  await frames()
  const position=async()=>{
    const {x,y}=await offset()
    return {x:width/2+x-reference.x,y:height/2+y-reference.y}
  }
  const from=await position()
  const to={x:width/2+(width>height?22:0),y:height/2+(width<height?22:0)}
  const cdp=touch&&await page.context().newCDPSession(page)
  const send=(type,point)=>cdp.send('Input.dispatchTouchEvent',{type:'touch'+type,touchPoints:point?[point]:[]})
  if(touch){
    await send('Start',from)
    await send('Move',{x:(from.x+to.x)/2,y:(from.y+to.y)/2})
    await send('Move',to)
  }else{
    await page.mouse.move(from.x,from.y)
    await page.mouse.down()
    await page.mouse.move(to.x,to.y,{steps:8})
  }
  await frames()
  const p=await position(),gap=Math.hypot(p.x-width/2,p.y-height/2)
  assert(gap>1&&gap<20,'The held board should be attracted to the center, gap '+gap)
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),number)
  assert.equal(await page.locator('#map-faces .focused').count(),1)
  assert.equal(await first('#map-faces .focused').getAttribute('data-level'),number)
  assert(await page.locator('#map-faces .map-preview').evaluateAll(parts=>
    parts.every(p=>p.parentElement.dataset.level===p.dataset.task.split('.')[0])))
  if(touch){
    await send('End')
    await cdp.detach()
  }else await page.mouse.up()
  // Snapping is an interruptible pan. Only transitions into another
  // view set map.traveling, so wait for the visible circuit itself.
  const end=Date.now()+5000
  let settled
  do{
    await frames()
    settled=await position()
  }while(Math.hypot(settled.x-width/2,settled.y-height/2)>=2&&Date.now()<end)
  assert(Math.hypot(settled.x-width/2,settled.y-height/2)<2,number+' settled at '+JSON.stringify(settled))
  assert(await page.evaluate(()=>lab.workspace.map.browsing&&!lab.workspace.map.traveling))
}
async function pinchMaps(){
  // Playwright's touchscreen only supports taps. Chromium's touch
  // dispatcher lets the editor and map each own one complete pinch.
  const cdp=await page.context().newCDPSession(page)
  const dispatch=(type,d)=>cdp.send('Input.dispatchTouchEvent',{type:'touch'+type,touchPoints:d?
    [{x:220-d,y:492,id:1},{x:220+d,y:492,id:2}]:[]})
  const before=await page.evaluate(()=>lab.workspace.camera)
  for(const mode of ['local','world']){
    await dispatch('Start',116)
    for(let i=1;i<=8;i++)await dispatch('Move',116-i*9)
    assert(await first('#world-hint').isHidden())
    await dispatch('End',0)
    assert(await first('#atlas-hint').isHidden())
    await onMap(mode)
  }
  await cdp.detach()
  await checkAtlasFootprint()
  await page.touchscreen.tap(phone.width/2,phone.height/2)
  await onMap()
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),'57-7')
  await page.touchscreen.tap(phone.width/2,phone.height/2)
  assert.match(await first('#atlas-hint').innerText(),/尚未解锁/)
  assert.equal(await page.locator('#map-faces .node').count(),0)
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'1-1')
  await tap('atlas:return')
  await inEditor()
  assert.deepEqual(await page.evaluate(()=>lab.workspace.camera),before)
}
async function progression(){
  // The first fork now follows both tasks about propositions and proofs.
  for(const [links,number,step] of [
    [[[1,0],[2,2]],'1-2',0],
    [[[0,2],[1,0],[2,1]],'1-3',0]
  ]){
    await pass(links)
    await intro()
    assert.deepEqual(await page.evaluate(()=>[lab.session.lesson.number,lab.session.taskIndex]),[number,step])
    await tap('close')
  }
  await page.evaluate(()=>{
    const transfer=lab.transfer={frames:0,gap:0,duplicates:0}
    const center=el=>{
      const {x,y,width,height}=el.getBoundingClientRect()
      return [x+width/2,y+height/2]
    }
    function check(){
      const old=document.querySelector('.travel-layer')
      if(!old)return
      if(!lab.byId('screen-notice').open){
        transfer.frames++
        if(document.querySelector('.travel-card,.travel-wiring,.travel-layer [id]'))transfer.duplicates++
        for(const layer of [old,lab.byId('world')]){
          for(const anchor of layer.querySelectorAll('.port-anchor')){
            const [x,y]=center(anchor)
            const [u,v]=center(layer.querySelector('[data-port="'+anchor.dataset.socket+'"]'))
            transfer.gap=Math.max(transfer.gap,Math.hypot(x-u,y-v))
          }
        }
      }
      requestAnimationFrame(check)
    }
    const observer=new MutationObserver(()=>{
      if(!document.querySelector('.travel-layer'))return
      observer.disconnect()
      check()
    })
    observer.observe(lab.byId('board'),{childList:true})
  })
  await pass([[0,1],[1,2],[2,0]])
  assert(await page.evaluate(()=>!lab.workspace.map.browsing&&!!document.querySelector('.travel-layer')))
  await rotate(true)
  await frames()
  assert(await page.evaluate(()=>lab.workspace.map.traveling))
  assert.equal(await page.locator('dialog.preface[open]').count(),0)
  await rotate(false)
  await intro()
  assert.equal(await page.evaluate(()=>lab.session.taskIndex),1)
  assert(await first('#atlas').isHidden())
  await tap('close')
  await tap('task:0')
  await page.waitForFunction(()=>!!document.querySelector('.travel-layer'))
  await page.setViewportSize({...phone,height:phone.height-56})
  await frames()
  await page.setViewportSize(phone)
  await rotate(true)
  await frames()
  assert(await page.evaluate(()=>lab.workspace.map.traveling))
  await rotate(false)
  await inEditor()
  const transfer=await page.evaluate(()=>lab.transfer)
  assert(transfer.frames>2&&transfer.gap<.5&&!transfer.duplicates,JSON.stringify(transfer))
  assert.equal(await page.evaluate(()=>lab.session.taskIndex),0)
  await tap('task:1')
  await intro()
  await tap('close')
  await pass([[1,0],[0,1]])
  await onMap()
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'1-3')
  assert.equal(await page.locator('#map-faces :is([id],button,[tabindex],[data-do])').count(),0)
  assert(await first('#atlas-hint').isHidden())
  assert.equal(await page.locator('#atlas button:not(#atlas-tools button)').count(),0)
  const routes=await first('#announcement').textContent()
  assert.match(routes,/向左主线 2-1 函数应用与推理/)
  assert.match(routes,/向上支线 1-4 字母与数值的类型/)
  assert.equal(await first('#atlas').getAttribute('aria-label'),'1-3 命题与证明')
  for(const [i,label] of ['通关 3/406','摘星 0/52'].entries()){
    await page.locator('#atlas-tools .progress-count').nth(i).tap()
    await visible('.icon-tooltip[role=tooltip]')
    assert((await first('.icon-tooltip').textContent()).startsWith(label+' · '))
    assert(await first('.icon-tooltip').evaluate(el=>
      el.getBoundingClientRect().top>=lab.byId('atlas-tools').getBoundingClientRect().bottom))
    assert.equal(await first('#atlas').getAttribute('data-focus-level'),'1-3')
  }
  await enterPreview('1-4')
  await intro()
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'1-4')
  await tap('close')
  // Return to the same junction to check pan, zoom and direct entry.
  await page.evaluate(async()=>{
    const {lessons}=await import('./course/session.js')
    const {go}=await import('./board/board.js')
    const {closeAll}=await import('./ui/dialogs.js')
    go(lessons.findIndex(l=>l.number==='1-3'),false,1)
    closeAll()
  })
  await frames()
  await page.evaluate(()=>lab.workspace.map.open())
  await onMap()
  assert.equal(await page.locator('#map-faces .focused').count(),1)
  assert.equal(await page.locator('#map-faces .focused .map-preview').count(),2)
  await enterPreview('1-3.1')
  await inEditor()
  assert.deepEqual(await page.evaluate(()=>[lab.session.lesson.number,lab.session.taskIndex]),['1-3',1])
  await page.evaluate(()=>lab.workspace.map.open())
  await onMap()
  for(const target of ['1-4','2-1.1'])await visible('#map-faces [data-task="'+target+'"] .node')
  await dragMiddle('2-1','ArrowLeft')
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'1-3')
  await tap('atlas:full')
  await onMap('world')
  await tap('atlas:return')
  await onMap()
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),'2-1')
  await enterPreview('2-1.1')
  await intro()
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'2-1')
  await tap('close')
}
async function visit(number,step){
  await page.evaluate(([number,step])=>lab.visit(number,step),[number,step])
  await frames()
}
async function sources(){
  await visit('lab-drop')
  await page.evaluate(async()=>{
    const {showSource}=await import('./ui/origins.js')
    const {index,task}=lab.session.library.parts.get('halfRoot')
    showSource(index+'/'+task.taskId+'/halfRoot')
  })
  const dialog=first('dialog.source-sheet[open]')
  const panel=dialog.locator('.origin-index')
  await panel.locator('summary').tap()
  const rows=panel.locator(':scope > ol > li')
  assert(await rows.count()>=10)
  const link=rows.first().locator('.origin-cite').first()
  assert.match(await link.innerText(),/^#2 .+/)
  await link.tap()
  await frames()
  assert(await rows.nth(1).evaluate(el=>el===document.activeElement))
  assert(await dialog.locator('section').evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await rows.nth(1).locator('[data-do^="source:"]').tap()
  await visible('dialog.source-sheet[open] ~ dialog.source-sheet[open]')
  const sheets=page.locator('dialog.source-sheet[open]')
  assert.match(await sheets.last().locator('.sub').first().innerText(),/37-5/)
  await sheets.last().locator('.dialog-back').tap()
  await dialog.locator('.dialog-back').tap()
  assert.equal(await sheets.count(),0)
  assert.equal(await page.evaluate(()=>lab.session.lesson.id),'lab-drop')
}
async function singleLevel(){
  // Solving 3-1 with only its prerequisites complete opens just 3-2.
  await page.evaluate(async()=>{
    const {lessons,data}=await import('./course/session.js')
    const {recordTask}=await import('./course/progress.js')
    const {go,add,pick}=await import('./board/board.js')
    const {closeAll}=await import('./ui/dialogs.js')
    const index=lessons.findIndex(l=>l.number==='3-1')
    for(const i of lessons[index].ancestors)for(const task of lessons[i].tasks)
      recordTask(data,lessons[i],i,task,task.config.referenceAnswer,'Prerequisite')
    go(index)
    closeAll()
    add('app')
    for(const pin of ['s1','p1.0','s0','p1.1','p1','p0.1'])pick(pin)
  })
  await tap('submit')
  await visible('dialog.success[open]')
  await tap('close')
  await tap('summary')
  await tap('continue')
  assert(await page.evaluate(()=>!lab.workspace.map.browsing&&!!document.querySelector('.travel-layer')))
  await intro()
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'3-2')
  assert(await first('#atlas').isHidden())
  await page.reload()
  await intro()
  assert.match(await first('dialog.preface h2').innerText(),/3-2/)
}
async function move(){
  const cdp=engine==='chromium'&&await page.context().newCDPSession(page)
  const pointer=async(type,x,y)=>{
    if(cdp)return cdp.send('Input.dispatchTouchEvent',{type:'touch'+type,touchPoints:x==null?[]:[{x,y,id:1}]})
    if(x!=null)await page.mouse.move(x,y)
    if(type==='Start')await page.mouse.down()
    if(type==='Cancel')await page.keyboard.press('Escape')
    if(x==null)await page.mouse.up()
  }
  const before=await page.evaluate(()=>lab.position('p0'))
  for(const cancel of [true,false]){
    const {x,y}=await center('#node-p0 .node-head')
    await pointer('Start',x,y)
    if(!cancel)await visible('.type-row')
    await pointer('Move',x+46,y+16)
    await page.waitForFunction(()=>lab.workspace.gesture?.moved)
    assert(await page.evaluate(()=>{
      const depth=selector=>Number(getComputedStyle(document.querySelector(selector)).zIndex)
      return depth('#ports .moving')>depth('#pieces .moving')&&depth('#pieces .moving')>depth('#ports .port:not(.moving,.lifted)')
    }))
    assert.equal(await page.locator('.type-row').count(),0)
    await page.setViewportSize({...phone,height:phone.height-(cancel?56:0)})
    await frames()
    const firstX=await page.evaluate(()=>lab.preview()[0])
    await pointer('Move',x+60,y+32)
    await page.waitForFunction(firstX=>lab.preview()[0]!==firstX,firstX)
    const preview=await page.evaluate(()=>lab.preview())
    assert.deepEqual(await page.evaluate(()=>lab.position('p0')),before)
    assert.notDeepEqual(preview,before)
    await pointer(cancel?'Cancel':'End')
    await page.waitForFunction(()=>!lab.workspace.gesture)
    await frames()
    assert.equal(await page.locator('#world .moving').count(),0)
    assert.deepEqual(await page.evaluate(()=>lab.position('p0')),cancel?before:preview)
    assert.equal(await page.evaluate(()=>lab.session.undo.length),cancel?0:1)
  }
  await tap('undo')
  assert.deepEqual(await page.evaluate(()=>lab.position('p0')),before)
  await tap('redo')
  assert.notDeepEqual(await page.evaluate(()=>lab.position('p0')),before)
}
async function neighbors(){
  const shape=selector=>page.evaluate(selector=>{
    const nodes=Array.from(document.querySelectorAll(selector+' .node'))
    return nodes.map(n=>[n.innerText,n.offsetLeft,n.offsetTop,n.offsetWidth,n.offsetHeight])
  },selector)
  // Start with no measured cards for the destination in this viewport.
  await page.setViewportSize({width:320,height:520})
  for(const [number,from] of [['1-5',0],['2-5',2]]){
    await visit(number,from)
    await page.evaluate(dy=>{
      const {map,camera}=lab.workspace
      map.pan({camera:{...camera}},0,dy)
    },from?254:-340)
    await frames()
    const preview=await shape('.map-preview[data-task="'+number+'.2"]')
    await visit(number,1)
    assert.deepEqual(preview,await shape('#pieces'))
  }
  await page.setViewportSize(phone)
  await frames()
  await visit('2-3',1)
  // Leave an asymmetric circuit with a new lead, unmistakable from its opening.
  const gate=await center('#node-p1 .node-head')
  await page.mouse.move(gate.x,gate.y)
  await page.mouse.down()
  await page.mouse.move(gate.x+62,gate.y-12,{steps:6})
  await page.mouse.up()
  assert.equal(await page.evaluate(()=>lab.session.undo.length),1)
  await first('[data-port="l1"]').tap()
  await first('[data-port="p1.0"]').tap()
  const expected=await shape('#pieces')
  const wires=await page.locator('#wires .lead').count()
  assert.equal(wires,3)
  await visit('2-3',0)
  await move()
  const state=()=>page.evaluate(()=>[lab.session.taskIndex,lab.session.board,lab.session.undo.length,lab.workspace.camera])
  const before=await state()
  for(const cancel of [true,false]){
    const [x,y]=await page.evaluate(()=>{
      const board=lab.byId('board')
      for(let y=320;y<=460;y+=25)for(let x=14;x<=140;x+=20)if(document.elementFromPoint(x,y)===board)return [x,y]
    })
    await page.mouse.move(x,y)
    await page.mouse.down()
    await page.mouse.move(x,y-298,{steps:8})
    await visible('#world-hint')
    await page.waitForFunction(()=>['tools','mission','shelf','controls'].every(id=>getComputedStyle(lab.byId(id)).visibility==='hidden'))
    assert(await page.evaluate(()=>lab.byId('world-hint').getBoundingClientRect().bottom<lab.byId('board').getBoundingClientRect().top+60))
    const target='.map-preview[data-task="2-3.2"]'
    assert.deepEqual(await shape(target),expected)
    assert.equal(await page.locator(target+' .lead').count(),wires)
    assert.equal(await page.locator(target+' :is([id],button,[tabindex])').count(),0)
    assert.equal(await page.evaluate(()=>lab.session.taskIndex),0)
    if(cancel)await page.keyboard.press('Escape')
    else await page.evaluate(selector=>{
      const observer=new MutationObserver(()=>{
        if(!document.querySelector('.travel-layer'))return
        observer.disconnect()
        lab.stalePreview=!!lab.byId('neighbors').querySelector(selector)
      })
      observer.observe(lab.byId('board'),{childList:true})
    },target)
    await page.mouse.up()
    await visible('#controls')
    if(cancel)assert.deepEqual(await state(),before)
  }
  await intro()
  assert.equal(await page.evaluate(()=>lab.stalePreview),false)
  assert.equal(await page.evaluate(()=>lab.session.taskIndex),1)
  await tap('close')
  assert.deepEqual(await shape('#pieces'),expected)
  assert.equal(await page.locator('#wires .lead').count(),wires)

  // A reloaded draft has no cached measurements. This construction adds
  // a gate with two inputs and needs space for three different examples.
  await visit('3-2',1)
  await page.evaluate(async()=>{
    const {add,pick}=await import('./board/board.js')
    add('app')
    pick('s0')
    pick('p4.0')
    const {group}=lab.session
    group.saves[group.index].board=structuredClone(lab.session.board)
  })
  await frames()
  assert.equal(await page.evaluate(()=>lab.session.board.links['p4.0']),'s0')
  const saved=await shape('#pieces')
  await visit('3-2',0)
  await page.evaluate(()=>{
    const {map,camera}=lab.workspace
    map.pan({camera:{...camera}},0,-480)
  })
  await frames()
  assert.deepEqual(await shape('.map-preview[data-task="3-2.2"]'),saved)
  await page.evaluate(()=>lab.workspace.map.cancel())
}
async function recovery(){
  await visit('1-1',0)
  await page.evaluate(async()=>{
    const {edit}=await import('./board/board.js')
    const {settled}=await import('./board/layout.js')
    const next=structuredClone(lab.session.board)
    next.pos.phone=Object.fromEntries(Array.from(settled,([id,[x,y]])=>[id,[x,id.startsWith('t')?y+650:y]]))
    edit(next,false,null,{move:'t0'})
  })
  await frames()
  const bottom=await page.evaluate(async()=>(await import('./board/layout.js')).canvasArea().bottom)
  const state=()=>page.evaluate(()=>[lab.workspace.camera,lab.byId('world').style.transform,
    lab.byId('port-s1').getBoundingClientRect().top,lab.session.undo.length])
  const before=await state()
  for(const rotating of [true,false]){
    const {x,y}=await center('#node-s1')
    await page.mouse.move(x,y)
    await page.mouse.down()
    await page.mouse.move(24,bottom-9,{steps:8})
    await page.waitForFunction(y=>lab.workspace.camera.y<y-28,before[0].y)
    if(rotating){
      await rotate(true)
      await page.mouse.up()
      await rotate(false)
    }else{
      await page.evaluate(()=>{
        Object.defineProperty(document,'hidden',{configurable:true,value:true})
        lab.byId('board').style.display='none'
        document.dispatchEvent(new Event('visibilitychange'))
      })
      await page.mouse.up()
      await page.evaluate(()=>{
        delete document.hidden
        lab.byId('board').style.display=''
        document.dispatchEvent(new Event('visibilitychange'))
        window.dispatchEvent(new PageTransitionEvent('pageshow',{persisted:true}))
      })
    }
    await frames()
    assert.deepEqual(await state(),before)
  }
}
async function wireLayers(){
  await visit('lab-fixed-truth',1)
  await page.evaluate(async()=>{
    // Two wires end at the implication. The third crosses its face.
    const {edit,render}=await import('./board/board.js')
    const board=structuredClone(lab.session.lesson.config.referenceAnswer)
    board.links['t0.0']='p1'
    board.pos={desk:{p1:[-320,-70],p0:[0,-12],t0:[340,132]}}
    edit(board)
    render(true,true)
  })
  const stack=(selector,fraction)=>page.evaluate(([selector,fraction])=>{
    // Include the non-interactive SVG stroke in the browser's hit test.
    const path=document.querySelector(selector)
    const at=path.getPointAtLength(path.getTotalLength()*fraction).matrixTransform(path.getScreenCTM())
    path.style.pointerEvents='stroke'
    const hit=document.elementsFromPoint(at.x,at.y)
    path.style.removeProperty('pointer-events')
    return hit.filter(el=>el===path||el.matches('#pieces .node,#ports .port')).map(el=>el===path?'wire':el.id)
  },[selector,fraction])
  const through='#wires [data-input="t0.0"] .lead'
  const order=()=>page.locator('#wires .wire').evaluateAll(els=>els.map(el=>el.dataset.input))
  const original=await order()
  assert.deepEqual(await stack(through,.5),['wire','node-p0'])
  const resting=await first(through).getAttribute('d')
  const head=await center('#node-p0 .node-head')
  // Picking up an already selected card must still change its layer.
  await page.mouse.click(head.x,head.y)
  assert.deepEqual(await stack(through,.5),['wire','node-p0'])
  assert.equal(await page.locator('#moving-wires .wire').count(),0)
  await page.mouse.down()
  await page.mouse.move(head.x+20,head.y+42,{steps:6})
  assert.equal(await first(through).getAttribute('d'),resting)
  assert.deepEqual(await stack(through,.5),['node-p0','wire'])
  assert.deepEqual(await order(),['t0.0'])
  assert.equal(await page.locator('#moving-wires .lit').count(),2)
  const held='#moving-wires [data-input="p0.0"] .lead'
  assert.deepEqual((await stack(held,0)).slice(0,2),['port-p1','wire'])
  assert.deepEqual((await stack(held,1)).slice(0,3),['port-p0.0','wire','node-p0'])
  await page.keyboard.press('Escape')
  await page.mouse.up()
  assert.equal(await first(through).getAttribute('d'),resting)
  assert.equal(await page.locator('#moving-wires .wire,#ports .lifted').count(),0)
  assert.deepEqual(await stack(through,.5),['wire','node-p0'])
  await page.keyboard.press('Escape')
  await first('[data-port="p1"]').hover()
  assert.equal(await page.locator('#wires .lit').count(),3)
  assert.deepEqual(await stack(through,.5),['wire','node-p0'])
  const card=await center('#node-p0'),target=await center('[data-port="p0.1"]')
  await page.mouse.down()
  await page.mouse.move(card.x,card.y,{steps:5})
  assert.deepEqual(await stack('#wire-preview .halo',1),['wire','node-p0'])
  await page.mouse.move(target.x,target.y)
  assert.deepEqual(await stack('#wire-preview .halo',1).then(hit=>hit.slice(0,2)),['port-p0.1','wire'])
  await page.keyboard.press('Escape')
  await page.mouse.up()
  await page.mouse.move(card.x,card.y)
  assert.deepEqual(await order(),original)
  assert.equal(await page.locator('#wire-preview [d],#ports .snapped,#ports .armed').count(),0)
}
async function cases(){
  await visit('lab-negative-price')
  await page.evaluate(async()=>{
    const {preface}=await import('./ui/mission.js')
    preface()
  })
  const conditions=first('dialog.preface[open] .goal-conditions')
  await conditions.locator('summary').tap()
  assert.match(await conditions.innerText(),/倍率 < −1[\s\S]*倍率 × 倒数 = 1/)
  assert(await conditions.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await tap('close')
  await visit('lab-timer',1)
  await tap('cases')
  assert.deepEqual(await page.locator('#case-panel tr:last-child td').evaluateAll(cells=>
    cells.slice(0,7).map(cell=>cell.innerText.trim())),['2','1','0','2','1','0','2'])
  await tap('cases')
  await visit('s2-1-pred')
  await page.evaluate(async()=>{
    const {edit}=await import('./board/board.js')
    const board=structuredClone(lab.session.lesson.config.referenceAnswer)
    board.nodes.find(n=>n.id==='p2').kind='bind'
    edit(board,true)
  })
  if(await page.evaluate(()=>lab.workspace.trayOpen))await tap('tray')
  await tap('cases')
  await first('#case-panel td[data-do="sample:6"]').tap()
  assert.match(await first('#node-p0 .readout').innerText(),/uₙ₊₁ = n/)
  assert.match(await first('#node-p1 .readout').innerText(),/x ↦ \(y ↦ x\)/)
  const mission=first('#mission')
  const strip=async()=>page.screenshot({clip:await mission.boundingBox(),scale:'css'})
  await tap('case-replay')
  await visible('.case-bubble')
  // The whole board, including adjacent tasks and the animated canvas,
  // must be clipped out of the case strip throughout the replay.
  const behind=()=>mission.evaluate(el=>{
    const {x,y,width,height}=el.getBoundingClientRect()
    return document.elementsFromPoint(x+width/2,y+height-1).includes(lab.byId('board'))
  })
  assert.equal(await behind(),false)
  const before=await strip()
  const lit=await first('.case-lit').getAttribute('id')
  await page.waitForFunction(id=>document.querySelector('.case-lit')?.id!==id,lit)
  assert.equal(await behind(),false)
  assert(before.equals(await strip()),'Case strip changed between replay frames')
  await tap('case-replay')
  await first('#node-p0 .node-head').tap()
  await tap('inspect')
  const detail=first('dialog.part-detail[open]')
  assert.match(await detail.locator('.step-result').innerText(),/uₙ₊₁ = n[\s\S]*当前案例\s+n = 6\s+读数\s+5/)
  assert.match(await detail.locator('.step-input').last().innerText(),/x ↦ \(y ↦ x\)/)
  await detail.locator('[data-do="proof-step:p1"]').tap()
  assert.equal(await page.evaluate(()=>lab.workspace.sel),'p1')
  await tap('cases')
  assert.equal(await first('#board').evaluate(el=>getComputedStyle(el).clipPath),'none')
  await visit('2-1',1)
  await page.evaluate(async()=>{
    const {edit}=await import('./board/board.js')
    edit(structuredClone(lab.session.lesson.config.referenceAnswer),true)
  })
  if(await page.evaluate(()=>lab.workspace.trayOpen))await tap('tray')
  await first('#node-p0 .node-head').tap()
  await tap('inspect')
  assert.match(await detail.innerText(),/P ⇒ Q.*得到 P.*推出 Q/)
  await detail.locator('[data-do="proof-step:s1"]').tap()
  assert.equal(await page.evaluate(()=>lab.workspace.sel),'s1')
  await visit('lab-watch',0)
  await tap('cases')
  await first('#case-panel td[data-do="sample:2"]').tap()
  const info=first('[data-do=case-detail]')
  const hold={pointerId:42,pointerType:'touch',isPrimary:true,button:0}
  await info.dispatchEvent('pointerdown',hold)
  await visible('.icon-tooltip[role=tooltip]')
  assert.equal(await first('.icon-tooltip').textContent(),'案例详情')
  await info.dispatchEvent('pointerup',hold)
  await info.dispatchEvent('click',{detail:1})
  assert.equal(await page.locator('dialog.case-detail[open]').count(),0)
  await info.tap()
  await visible('dialog.case-detail[open]')
  assert.equal(await first('dialog.case-detail h2').textContent(),'案例详情')
  await tap('close')
  await visit('lab-fibres',1)
  await tap('cases')
  const grid=first('#case-panel .case-grid')
  assert.equal(await grid.evaluate(el=>el.querySelector('tr').cells.length),129)
  await grid.locator('button[tabindex="0"]').press('End')
  assert.equal(await page.evaluate(()=>lab.session.caseIndex),127)
  assert(await grid.evaluate(el=>Array.from(el.querySelectorAll('tr')).every(row=>row.cells[128].classList.contains('current'))))
  const scroll=el=>[el.scrollLeft,el.scrollTop]
  await grid.evaluate(el=>{el.scrollLeft=el.scrollWidth*.45;el.scrollTop=el.scrollHeight})
  const position=await grid.evaluate(scroll)
  assert(position[0]>0)
  await tap('cases')
  await tap('cases')
  assert.deepEqual(await grid.evaluate(scroll),position)
}
async function desktopMap(){
  const state=()=>page.evaluate(()=>({
    level:lab.session.lesson.number,step:lab.session.taskIndex,index:lab.session.caseIndex,
    board:lab.session.board,undo:lab.session.undo.length,observed:Array.from(lab.workspace.watched),
    camera:lab.workspace.camera
  }))
  const before=await state()
  const readout=async selector=>page.locator(selector+' .card-reading').allTextContents()
  const readings=await readout('#pieces')
  const {x,y}=await center('#board')
  await page.mouse.move(x,y)
  await page.mouse.wheel(0,100)
  await onMap()
  const panel='#map-faces [data-task="3-1"]'
  assert.deepEqual(await readout(panel),readings)
  await visible(panel+' .watch-label')
  const count=await page.locator('#map-faces .map-preview').count()
  assert(count>9&&count<48)
  assert(await first(panel).evaluate(el=>el.closest('.focused')?.dataset.level==='3-1'))
  assert(await page.evaluate(()=>{
    const canvas=lab.byId('proof-map'),ctx=canvas.getContext('2d')
    return [.05,.5,.95].every(x=>[.05,.5,.95].every(y=>
      ctx.getImageData(Math.floor(x*canvas.width),Math.floor(y*canvas.height),1,1).data[3]>0))
  }))
  await first('#atlas-tools .progress-count').hover()
  await visible('.icon-tooltip[role=tooltip]')
  assert.match(await first('.icon-tooltip').textContent(),/^通关 \d+\/406 · /)
  await dragMiddle('2-2','ArrowUp')
  await page.mouse.wheel(0,100)
  await onMap('world')
  await checkAtlasFootprint()
  assert.equal(await page.locator('#map-faces .node').count(),0)
  assert(await first('#atlas-hint').isHidden())
  await page.mouse.move(512,300)
  await frames()
  assert.equal(await first('#proof-map').evaluate(el=>getComputedStyle(el).cursor),'zoom-in')
  await page.mouse.move(10,590)
  await frames()
  assert.equal(await first('#proof-map').evaluate(el=>getComputedStyle(el).cursor),'grab')
  await page.keyboard.press('Escape')
  await onMap()
  await page.keyboard.press('Escape')
  await inEditor()
  assert.deepEqual(await state(),before)
  // One continuous wheel gesture cannot skip the neighborhood. An
  // immediate reversal keeps the user on the current map.
  await page.evaluate(()=>{
    for(let i=0;i<8;i++)lab.byId('board').dispatchEvent(new WheelEvent('wheel',{deltaY:120}))
  })
  await onMap()
  await page.evaluate(()=>{
    for(const deltaY of [120,-120])lab.byId('proof-map').dispatchEvent(new WheelEvent('wheel',{deltaY,clientX:512,clientY:300}))
  })
  await page.waitForTimeout(340)
  assert.equal(await first('#atlas').getAttribute('data-view'),'local')
  assert(!await page.evaluate(()=>lab.workspace.map.traveling))
  await tap('atlas:return')
  await inEditor()
  assert.deepEqual(await state(),before)
  await page.emulateMedia({reducedMotion:'reduce'})
  for(const mode of ['local','world']){
    await page.keyboard.press('-')
    await onMap(mode)
  }
  await page.mouse.click(512,300)
  await onMap()
  const focus=await first('#atlas').getAttribute('data-focus-level')
  assert.equal(focus,'57-7')
  await page.setViewportSize(phone)
  await visible('#atlas-layout.play-phone .node')
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),focus)
  await page.setViewportSize({width:1024,height:600})
  await visible('#atlas-layout.play-desk .node')
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),focus)
  await page.keyboard.press('Home')
  await frames()
  assert.equal(await first('#atlas').getAttribute('data-focus-level'),'3-1')
  await tap('atlas:return')
  await inEditor()
  assert.deepEqual(await state(),before)
  assert.equal(await page.locator('#map-faces .node,.travel-layer,.travel-paper').count(),0)
  await page.emulateMedia({reducedMotion:'no-preference'})
}
async function desktopCases(){
  await tap('close')
  await page.waitForFunction(()=>!lab.workspace.phone)
  await openingCards()
  for(const [number,steps] of [['1-1',1],['1-2',1],['1-3',2],['1-4',1],['1-5',2],['1-6',1]]){
    for(let step=0;step<steps;step++){
      await visit(number,step)
      await first('#node-s0').click()
      assert.equal(await page.locator('#case-panel,#pieces .reading-space,[data-do=observe],[data-do=cases]').count(),0)
      const passed=await page.evaluate(()=>lab.session.checked&&lab.session.report.pass)
      assert.equal(await first('.run-go').innerText(),passed?'通关小结':'检查接线')
    }
  }
  await visit('lab-watch')
  assert.equal(await page.locator('[data-do=cases]').count(),0)
  await visible('#sidebar .case-tools [data-do=case-replay]')
  await first('#node-p0 .node-head').click()
  await tap('observe')
  const grid=first('#case-panel .case-grid')
  assert.equal(await first('.case-tools').innerText(),'案例')
  assert(await grid.evaluate(el=>el.querySelectorAll('td button').length===8&&el.scrollWidth<=el.clientWidth))
  const flag=grid.locator('.result-row th').first()
  assert.equal(await flag.innerText(),'')
  await flag.hover()
  await visible('.icon-tooltip[role=tooltip]')
  assert.equal(await first('.icon-tooltip').textContent(),'预期结果 · 两次')
  await visible('#node-p0 .watch-frame')
  await grid.locator('td[data-do="sample:2"]').last().click()
  await grid.locator('td[data-do="sample:3"]').last().hover()
  assert(await grid.evaluate(el=>Array.from(el.querySelectorAll('tr')).every(row=>
    row.cells[3].classList.contains('current')&&row.cells[4].classList.contains('hovered'))))
  await first('#node-s0').click()
  assert.equal(await page.evaluate(()=>lab.session.caseIndex),2)
  assert.equal(await grid.locator('td[data-do="sample:2"] button').getAttribute('aria-current'),'true')
  assert(await grid.evaluate(el=>Array.from(el.querySelectorAll('tr')).every(row=>row.cells[3].classList.contains('reading'))))
  await visible('#case-panel [data-do="unwatch:p0"]')
  await visible('#pieces .card-reading')
  await tap('case-replay')
  await visible('.case-bubble')
  await tap('case-replay')
  await desktopMap()
  await wireLayers()
  // This constant fare works for the first input only.
  await visit('07-fare',0)
  await first('[data-port="s0"]').tap()
  await first('[data-port="t0.0"]').tap()
  await tap('submit')
  await page.waitForFunction(()=>lab.session.checked&&lab.session.caseIndex===1)
  assert.equal(await grid.locator('td[data-do="sample:1"] button').getAttribute('aria-pressed'),'true')
  assert.doesNotMatch(await first('#message').innerText(),/第.*个案例/)
  await page.setViewportSize(phone)
  await page.waitForFunction(()=>lab.workspace.phone)
  await visit('1-1')
  await openingCards()
  assert.equal(await page.locator('[data-do=cases],#case-panel,#pieces .reading-space').count(),0)
}
try{
  await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve))
  await startup()
  await open(true)
  await profile()
  if(engine==='chromium')await pinchMaps()
  await progression()
  await neighbors()
  await recovery()
  await cases()
  await sources()
  assert.deepEqual(await page.evaluate(()=>lab.overlaps),[])
  await page.close()
  await open(false)
  await desktopCases()
  assert.deepEqual(await page.evaluate(()=>lab.overlaps),[])
  await page.close()
  await open(false)
  await singleLevel()
  assert.deepEqual(errors,[])
  console.log(engine+' passed startup, profile, single and branching unlocks, drag, neighboring board, recovery, case and source index checks.')
}finally{
  await browser.close()
  server.close()
  server.closeAllConnections()
}
