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
const phone={width:440,height:956}
const page=await browser.newPage({viewport:phone,screen:phone,hasTouch:true,isMobile:true,deviceScaleFactor:3})
page.setDefaultTimeout(20000)
const errors=[]
page.on('pageerror',error=>errors.push(error.message))
const first=selector=>page.locator(selector).first()
const tap=command=>first('[data-do="'+command+'"]').tap()
const visible=selector=>first(selector).waitFor({state:'visible'})
const intro=()=>visible('dialog.preface[open]')
const frames=()=>page.evaluate(()=>new Promise(done=>requestAnimationFrame(()=>requestAnimationFrame(()=>done()))))
async function center(selector){
  const {x,y,width,height}=await first(selector).boundingBox()
  return {x:x+width/2,y:y+height/2}
}
async function open(){
  await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve))
  await page.route('**/*.css',async route=>{
    const response=await route.fetch()
    const body=(await response.text()).replace(/env\(safe-area-inset-top[^)]*\)/g,'62px')
      .replace(/env\(safe-area-inset-bottom[^)]*\)/g,'34px')
    await route.fulfill({response,body})
  })
  await page.addInitScript(()=>Object.defineProperty(navigator,'standalone',{value:true}))
  await page.goto('http://127.0.0.1:'+server.address().port+'/desk/')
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
          (workspace.map.traveling||workspace.map.browsing||document.querySelector('.travel-layer,.travel-wiring')))overlaps.push(session.lesson.number)
    },true)
    window.lab={session,workspace,visit,position,preview,byId,overlaps}
  })
}
async function rotate(landscape){
  await page.setViewportSize(landscape?{width:phone.height,height:phone.width}:phone)
  await first('#screen-notice').waitFor({state:landscape?'visible':'hidden'})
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
async function progression(){
  // Locate the actual label painted on the atlas, without hardcoded screen coordinates.
  await page.evaluate(()=>{
    const ctx=lab.byId('proof-map').getContext('2d'),write=ctx.fillText
    ctx.fillText=function(text,x,y,...args){
      if(text==='1-3.1'&&lab.workspace.map.browsing){
        const {a,d,e,f}=this.getTransform(),scale=this.canvas.clientWidth/this.canvas.width
        lab.branch=[(a*x+e)*scale,(d*y+f)*scale]
      }
      return write.call(this,text,x,y,...args)
    }
  })
  await pass([[1,0],[2,2]])
  await page.waitForFunction(()=>lab.branch&&lab.workspace.map.browsing&&!lab.workspace.map.traveling)
  const [x,y]=await page.evaluate(()=>lab.branch)
  await page.touchscreen.tap(x+22,y+28)
  await intro()
  assert.equal(await page.evaluate(()=>lab.session.lesson.number),'1-3')
  await tap('close')
  await page.evaluate(()=>{
    const transfer=lab.transfer={frames:0,gap:0,duplicates:0}
    const center=el=>{
      const {x,y,width,height}=el.getBoundingClientRect()
      return [x+width/2,y+height/2]
    }
    function check(){
      const card=document.querySelector('.travel-card')
      if(!card)return
      if(!lab.byId('screen-notice').open){
        const planes=document.querySelectorAll('.travel-wiring')
        transfer.frames++
        if(getComputedStyle(lab.byId('node-s2')).visibility!=='hidden')transfer.duplicates++
        Array.from(card.children).forEach((face,i)=>{
          const anchor=face.querySelector('.port-anchor')
          const [x,y]=center(anchor)
          const [u,v]=center(planes[i].querySelector('[data-port="'+anchor.dataset.socket+'"]'))
          transfer.gap=Math.max(transfer.gap,Math.hypot(x-u,y-v))
        })
      }
      requestAnimationFrame(check)
    }
    const observer=new MutationObserver(()=>{
      if(!document.querySelector('.travel-card'))return
      observer.disconnect()
      check()
    })
    observer.observe(lab.byId('board'),{childList:true})
  })
  await pass([[0,1],[1,2],[2,0]])
  await rotate(true)
  await frames()
  assert(await page.evaluate(()=>lab.workspace.map.traveling))
  assert.equal(await page.locator('dialog.preface[open]').count(),0)
  await rotate(false)
  await page.waitForFunction(()=>!!document.querySelector('.travel-layer'))
  await page.setViewportSize({...phone,height:phone.height-56})
  await frames()
  await page.setViewportSize(phone)
  await rotate(true)
  await frames()
  assert(await page.evaluate(()=>lab.workspace.map.traveling))
  await rotate(false)
  await intro()
  const transfer=await page.evaluate(()=>lab.transfer)
  assert(transfer.frames>2&&transfer.gap<.5&&!transfer.duplicates,JSON.stringify(transfer))
  assert.equal(await page.evaluate(()=>lab.session.taskIndex),1)
  await tap('close')
}
async function visit(number,step){
  await page.evaluate(([number,step])=>lab.visit(number,step),[number,step])
  await frames()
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
  for(const [number,from] of [['1-4',0],['2-3',2]]){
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
  await first('[data-port="l0"]').tap()
  await first('[data-port="p1.0"]').tap()
  const expected=await shape('#pieces')
  const wires=await page.locator('#wires .lead').count()
  assert.equal(wires,3)
  await visit('2-3',2)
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
    await page.mouse.move(x,y+460,{steps:8})
    await visible('#world-hint')
    await page.waitForFunction(()=>['tools','mission','shelf','controls'].every(id=>getComputedStyle(lab.byId(id)).visibility==='hidden'))
    assert(await page.evaluate(()=>lab.byId('world-hint').getBoundingClientRect().bottom<lab.byId('board').getBoundingClientRect().top+60))
    const target='.map-preview[data-task="2-3.2"]'
    assert.deepEqual(await shape(target),expected)
    assert.equal(await page.locator(target+' .lead').count(),wires)
    assert.equal(await page.locator(target+' :is([id],button,[tabindex])').count(),0)
    assert.equal(await page.evaluate(()=>lab.session.taskIndex),2)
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
async function cases(){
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
async function desktopCases(){
  await page.setViewportSize({width:1024,height:600})
  await page.waitForFunction(()=>!lab.workspace.phone)
  for(const [number,steps] of [['1-1',1],['1-2',1],['1-3',2],['1-4',2],['1-5',1]]){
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
  await visible('#node-p0 .watch-frame')
  await grid.locator('td[data-do="sample:2"]').last().click()
  await grid.locator('td[data-do="sample:3"]').last().hover()
  assert(await grid.evaluate(el=>Array.from(el.querySelectorAll('tr')).every(row=>
    row.cells[3].classList.contains('current')&&row.cells[4].classList.contains('hovered'))))
  await first('#node-s0').click()
  assert.equal(await page.locator('#case-panel .case-number').textContent(),'3')
  assert(await grid.evaluate(el=>Array.from(el.querySelectorAll('tr')).every(row=>row.cells[3].classList.contains('reading'))))
  await visible('#case-panel [data-do="unwatch:p0"]')
  await visible('#pieces .card-reading')
  await tap('case-replay')
  await visible('.case-bubble')
  await tap('case-replay')
  await page.setViewportSize(phone)
  await page.waitForFunction(()=>lab.workspace.phone)
  await visit('1-1')
  assert.equal(await page.locator('[data-do=cases],#case-panel,#pieces .reading-space').count(),0)
}
try{
  await open()
  await profile()
  await progression()
  await neighbors()
  await recovery()
  await cases()
  await desktopCases()
  assert.deepEqual(await page.evaluate(()=>lab.overlaps),[])
  assert.deepEqual(errors,[])
  console.log(engine+' passed profile, progression, drag, neighboring board, recovery and case checks.')
}finally{
  await browser.close()
  server.close()
  server.closeAllConnections()
}
