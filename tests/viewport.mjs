import test from 'node:test'
import assert from 'node:assert/strict'
import {fitInputSheet,afterKeyboard,watchLayout} from '../dist/ui/viewport.js'

test('the profile sheet stays above the keyboard until it closes',()=>{
  const view=Object.assign(new EventTarget(),{height:894,offsetTop:0,scale:1})
  globalThis.window={visualViewport:view}
  globalThis.document={body:{clientHeight:894}}
  const sheet=new EventTarget()
  const style=new Map()
  sheet.style={setProperty:(name,value)=>style.set(name,value)}
  fitInputSheet(sheet)
  view.height=481
  view.dispatchEvent(new Event('resize'))
  assert.equal(style.get('--sheet-inset'),'413px')
  view.offsetTop=100
  view.dispatchEvent(new Event('scroll'))
  assert.equal(style.get('--sheet-inset'),'313px')
  sheet.dispatchEvent(new Event('close'))
  view.height=894
  view.dispatchEvent(new Event('resize'))
  assert.equal(style.get('--sheet-inset'),'313px')
})

test('a new profile waits only for a keyboard that shrank the layout',t=>{
  t.mock.timers.enable({apis:['setTimeout']})
  const body={clientWidth:440,clientHeight:956}
  globalThis.document={body}
  globalThis.window={innerHeight:490}
  let resize,blurred=0
  globalThis.ResizeObserver=class{
    constructor(update){resize=update}
    observe(el){assert.equal(el,body)}
    disconnect(){resize=null}
  }
  const sheet={querySelector:()=>({blur(){blurred++}})}
  const heights=[],start=()=>heights.push(body.clientHeight)
  fitInputSheet(sheet)
  afterKeyboard(sheet,start)
  assert.deepEqual(heights,[956])
  fitInputSheet(sheet)
  body.clientHeight=490
  afterKeyboard(sheet,start)
  assert(sheet.inert)
  body.clientHeight=740
  resize()
  assert.deepEqual(heights,[956])
  body.clientHeight=956
  resize()
  t.mock.timers.tick(1000)
  assert.deepEqual(heights,[956,956])
  assert.equal(resize,null)
  fitInputSheet(sheet)
  body.clientHeight=880
  afterKeyboard(sheet,start)
  t.mock.timers.tick(1000)
  assert.equal(resize,null)
  assert.equal(blurred,3)
  assert.deepEqual(heights,[956,956,880])
})

test('closing the profile keyboard keeps the workbench playable without masking real resizes',t=>{
  t.mock.timers.enable({apis:['setTimeout']})
  const body={clientWidth:440,clientHeight:894}
  const notice=Object.assign(new EventTarget(),{
    open:false,showModal(){this.open=true},close(){this.open=false},classList:{toggle(){}}
  })
  const input={matches:selector=>selector.includes('input')}
  let resize
  globalThis.window=Object.assign(new EventTarget(),{innerWidth:440,innerHeight:894})
  globalThis.document=Object.assign(new EventTarget(),{
    body,getElementById:id=>id==='screen-notice'?notice:{}
  })
  globalThis.screen={width:440,height:956}
  globalThis.matchMedia=()=>({matches:true})
  globalThis.ResizeObserver=class{
    constructor(update){resize=update}
    observe(element){assert.equal(element,body)}
  }
  const layouts=[]
  watchLayout(layout=>layouts.push(layout))
  function blur(){
    document.activeElement=null
    const event=new Event('focusout')
    Object.defineProperty(event,'target',{value:input})
    document.dispatchEvent(event)
  }

  // The keyboard can leave innerHeight stale without changing the CSS viewport.
  document.activeElement=input
  window.innerHeight=480
  blur()
  t.mock.timers.tick(1000)
  assert.deepEqual(layouts,['phone'])

  // Other browsers shrink the layout in steps and blur before it recovers.
  document.activeElement=input
  for(const h of [570,490,450]){body.clientHeight=h;resize()}
  blur()
  t.mock.timers.tick(200)
  body.clientHeight=490
  resize()
  assert.equal(notice.open,false)
  body.clientHeight=894
  resize()
  t.mock.timers.tick(1000)
  assert.deepEqual(layouts,['phone'])

  document.activeElement=input
  body.clientHeight=510
  resize()
  blur()
  t.mock.timers.tick(1000)
  assert.equal(notice.open,true)
  body.clientHeight=894
  resize()
  assert.equal(notice.open,false)
  document.activeElement=input
  Object.assign(body,{clientWidth:956,clientHeight:440})
  resize()
  assert.deepEqual(layouts,['phone','larger','phone','rotate'])

  document.hidden=true
  Object.assign(body,{clientWidth:440,clientHeight:894})
  resize()
  assert.equal(notice.open,true)
  document.hidden=false
  document.dispatchEvent(new Event('visibilitychange'))
  assert.equal(notice.open,false)
  assert.equal(layouts.at(-1),'phone')
})
