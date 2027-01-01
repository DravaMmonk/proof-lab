// Minimum usable layout viewport in CSS pixels. Heights allow for browser controls.
const portrait = {width:320, height:520}
const landscape = {width:1024, height:600}

// Keep the familiar spacing for existing players. A narrower device can
// wrap more rows or fit the desktop circuit within its own workbench.
export const openingSize={phone:{width:390,height:640},desk:{width:1133}}

export function layoutFor(width,height,screenShortSide=0){
  if(width>=landscape.width && height>=landscape.height)return 'desk'
  if(height>=width && width>=portrait.width && height>=portrait.height)return 'phone'
  // In landscape, mobile browser bars may obscure part of the short side.
  // The physical screen is only a hint for rotation, never a reason to allow play.
  if(width>height && width>=portrait.height && Math.max(height,screenShortSide)>=portrait.width)return 'rotate'
  return 'larger'
}

const inputSizes=new WeakMap()
// Only the editing sheet follows the visible area above the keyboard.
export function fitInputSheet(sheet){
  inputSizes.set(sheet,[document.body.clientWidth,document.body.clientHeight])
  const view=window.visualViewport
  if(!view)return
  function align(){
    const inset=Math.abs(view.scale-1)<.01?Math.max(0,document.body.clientHeight-view.height-view.offsetTop):0
    sheet.style.setProperty('--sheet-inset',inset+'px')
  }
  const events=new AbortController()
  for(const type of ['resize','scroll'])view.addEventListener(type,align,{signal:events.signal})
  sheet.addEventListener('close',()=>events.abort(),{once:true})
  align()
}

// A keyboard can temporarily resize the layout itself. Start the new
// player's first board at its normal size, even when Enter dismisses the field.
export function afterKeyboard(sheet,start){
  const [width,height]=inputSizes.get(sheet)
  sheet.querySelector('input').blur()
  const resized=()=>document.body.clientWidth===width&&document.body.clientHeight<height-1
  if(!resized())return start()
  sheet.inert=true
  const observer=new ResizeObserver(()=>{if(!resized())finish()})
  const timer=setTimeout(finish,500)
  function finish(){
    observer.disconnect()
    clearTimeout(timer)
    start()
  }
  observer.observe(document.body)
}

export function watchLayout(notify){
  const notice=document.getElementById('screen-notice')
  const heading=document.getElementById('screen-title')
  const message=document.getElementById('screen-tip')
  const touch=matchMedia('(any-pointer: coarse)')
  const textField='input:not([type]),input[type=text],input[type=search],textarea'
  let current,lastWidth,keyboardClosing
  function update(){
    // The body keeps the workbench's CSS size even while the notice hides it.
    const {clientWidth:w,clientHeight:h}=document.body
    if(document.hidden||!w||!h)return
    // Some keyboards also shrink the layout. A rotation still changes the width.
    if(touch.matches && w===lastWidth && (current==='phone'||current==='desk') &&
      (keyboardClosing||document.activeElement?.matches(textField)))return
    lastWidth=w
    const fullWidth=touch.matches && Math.abs(Math.max(screen.width,screen.height)-w)<=1
    const next=layoutFor(w,h,fullWidth?Math.min(screen.width,screen.height):0)
    if(next===current)return
    current=next
    if(next==='rotate'||next==='larger'){
      const rotate=next==='rotate'
      notice.classList.toggle('rotate',rotate)
      heading.textContent=rotate?'请切换到竖屏':'请使用更大的屏幕'
      message.textContent=rotate?'旋转设备或将窗口调成竖向，即可继续拼装。':
        '请放大窗口或更换设备。竖屏至少需要 '+portrait.width+' × '+portrait.height+'，横屏至少需要 '+landscape.width+' × '+landscape.height+'。'
      if(!notice.open)notice.showModal()
    }else if(notice.open)notice.close()
    notify(next)
  }
  notice.addEventListener('cancel',e=>e.preventDefault())
  new ResizeObserver(update).observe(document.body)
  window.addEventListener('pageshow',update)
  document.addEventListener('visibilitychange',update)
  document.addEventListener('focusout',e=>{
    if(!touch.matches||!e.target.matches(textField))return
    // Focus leaves the field before the keyboard finishes sliding away.
    clearTimeout(keyboardClosing)
    keyboardClosing=setTimeout(()=>{keyboardClosing=null;update()},500)
  })
  update()
}
