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

export function watchLayout(){
  const notice=document.getElementById('screen-notice')
  const heading=document.getElementById('screen-title')
  const message=document.getElementById('screen-tip')
  const touch=matchMedia('(any-pointer: coarse)')
  let current, notify, lastWidth, lastHeight
  function update(){
    const w=window.innerWidth,h=window.innerHeight
    // Some touch browsers resize the layout viewport as well as the visual
    // viewport while typing. Keep an already playable form usable in that case.
    if(touch.matches && (current==='phone'||current==='desk') &&
      w===lastWidth && h<lastHeight-100 && document.activeElement?.matches('input,textarea'))return
    lastWidth=w;lastHeight=h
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
    notify?.(next)
  }
  notice.addEventListener('cancel',e=>e.preventDefault())
  window.addEventListener('resize',update)
  window.addEventListener('pageshow',update)
  document.addEventListener('focusout',e=>{
    if(touch.matches&&e.target.matches('input,textarea'))requestAnimationFrame(update)
  })
  update()
  return callback=>{notify=callback;notify(current)}
}
