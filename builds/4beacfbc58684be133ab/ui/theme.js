// Use the header color for browser chrome and the surrounding preview frame.
export function applyTheme(theme){
  const root=document.documentElement
  root.dataset.theme=theme
  const color=getComputedStyle(root).getPropertyValue('--play-paper').trim()
  document.querySelector('meta[name="theme-color"]').content=color
  if(parent!==window)parent.postMessage({type:'qed-theme',theme,color},location.origin)
}
