import {em,glyphs} from '../assets/fonts/port-glyphs.js'
import {esc} from '../ui/dom.js'

// A run shares a single coordinate system, including the spaces between glyphs.
// Native text supplies the inline dimensions and the accessible label.
export function portRun(text){
  let width=0,paths=''
  for(const c of text){
    const glyph=glyphs[c]
    if(!glyph)return esc(text)
    const [advance,d]=glyph
    if(d)paths+='<path transform="translate('+width+')" d="'+d+'"/>'
    width+=advance
  }
  return '<span class="port-run">'+esc(text)+'<svg aria-hidden="true" viewBox="0 -845 '+width+' '+em+'" preserveAspectRatio="none">'+
    '<g transform="scale(1 -1)">'+paths+'</g></svg></span>'
}

export function drawPortFormulas(board){
  const range=document.createRange(),runs=[]
  // Measure before replacing any text. Keep break opportunities in wrapped labels.
  for(const label of board.querySelectorAll('.terminal-text,.readout,.premise > b')){
    const walker=document.createTreeWalker(label,NodeFilter.SHOW_TEXT)
    while(walker.nextNode()){
      const node=walker.currentNode
      if(!node.data.trim()||node.parentElement.closest('svg,small,math,.reading-space'))continue
      range.selectNodeContents(node)
      const inline=range.getClientRects().length===1
      const markup=node.data.replace(inline?/\S(?:.*\S)?/gu:/\S+/gu,portRun)
      runs.push([node,range.createContextualFragment(markup)])
    }
  }
  for(const [node,fragment] of runs)node.replaceWith(fragment)
}
