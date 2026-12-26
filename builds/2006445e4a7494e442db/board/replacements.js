import {displayType} from '../core/proof.js'
import {typeReader} from '../core/proof-ir.js'
import {show} from '../core/type-text.js'
import {mathText} from './math-text.js'

export function replacementSites(raw,rename){
  const format=text=>mathText(rename(displayType(text)))
  return {...raw,from:format(raw.from),to:format(raw.to),tokens:format(raw.template).split(/§(\d+)§/)}
}

export function replacementLine({tokens,from,to},chosen){
  return tokens.map((text,i)=>{
    if(i%2===0)return {text}
    const changed=chosen.has(+text)
    const term=changed?to:from
    const group=/ [+-] | × /.test(term)&&(/ [×+-] $/.test(tokens[i-1])||/^ [×+-] /.test(tokens[i+1]))
    return {text:group?'('+term+')':term,changed}
  })
}

// Page through subsets without materializing an exponential list.
export function replacementPage(sites,start=1n){
  const rows=[],end=1n<<BigInt(sites.count)
  for(let mask=start;mask<end&&rows.length<7;mask++){
    const chosen=new Set()
    for(let i=0;i<sites.count;i++)if(mask&(1n<<BigInt(i)))chosen.add(i)
    rows.push(replacementLine(sites,chosen))
  }
  return {rows,more:start+BigInt(rows.length)<end}
}

export function replacementRows(report,id,connected,rename){
  const value=report.values[id]
  if(!value.sites||value.msg&&!(value.empty&&value.sites.pending))return []
  const sites=replacementSites(value.sites,rename)
  if(sites.from===sites.to)return []
  if(sites.selected)return [replacementLine(sites,new Set(sites.selected))]
  if(!connected||sites.pending)return sites.count>3?[]:replacementPage(sites).rows
  // The inferred motive records exactly the occurrences changed by this wire.
  const {types,facts}=report.ir,motive=facts[id].motive
  if(!motive)return []
  const read=typeReader(types),chosen=new Set()
  let index=0
  function visit(before,after){
    if(show(before)===value.sites.from){
      if(after.text===motive.name)chosen.add(index)
      index++
    }else if(before.left){
      visit(before.left,after.left)
      visit(before.right,after.right)
    }
  }
  visit(read(facts[id].inputs[1]),read(motive.body))
  return chosen.size?[replacementLine(sites,chosen)]:[]
}
