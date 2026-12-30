import {flowLayout} from '../board/flow.js'
import {notation} from '../board/notation.js'
import {mathText} from '../board/math-text.js'
import {parts} from '../core/components.js'
import {esc} from './dom.js'

// Render only the submitted dependency slice. Port order and shared wires come
// from the checked graph, independent of the current board or the saved layout.
export function circuitDiagram(report){
  const {ir,values,locals}=report,{full}=notation(ir,report)
  const used=new Set(ir.used),cards=[],links={}
  function card(id,role,name,args=[]){
    const title=mathText(full(name))
    const label=title.length>8?title.slice(0,7)+'…':title
    const width=Array.from(label,c=>c.charCodeAt(0)>255?13:8).reduce((a,b)=>a+b,0)
    cards.push({id,role,title,label,args,w:Math.max(58,width+21),h:30})
    args.forEach((src,i)=>{links[id+'.'+i]=src})
  }
  for(const g of ir.given)if(used.has(g.id))card(g.id,'given',g.label||g.term)
  for(const n of ir.nodes)if(used.has(n.id)){
    const local=locals[n.binds]
    const label=local?({assumption:'假设',arbitrary:'任取',parameter:'抽象'}[local.role]+' '+local.name):
      values[n.id].rule||ir.laws?.[n.op]?.label||parts[n.op][0]
    card(n.id,n.binds?'binder':'part',label,n.args)
  }
  for(const [i,g] of ir.goals.entries())card(g.id,'output','输出'+(ir.goals.length>1?' '+(i+1):''),[g.root])
  for(const id of new Set(Object.values(links)))if(id.startsWith('l'))card(id,'binder','局部 '+values[id].term)
  const positions=flowLayout(cards,links,true,356,3,0)
  const bottom=Math.max(...Object.values(positions).map(([,y])=>y))+26
  const wires=[],boxes=[],ports=[]
  const colors=new Map(cards.map(({id},i)=>[id,'var(--w'+i%6+',var(--play-link))']))
  function wire(a,b,u,v){
    const start='M'+a+' '+b,mid=(b+v)/2
    if(v-b<=28)return start+' C'+a+' '+mid+' '+u+' '+mid+' '+u+' '+v
    // Carry a long wire down an empty column, turning in the gaps between rows.
    const obstacles=cards.filter(c=>positions[c.id][1]>b&&positions[c.id][1]<v)
    const columns=Array.from({length:43},(_,i)=>8*(i-21))
    const lane=columns.sort((x,y)=>Math.abs(x-a)-Math.abs(y-a))
      .find(x=>obstacles.every(c=>Math.abs(positions[c.id][0]-x)>=c.w/2+5))
    return start+' C'+a+' '+(b+15)+' '+lane+' '+(b+12)+' '+lane+' '+(b+26)+
      ' V'+(v-26)+' C'+lane+' '+(v-12)+' '+u+' '+(v-15)+' '+u+' '+v
  }
  for(const {id,role,title,label,w,args} of cards){
    const [x,y]=positions[id]
    boxes.push('<g class="trace-'+role+'"><title>'+esc(title)+'</title>'+
      '<rect x="'+(x-w/2)+'" y="'+(y-15)+'" width="'+w+'" height="30" rx="8"/>'+
      '<text x="'+x+'" y="'+(y+4.5)+'">'+esc(label)+'</text></g>')
    for(const [i,src] of args.entries()){
      const [a,b]=positions[src],u=Math.round(x+w*((i+1)/(args.length+1)-.5))
      wires.push('<path stroke="'+colors.get(src)+'" d="'+wire(a,b+15,u,y-15)+'"/>')
      ports.push('<g fill="'+colors.get(src)+'"><circle cx="'+a+'" cy="'+(b+15)+'" r="3"/><circle cx="'+u+'" cy="'+(y-15)+'" r="3"/></g>')
    }
  }
  return '<svg class="trace-diagram" role="img" aria-label="内部接线，从上向下读取" viewBox="-178 0 356 '+bottom+'">'+
    wires.join('')+boxes.join('')+ports.join('')+'</svg>'
}
