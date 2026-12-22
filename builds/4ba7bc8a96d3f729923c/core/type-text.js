const arithmetic={'+':5,'-':5,'*':6,'/':6,'%':6,'^':7}
const prec={pred:8,meta:9,'→':1,'∨':2,'∧':3,'=':4,'≤':4,'<':4,'∣':4,'∈':4,'⊆':4,'≠':4,atom:9,'∀':0,'∃':0}
export function show(t,p=0,limit={left:1600}){
  if(--limit.left<0)return '…'
  if(t.link)return show(t.link,p,limit)
  if(limit.logic){
    if(t.text==='True')return '⊤'
    if(t.text==='False')return '⊥'
    let target=t.right
    while(target?.link)target=target.link
    if(t.op==='→'&&target.text==='False'){
      const negation='¬'+show(t.left,8,limit)
      return p>8?'('+negation+')':negation
    }
  }
  if(Object.hasOwn(arithmetic,t.op)){
    const n=arithmetic[t.op],right=t.op==='^'
    const text=show(t.left,n+Number(right),limit)+' '+t.op+' '+show(t.right,n+Number(!right),limit)
    return p>n?'('+text+')':text
  }
  if(t.op==='pred'){const text=show(t.left,8,limit)+' '+show(t.right,9,limit);return p>8?'('+text+')':text}
  if(p>0&&t.op==='atom'&&t.text.includes(' : '))return '('+t.text+')'
  if(p===9&&t.op==='atom'&&/[ +*/%^-]/.test(t.text))return '('+t.text+')'
  const n=prec[t.op]
  const s=t.text??(t.body?t.op+' '+t.name+' : '+show(t.dom,0,limit)+', '+show(t.body,0,limit):show(t.left,n+1,limit)+' '+t.op+' '+show(t.right,n,limit))
  return n<p?'('+s+')':s
}
