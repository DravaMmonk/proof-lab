const prec={pred:5,meta:6,'→':1,'∨':2,'∧':3,'=':4,'≤':4,'<':4,atom:6,'∀':0,'∃':0}
export function show(t,p=0,limit={left:1600}){
  if(--limit.left<0)return '…'
  if(t.link)return show(t.link,p,limit)
  if(t.op==='pred'){const text=show(t.left,5,limit)+' '+show(t.right,6,limit);return p>5?'('+text+')':text}
  if(p===6&&t.op==='atom'&&/[ +*/%^-]/.test(t.text))return '('+t.text+')'
  const n=prec[t.op]
  const s=t.text??(t.body?t.op+' '+t.name+' : '+show(t.dom,0,limit)+', '+show(t.body,0,limit):show(t.left,n+1,limit)+' '+t.op+' '+show(t.right,n,limit))
  return n<p?'('+s+')':s
}
