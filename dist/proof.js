import {component} from './lessons.js'

// Closed teaching fragment. Only the given terms and typed constructors below can produce a proof.
const strip=s=>{
  while(s.startsWith('(')&&s.endsWith(')')){
    let depth=0,outer=true
    for(let i=0;i<s.length-1;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth){outer=false;break}
    }
    if(!outer) break
    s=s.slice(1,-1)
  }
  return s
}
function parse(s){
  s=strip(s)
  if(/^[∀∃]/.test(s)){
    const [,op,name,dom,body]=s.match(/^([∀∃]) (\S+) : (.*?), (.+)$/)
    return {op,name,dom:parse(dom),body:parse(body)}
  }
  for(const op of ['→','∨','∧','=']){
    let depth=0
    for(let i=0;i<s.length;i++){
      depth+=+(s[i]==='(')-+(s[i]===')')
      if(!depth&&s[i]===op)return {op,left:parse(s.slice(0,i).trim()),right:parse(s.slice(i+1).trim())}
    }
  }
  return {op:'atom',text:s}
}
const prec={meta:5,'→':1,'∨':2,'∧':3,'=':4,atom:5,'∀':0,'∃':0}
function show(t,p=0){
  if(t.link)return show(t.link,p)
  const n=prec[t.op]
  const s=t.text??(t.body?t.op+' '+t.name+' : '+show(t.dom)+', '+show(t.body):show(t.left,n+1)+' '+t.op+' '+show(t.right,n))
  return n<p?'('+s+')':s
}
// Metavariables belong to a single inference pass. Share each one across fan-out.
function unify(a,b,isProp){
  const changes=[]
  function contains(t,m){
    if(t.link)return contains(t.link,m)
    if(t.text)return t===m
    return contains(t.dom||t.left,m)||contains(t.body||t.right,m)
  }
  function match(x,y){
    if(x===y)return true
    if(x.link)return match(x.link,y)
    if(y.link)return match(x,y.link)
    if(x.op==='meta'){
      if(!isProp(y)||contains(y,x))return false
      changes.push(x)
      x.link=y
      return true
    }
    if(y.op==='meta')return match(y,x)
    if(x.op!==y.op)return false
    if(x.text)return x.text===y.text
    if(x.body)return x.name===y.name&&match(x.dom,y.dom)&&match(x.body,y.body)
    return match(x.left,y.left)&&match(x.right,y.right)
  }
  if(match(a,b))return true
  for(const m of changes)delete m.link
  return false
}
const occurs=(t,x)=>show(t).split(/[^\p{L}\p{N}_]/u).includes(x)
function substitute(t,x,value){
  if(t.op==='meta')return t
  if(t.text)return {...t,text:t.text.split(' ').map(k=>k===x?value:k).join(' ')}
  if(t.body)return {...t,dom:substitute(t.dom,x,value),body:t.name===x?t.body:substitute(t.body,x,value)}
  return {...t,left:substitute(t.left,x,value),right:substitute(t.right,x,value)}
}
const paren=x=>x.includes(' ')?'('+x+')':x
const join=(op,left,right)=>({op,left,right})

export function starter(lesson){
  return structuredClone(lesson.start)
}
export function validate(board,lesson){
  const {nodes,links,pos,uid}=board||{}
  const task=lesson.cases[0]
  if(!Array.isArray(nodes)||nodes.length>48||!Number.isSafeInteger(uid)||uid<0||uid>100000||!links||!pos||Array.isArray(pos)||Array.isArray(links))return false
  const initial=lesson.start.nodes
  if(!lesson.deletable&&initial.some(n=>!nodes.some(v=>v?.id===n.id&&v.kind===n.kind)))return false
  if(!lesson.canAdd&&nodes.some(n=>!initial.some(v=>v.id===n?.id&&v.kind===n.kind)))return false
  const outs=new Set(task.given.map((_,i)=>'s'+i)),ins=new Set(task.goals.map((_,i)=>'t'+i+'.0'))
  for(const node of nodes){
    if(!node||typeof node.id!=='string'||!lesson.tools.includes(node.kind)||!/^p(0|[1-9]\d*)$/.test(node.id)||+node.id.slice(1)>=uid||outs.has(node.id))return false
    outs.add(node.id)
    component(node.kind,task)[3].forEach((_,i)=>ins.add(node.id+'.'+i))
  }
  if(Object.entries(links).some(([k,v])=>!ins.has(k)||!outs.has(v)))return false
  if(Object.values(pos).some(layout=>!layout||Object.entries(layout).some(([id,xy])=>!outs.has(id)&&!ins.has(id+'.0')||!Array.isArray(xy)||xy.length!==2||!xy.every(n=>Number.isFinite(n)&&Math.abs(n)<=5000))))return false
  return nodes.every(n=>!loop(links,n.id,n.id,true))
}
export function loop(links,src,to,ignoreFirst=false,seen=new Set()){
  if(!ignoreFirst&&src===to)return true
  if(!src||seen.has(src))return false
  seen.add(src)
  return [0,1].some(i=>loop(links,links[src+'.'+i],to,false,seen))
}
export function infer(board,task){
  const values={},working=new Set(),counts={P:0,Q:0}
  const same=(x,y)=>unify(x,y,isProp)
  function fresh(name){
    const i=++counts[name]
    return {op:'meta',text:'?'+name+(i===1?'':i)}
  }
  const source=task.given.map(({term,type,local},i)=>values['s'+i]={term,type,ty:parse(type),scope:new Set(local?[term]:[])})
  const goals=task.goals.map(parse)
  const bad=(msg,id,empty=false)=>({msg,id,empty})
  function read(id){
    if(values[id])return values[id]
    if(working.has(id))return bad('线路形成了循环。',id)
    working.add(id)
    const node=board.nodes.find(n=>n.id===id)
    if(!node)return bad('缺少输入。',id,true)
    const {kind}=node
    const [label,,,ports]=component(kind,task)
    const args=ports.map((p,i)=>board.links[id+'.'+i]?read(board.links[id+'.'+i]):bad(label+'还缺少「'+p+'」。',id,true))
    function build(){
      if(args.some(a=>a.msg))return args.find(a=>a.msg&&!a.empty)||args.find(a=>a.msg)
      const [a,b]=args, u=a.ty,v=b?.ty, scope=new Set(args.flatMap(arg=>[...arg.scope]))
      const ok=(term,ty)=>term.length>1600||show(ty).length>750?bad('表达式太长，请减少重复嵌套。',id):{term,ty,type:show(ty),scope}
      const err=msg=>bad(label+'需要'+msg+'。',id)
      const x=paren(a.term),y=b&&paren(b.term)
      switch(kind){
        case 'app':{
          if(!['→','∀'].includes(u.op))return err('一个函数，收到的是 '+a.type)
          const expect=u.dom||u.left
          if(!same(expect,v))return err('参数类型 '+show(expect)+'，收到的是 '+b.type)
          return ok((a.term.startsWith('fun ')?x:a.term)+' '+y,u.body?substitute(u.body,u.name,y):u.right)
        }
        case 'pair':
          if(!isProp(u)||!isProp(v))return err('两份命题的证明')
          return ok('And.intro '+x+' '+y,join('∧',u,v))
        case 'left':case 'right':
          if(u.op!=='∧')return err('合取证明，收到的是 '+a.type)
          return ok('And.'+kind+' '+x,u[kind])
        case 'inl':case 'inr':{
          if(!isProp(u))return err('一份命题的证明')
          const ty=kind==='inl'?join('∨',u,fresh('Q')):join('∨',fresh('P'),u)
          return ok('Or.'+kind+' '+x,ty)
        }
        case 'refl':return ok('Eq.refl '+x,join('=',parse(x),parse(x)))
        case 'symm':
          if(u.op!=='=')return err('一份等式证明')
          return ok('Eq.symm '+x,join('=',u.right,u.left))
        case 'trans':
          if(u.op!=='='||v.op!=='=')return err('两份等式证明')
          if(!same(u.right,v.left))return err('相同的中间项，当前为 '+show(u.right)+' 和 '+show(v.left))
          return ok('Eq.trans '+x+' '+y,join('=',u.left,v.right))
        case 'witness':{
          const goal=goals[0].body&&goals[0].op==='∀'?goals[0].body:goals[0]
          if(goal.op!=='∃')return err('一个存在量词目标来确定见证的性质')
          if(!same(u,goal.dom))return err(show(goal.dom)+' 类型的见证')
          const expect=substitute(goal.body,goal.name,x)
          if(!same(expect,v))return err(show(expect)+' 的证明，收到的是 '+b.type)
          task.given.filter(t=>t.local&&occurs(goal,t.term)).forEach(t=>scope.add(t.term))
          return ok('Exists.intro '+x+' '+y,goal)
        }
        default:{
          const local=source[+kind.slice(4)]
          const name=local.term
          scope.delete(name)
          return ok('fun ('+name+' : '+local.type+') => '+a.term,occurs(u,name)?{op:'∀',name,dom:local.ty,body:u}:join('→',local.ty,u))
        }
      }
    }
    values[id]=build()
    working.delete(id)
    return values[id]
  }
  function isProp(t){
    if(t.link)return isProp(t.link)
    if(t.op==='→')return isProp(t.left)&&isProp(t.right)
    return t.op!=='atom'||!['Nat','Bool','String','Prop','Type','Type 1'].includes(t.text)
  }
  for(const {id} of board.nodes)read(id)
  const results=goals.map((g,i)=>{
    const id='t'+i, src=board.links[id+'.0'], a=values[src],goal=task.goals[i]
    if(!a)return {goal,...bad('目标 '+goal+' 还没有接线。',id,true)}
    if(a.msg)return {goal,...a}
    if(a.scope.size)return {goal,...a,...bad('局部变量 '+[...a.scope].join('、')+' 还没有被抽象。',id)}
    if(!same(a.ty,g))return {goal,...a,...bad(a.term+' 的类型是 '+a.type+'，目标需要 '+goal+'。',id)}
    return {goal,...a,pass:true}
  })
  // Later consumers can refine the displayed type of earlier nodes.
  for(const value of [...Object.values(values),...results]){
    if(value.ty)value.type=show(value.ty)
  }
  const context=[task.context,...task.given.filter(v=>!v.local&&!v.constant).map(v=>'('+v.term+' : '+v.type+')')].filter(Boolean).join(' ')
  const code=results.map(r=>'example '+(context?context+' ':'')+': '+r.goal+' := '+(r.term||'_')).join('\n')
  return {values,results,code,pass:results.every(r=>r.pass),first:results.find(r=>r.msg&&!r.empty)||results.find(r=>r.msg)}
}
