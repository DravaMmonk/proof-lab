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
  if(/^id [a-z]\w*$/.test(s))return parse(s.slice(3))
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
  // The course also uses unary predicates P x. Keep the argument structural
  // so a known P n can constrain the missing argument of a universal proof.
  const binary=s.match(/^([A-Za-z]\w*) ([a-z]\w*) ([a-z]\w*)$/)
  if(binary)return {op:'pred',left:parse(binary[1]+' '+binary[2]),right:parse(binary[3])}
  const nested=s.match(/^([A-Za-z]\w*) (\(.+\))$/)
  if(nested)return {op:'pred',name:nested[1],left:parse(nested[1]),right:parse(nested[2])}
  const pred=s.match(/^([A-Za-z]\w*) ([a-z]\w*[₀-₉]*)$/)
  if(pred)return {op:'pred',name:pred[1],left:parse(pred[1]),right:parse(pred[2])}
  return {op:'atom',text:s}
}
const prec={pred:5,meta:6,'→':1,'∨':2,'∧':3,'=':4,atom:6,'∀':0,'∃':0}
function show(t,p=0,limit={left:1600}){
  if(--limit.left<0)return '…'
  if(t.link)return show(t.link,p,limit)
  if(t.op==='pred')return show(t.left,5,limit)+' '+show(t.right,6,limit)
  const n=prec[t.op]
  const s=t.text??(t.body?t.op+' '+t.name+' : '+show(t.dom,0,limit)+', '+show(t.body,0,limit):show(t.left,n+1,limit)+' '+t.op+' '+show(t.right,n,limit))
  return n<p?'('+s+')':s
}
// Metavariables belong to a single inference pass. Share each one across fan-out.
function unify(a,b,isProp){
  const changes=[]
  function contains(t,m,seen=new Set()){
    if(seen.has(t))return false
    seen.add(t)
    if(t.link)return contains(t.link,m,seen)
    if(t.text)return t===m
    return contains(t.dom||t.left,m,seen)||contains(t.body||t.right,m,seen)
  }
  function match(x,y){
    if(x===y)return true
    if(x.link)return match(x.link,y)
    if(y.link)return match(x,y.link)
    if(x.op==='meta'){
      if(y.op==='meta'&&x.prop&&!y.prop)return match(y,x)
      if((x.prop&&!isProp(y))||contains(y,x))return false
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
  if(t.link)return substitute(t.link,x,value)
  if(t.op==='meta')return t
  if(t.text)return t.text===x?(typeof value==='string'?{op:'atom',text:value}:value):t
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
    if(node.positions!==undefined&&(node.kind!=='subst'||!Array.isArray(node.positions)||
      !node.positions.length||node.positions.length>128||new Set(node.positions).size!==node.positions.length||
      node.positions.some(i=>!Number.isInteger(i)||i<0||i>=128)))return false
    outs.add(node.id)
    if(node.kind==='bind')outs.add(localId(node.id))
    component(node.kind,task)[3].forEach((_,i)=>ins.add(node.id+'.'+i))
  }
  if(Object.entries(links).some(([k,v])=>!ins.has(k)||!outs.has(v)))return false
  if(Object.values(pos).some(layout=>!layout||Object.entries(layout).some(([id,xy])=>!outs.has(id)&&!ins.has(id+'.0')||!Array.isArray(xy)||xy.length!==2||!xy.every(n=>Number.isFinite(n)&&Math.abs(n)<=5000))))return false
  return nodes.every(n=>!loop(links,n.id,n.id,true))&&!escapesScope(board)
}
export function loop(links,src,to,ignoreFirst=false,seen=new Set()){
  if(!ignoreFirst&&src===to)return true
  if(!src||seen.has(src))return false
  seen.add(src)
  return [0,1].some(i=>loop(links,links[src+'.'+i],to,false,seen))
}
// Every wire joins a conclusion to a premise. Constraints travel both ways,
// but only a wired, checked term can discharge a premise.
const sub=n=>String(n).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d])
const deref=t=>t.link?deref(t.link):t
export const localId=id=>'l'+id.slice(1)
// Compute free variables through the connected proof DAG; a binder discharges
// only its own variable. Unfinished, unattached fragments are allowed.
export function escapesScope({links,nodes}){
  const memo=new Map(),binders=new Set(nodes.filter(n=>n.kind==='bind').map(n=>n.id))
  function free(id){
    if(!id||id[0]==='s')return []
    if(id[0]==='l')return [id]
    if(memo.has(id))return memo.get(id)
    const vars=new Set()
    memo.set(id,vars)
    for(const i of [0,1])for(const key of free(links[id+'.'+i]))vars.add(key)
    if(binders.has(id))vars.delete(localId(id))
    return vars
  }
  return Object.entries(links).some(([k,v])=>k.startsWith('t')&&[...free(v)].length)
}
// Compare definitions by normalization on fresh symbolic inputs. For Nat.rec,
// check both constructor equations with an arbitrary previous result.
function satisfies(board,task,root){
  const byId=new Map(board.nodes.map(n=>[n.id,n]))
  let fuel=4096
  const symbol=(f,x)=>[f,x]
  function run(id,env){
    if(--fuel<0)throw Error()
    if(id.startsWith('l'))return env[id]
    if(id.startsWith('s')){
      const v=task.given[+id.slice(1)]
      if(task.behavior==='both')return v.term==='And'?p=>q=>['and',p,q]:x=>symbol(id,x)
      if(v.type==='Bool')return v.term==='true'
      if(v.type.startsWith('Nat →'))return n=>x=>['step',n,x]
      return v.type.includes('→')?x=>symbol('f',x):'base'
    }
    const input=i=>run(board.links[id+'.'+i],env)
    switch(byId.get(id).kind){
      case 'bind':return x=>run(board.links[id+'.0'],{...env,[localId(id)]:x})
      case 'app':return input(0)(input(1))
      case 'twice':return x=>input(0)(input(0)(x))
      case 'choose':return x=>input(x?1:0)
      case 'recur':return n=>n===0?input(0):input(1)('k')('previous')
      default:throw Error()
    }
  }
  try{
    const f=run(root,{})
    const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
    if(task.behavior==='both'){
      const result=f('x')
      return same(result,['and',['s0','x'],['s1','x']])||same(result,['and',['s1','x'],['s0','x']])
    }
    if(task.behavior==='flip')return f(false)===true&&f(true)===false
    if(['rec','iterate'].includes(task.behavior))
      return f(0)==='base'&&same(f('successor'),task.behavior==='rec'?['step','k','previous']:['f','previous'])
    let expected='x'
    for(let i=0;i<(task.behavior==='twice'?2:4);i++)expected=symbol('f',expected)
    return same(f('x'),expected)
  }catch{return false}
}

export function infer(board,task){
  const values={},ports={},locals={},counts={},defs=new Map(),errors={},pending=[]
  const links=board.links, goals=task.goals.map(parse)
  const fresh=(prefix,prop=false)=>({op:'meta',prop,text:'?'+prefix+sub(counts[prefix]=(counts[prefix]||0)+1)})
  const prop=()=>fresh('P',true),type=()=>fresh('A'),item=()=>fresh('x')
  const contextText=task.context||''
  const declared=new Set([...contextText.matchAll(/\(([^():]+) : Type\)/g)].flatMap(m=>m[1].split(' ')))
  function isProp(t){
    t=deref(t)
    if(t.op==='→')return isProp(t.left)&&isProp(t.right)
    return t.op!=='atom'||(!declared.has(t.text)&&!['Nat','Bool','String','Prop','Type','Type 1'].includes(t.text))
  }
  const bad=(msg,id,empty=false)=>({msg,id,empty})
  function constrain(a,b,id){
    if(!unify(a,b,isProp))errors[id]??=bad('类型不匹配，需要 '+show(a)+'，收到 '+show(b)+'。',id)
  }
  function source(id,term,ty,local){
    values[id]={term,ty,scope:new Set(local?[id]:[])}
  }
  task.given.forEach((v,i)=>source('s'+i,v.term,parse(v.type),v.local))
  const names=new Set(task.given.map(t=>t.term))
  for(const {id,kind,positions} of board.nodes){
    const parameter=kind==='bind'?type():null
    const inputs=component(kind,task)[3].map((_,i)=>({key:id+'.'+i,ty:parameter?fresh('B'):type()}))
    const d={id,kind,inputs,positions,out:type()}
    defs.set(id,d)
    if(kind==='bind'){
      const key=localId(id)
      let name='x',index=1
      while(names.has(name)||contextText.split(/\W+/).includes(name))name='x'+sub(++index)
      names.add(name)
      source(key,name,parameter,true)
      d.local=key
      locals[key]={owner:id,name}
    }else if(kind.startsWith('bind'))d.local='s'+kind.slice(4)
  }
  function output(id){return values[id]?.ty||defs.get(id)?.out}
  // Assign one signature per component, sharing the same variables across ports.
  for(const d of defs.values()){
    const {id,kind,inputs}=d
    const set=(out,...args)=>{d.out=out;args.forEach((ty,i)=>inputs[i].ty=ty)}
    const [p,q]=['pair','left','right','inl','inr'].includes(kind)?[prop(),prop()]:[]
    switch(kind){
      case 'either':{
        const a=prop(),b=prop(),r=prop()
        set(join('→',join('∨',a,b),r),join('→',a,r),join('→',b,r));break
      }
      case 'absurd':set(prop(),parse('False'));break
      case 'contra':{
        const a=prop(),b=prop(),no=x=>join('→',x,parse('False'))
        set(no(a),join('→',a,b),no(b));break
      }
      case 'em':case 'dne':{
        const a=prop(),no=x=>join('→',x,parse('False'))
        if(kind==='em')set(join('∨',a,no(a)))
        else set(a,no(no(a)))
        break
      }
      case 'twice':{
        const a=type(),f=join('→',a,a)
        set(f,f);break
      }
      case 'choose':{
        const a=type()
        set(join('→',parse('Bool'),a),a,a);break
      }
      case 'recur':{
        const a=type(),n=parse('Nat')
        set(join('→',n,a),a,join('→',n,join('→',a,a)));break
      }
      case 'split':{
        const a=prop(),b=prop(),r=prop()
        set(r,join('∧',a,b),join('→',a,join('→',b,r)));break
      }
      case 'andSwap':{
        const a=prop(),b=prop()
        set(join('∧',b,a),join('∧',a,b));break
      }
      case 'subst':{
        set(prop(),join('=',item(),item()),prop())
        break
      }
      case 'congr':{
        const x=item(),y=item(),f=inputs[0].item=fresh('f')
        const apply=v=>join('pred',f,v)
        set(join('=',apply(x),apply(y)),join('→',type(),type()),join('=',x,y))
        break
      }
      case 'pair':set(join('∧',p,q),p,q);break
      case 'left':case 'right':set(kind==='left'?p:q,join('∧',p,q));break
      case 'inl':case 'inr':set(join('∨',p,q),kind==='inl'?p:q);break
      case 'refl':{
        const x=inputs[0].item=item()
        set(join('=',x,x),type());break
      }
      case 'symm':case 'trans':{
        const x=item(),y=item(),z=kind==='trans'?item():null
        if(kind==='symm')set(join('=',y,x),join('=',x,y))
        else set(join('=',x,z),join('=',x,y),join('=',y,z))
        break
      }
      default:pending.push(d)
    }
  }
  for(const {id,inputs} of defs.values())for(const input of inputs){
    const src=links[input.key]
    if(!src)continue
    constrain(input.ty,output(src),id)
    if(input.item&&values[src])constrain(input.item,parse(values[src].term),id)
  }
  goals.forEach((g,i)=>{
    const src=links['t'+i+'.0']
    if(src)constrain(g,output(src),'t'+i)
  })
  // Quantifiers use the expected family from the connected consumer only.
  // Defer unknown signatures so nesting and node placement order are independent.
  function resolve(d,fallback){
    const {id,kind,inputs,out}=d,[a,b]=inputs,t=deref(out)
    if(kind==='app'){
      const f=deref(a.ty)
      if(f.op==='∀'){
        constrain(f.dom,b.ty,id)
        d.universal=f
        const arg=values[links[b.key]]
        if(arg)constrain(out,substitute(f.body,f.name,paren(arg.term)),id)
        else if(!links[b.key]){
          b.item=item()
          constrain(out,substitute(f.body,f.name,b.item),id)
        }
      }else{
        if(f.op==='meta'&&!fallback)return false
        constrain(join('→',b.ty,out),f,id)
      }
    }else if(kind==='unpack'){
      const e=deref(a.ty)
      if(e.op==='meta'&&!fallback)return false
      if(e.op!=='∃')errors[id]=bad('需要存在命题的证明。',id,e.op==='meta')
      else{
        constrain(out,prop(),id)
        constrain(b.ty,{...e,op:'∀',body:join('→',e.body,out)},id)
      }
    }else if(kind==='induction'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∀'||show(t.dom)!=='Nat'||t.body.op!=='pred'||show(t.body.right)!==t.name)
        errors[id]=bad('需要形如 ∀ n : Nat, P n 的目标。',id,t.op==='meta')
      else{
        const f=show(t.body.left)
        constrain(a.ty,parse(f+' 0'),id)
        constrain(b.ty,parse('∀ '+t.name+' : Nat, '+f+' '+t.name+' → '+f+' (Nat.succ '+t.name+')'),id)
      }
    }else if(kind==='witness'){
      if(t.op==='meta'&&!fallback)return false
      if(t.op!=='∃'){
        errors[id]=bad('存在引入需要一个确定的存在命题。',id,t.op==='meta')
      }else{
        constrain(t.dom,a.ty,id)
        const x=values[links[a.key]]
        if(x)constrain(substitute(t.body,t.name,paren(x.term)),b.ty,id)
        else if(!links[a.key]){
          a.item=item()
          constrain(substitute(t.body,t.name,a.item),b.ty,id)
        }
        d.existential=t
      }
    }else{
      const local=values[d.local]
      if(t.op==='meta'){
        if(!fallback)return false
        const body=deref(a.ty)
        constrain(out,occurs(body,local.term)?{op:'∀',name:local.term,dom:local.ty,body}:join('→',local.ty,a.ty),id)
      }else if(t.op==='∀'||t.op==='→'){
        constrain(t.dom||t.left,local.ty,id)
        const body=t.body?substitute(t.body,t.name,local.term):t.right
        constrain(body,a.ty,id)
      }else errors[id]=bad('抽象的结果需要是函数或全称命题。',id)
    }
    return true
  }
  while(pending.length){
    const n=pending.length
    for(let i=pending.length-1;i>=0;i--)if(resolve(pending[i],false))pending.splice(i,1)
    if(pending.length===n){
      let i=pending.findIndex(d=>d.local)
      if(i<0)i=pending.findIndex(d=>d.kind==='app')
      resolve(pending.splice(Math.max(0,i),1)[0],true)
    }
  }
  // Derive the mathematical reading from the settled signature, not the level.
  for(const d of defs.values()){
    const ty=deref(d.out)
    if(d.kind==='bind'){
      const l=locals[d.local],local=values[d.local],domain=deref(local.ty)
      l.role=ty.op==='∀'?'arbitrary':ty.op==='→'&&domain.op!=='meta'&&isProp(domain)?'assumption':'parameter'
      if(l.role==='assumption'){
        let h='h',i=1
        while(names.has(h)||contextText.split(/\W+/).includes(h))h='h'+sub(++i)
        names.add(h)
        local.term=l.name=h
      }
    }
    if(d.kind==='app'){
      const f=deref(d.inputs[0].ty)
      if(f.op==='∀')d.rule='代入特例'
      else if(f.op==='→'&&!show(f).includes('?')&&isProp(f))d.rule='应用条件'
    }
  }
  // Infer a single motive from the actual changes. Only corresponding subterms
  // can vary, always in the direction of the supplied equality. Do not cross binders.
  function transport(d){
    const [eq,proof]=d.inputs,rel=deref(eq.ty)
    const from=show(rel.left),to=show(rel.right)
    if(from.includes('?')||to.includes('?'))return
    if(!show(proof.ty).includes('?')){
      // Number matching subterms in reading order. Occurrences are structural,
      // so x never matches x₂ and replacement never crosses a binder.
      const selected=d.positions
      let count=0
      function rewrite(node,mark){
        const t=deref(node)
        if(show(t)===from){
          const i=count++
          if(mark)return {op:'atom',text:'§'+i+'§'}
          return !selected||selected.includes(i)?rel.right:t
        }
        if(t.text||t.body)return t
        return {...t,left:rewrite(t.left,mark),right:rewrite(t.right,mark)}
      }
      const template=show(rewrite(proof.ty,true))
      if(count>0&&count<=128){
        d.sites={from,to,count,template,selected}
        if(selected?.some(i=>i>=count))errors[d.id]=bad('原命题已变化，请重新选择替换位置。',d.id)
        if(selected||deref(d.out).op==='meta'){
          count=0
          constrain(d.out,rewrite(proof.ty,false),d.id)
        }
      }
    }
    if(!links[proof.key]&&!show(d.out).includes('?')&&deref(rel.right).op==='atom')
      constrain(proof.ty,substitute(d.out,to,rel.left),d.id)
    if([proof.ty,d.out].some(t=>show(t).includes('?')))return
    let name='w'
    while(occurs(proof.ty,name)||occurs(d.out,name)||names.has(name))name+='1'
    let changed=false
    function motive(a,b){
      a=deref(a);b=deref(b)
      if(show(a)===show(b))return a
      if(show(a)===from&&show(b)===to){changed=true;return parse(name)}
      if(a.op!==b.op||a.body||a.text)return null
      const l=motive(a.left,b.left),r=motive(a.right,b.right)
      return l&&r?join(a.op,l,r):null
    }
    const m=motive(proof.ty,d.out)
    if(!m||!changed)errors[d.id]=bad('只有沿已知等式方向替换的部分可以改变。',d.id)
    else d.motive='fun '+name+' _ => '+show(m)
  }
  const constructors={congr:'congrArg',pair:'And.intro',left:'And.left',right:'And.right',inl:'Or.inl',inr:'Or.inr',refl:'Eq.refl',symm:'Eq.symm',trans:'Eq.trans',witness:'Exists.intro'}
  // Terms in equality endpoints must respect the function domain even when
  // their declarations live in the implicit context rather than on the canvas.
  const env=new Map()
  for(const [,ids,ty] of contextText.matchAll(/\(([^():]+) : ([^()]+)\)/g))
    for(const id of ids.split(' '))env.set(id,parse(ty))
  for(const v of Object.values(values))env.set(v.term,v.ty)
  function termType(t){
    t=deref(t)
    if(t.op==='atom')return env.get(t.text)
    if(t.op==='pred'){
      const f=termType(t.left)
      if(f&&deref(f).op==='→')return deref(f).right
    }
  }
  for(const d of defs.values())if(d.kind==='congr'){
    const [f,h]=d.inputs
    for(const side of [h.ty.left,h.ty.right]){
      const ty=termType(side)
      if(ty)constrain(f.ty.left,ty,d.id)
    }
    const inferred=termType(f.item)
    if(inferred)constrain(f.ty,inferred,d.id)
  }
  // When equality fixes the object, its declaration fixes the input type too.
  for(const d of defs.values())if(d.kind==='refl'){
    const input=d.inputs[0],expected=deref(input.item)
    const ty=termType(expected)
    if(ty)constrain(input.ty,ty,d.id)
  }
  const active=new Set()
  function read(id){
    if(values[id])return values[id]
    if(active.has(id))return bad('线路形成了循环。',id)
    active.add(id)
    const d=defs.get(id),{kind,inputs,out}=d
    const args=inputs.map(p=>links[p.key]?read(links[p.key]):null)
    const scope=new Set(args.flatMap(a=>[...(a?.scope||[])]))
    const v={ty:out,scope,rule:d.rule}
    if(d.local)scope.delete(d.local)
    const [a,b]=args
    let issue=args.find(a=>a?.msg&&!a.empty)||errors[id]||args.find(a=>a?.msg)
    if(kind==='subst'&&args.includes(null)&&!issue){transport(d);issue=errors[id]}
    if(!issue&&args.includes(null))issue=bad(component(kind,task)[0]+'还有未满足的输入。',id,true)
    if(!issue){
      const x=a&&paren(a.term),y=b&&paren(b.term)
      if(kind==='subst'){
        transport(d)
        if(!d.motive)errors[id]??=bad('还需要确定等式两端和替换后的目标。',id,true)
        v.term='Eq.rec (motive := '+(d.motive||'_')+') '+y+' '+x
      }else if(kind==='either')v.term='(fun z₀ => Or.elim z₀ '+x+' '+y+')'
      else if(kind==='unpack')v.term='Exists.elim '+x+' '+y
      else if(kind==='absurd')v.term='False.elim '+x
      else if(kind==='contra')v.term='(fun z₀ => '+y+' ('+x+' z₀))'
      else if(kind==='twice')v.term='(fun z₀ => '+x+' ('+x+' z₀))'
      else if(kind==='choose')v.term='Bool.rec (motive := fun _ => '+show(a.ty)+') '+x+' '+y
      else if(kind==='recur')v.term='Nat.rec (motive := fun _ => '+show(a.ty)+') '+x+' '+y
      else if(kind==='induction')v.term='Nat.rec (motive := '+show(deref(out).body.left)+') '+x+' '+y
      else if(kind==='em')v.term='Classical.em ('+show(deref(out).left)+')'
      else if(kind==='dne')v.term='Classical.byContradiction '+x
      else if(kind==='split')v.term='And.rec '+y+' '+x
      else if(kind==='andSwap')v.term='And.intro (And.right '+x+') (And.left '+x+')'
      else if(kind==='app'){
        if(d.universal)constrain(out,substitute(d.universal.body,d.universal.name,y),id)
        v.term=(a.term.startsWith('fun ')?x:a.term)+' '+y
      }else if(d.local){
        const l=values[d.local]
        v.term='fun ('+l.term+' : '+show(l.ty)+') => '+a.term
      }else{
        if(kind==='refl'||kind==='congr')constrain(inputs[0].item,parse(x),id)
        if(d.existential){
          const g=d.existential
          constrain(substitute(g.body,g.name,x),b.ty,id)
        }
        v.term=constructors[kind]+' '+x+(b?' '+y:'')
      }
      issue=errors[id]
      if(v.term.length>1600||show(out).length>750)issue=bad('表达式太长，请减少重复嵌套。',id)
    }
    if(d.sites)v.sites=d.sites
    if(issue)Object.assign(v,bad(issue.msg,issue.id,issue.empty))
    active.delete(id)
    return values[id]=v
  }
  for(const id of defs.keys())read(id)
  for(const [id,v] of Object.entries(values)){
    v.type=show(v.ty)
    if(locals[id])locals[id].type=v.type
  }
  let hole=0
  for(const d of defs.values()){
    for(const [i,p] of d.inputs.entries()){
      const src=links[p.key],v=values[src]
      const expected=show(p.ty)
      const prefix=d.kind==='app'&&!i?'f':p.item||d.kind==='witness'&&!i||!isProp(p.ty)?'x':'h'
      const serial=++hole
      const name=v?.term||(p.item?show(p.item):prefix==='x'?show(item()):'?'+prefix+sub(serial))
      ports[p.key]={type:expected,name,filled:!!v?.term&&!v.msg,connected:!!src}
    }
  }
  // A local variable can be shared inside its own body, never exported as a free term.
  function unresolved(id,seen=new Set()){
    if(seen.has(id))return false
    seen.add(id)
    return values[id].type.includes('?')||defs.get(id)?.inputs.some(p=>unresolved(links[p.key],seen))
  }
  const results=goals.map((g,i)=>{
    const id='t'+i,src=links[id+'.0'],a=values[src],goal=task.goals[i]
    if(!a)return {goal,...bad('目标 '+goal+' 还没有接线。',id,true)}
    if(a.msg)return {goal,...a}
    if(a.scope.size)return {goal,...a,...bad('局部变量 '+[...a.scope].map(k=>values[k].term).join('、')+' 超出了作用域。',id)}
    if(errors[id])return {goal,...a,...errors[id]}
    if(unresolved(src))return {goal,...a,...bad('证明中仍有无法确定的类型。',id,true)}
    if(task.behavior&&!satisfies(board,task,src))return {goal,...a,...bad('类型正确，但函数的计算结果不符合任务要求。',id)}
    return {goal,...a,pass:true}
  })
  const context=[task.context,...task.given.filter(v=>!v.local&&!v.constant).map(v=>'('+v.term+' : '+v.type+')')].filter(Boolean).join(' ')
  const code=results.map(r=>'example '+(context?context+' ':'')+': '+r.goal+' := '+(r.term||'_')).join('\n')
  return {values,ports,locals,results,code,pass:results.every(r=>r.pass),first:results.find(r=>r.msg&&!r.empty)||results.find(r=>r.msg)}
}

// An exercise may ask for a proof state only. Keep infer().pass strict even then.
export function assess(board,task){
  const proof=infer(board,task)
  if(task.assessment!=='subgoals')return proof
  const results=proof.results.map((r,i)=>{
    const id='t'+i,src=board.links[id+'.0']
    const local=src&&proof.locals[localId(src)]
    const body=proof.ports[src+'.0']
    const goal=parse(r.goal)
    if(!local||local.owner!==src||!body||body.connected||!r.empty||
      local.type!==show(goal.dom)||body.type!==show(substitute(goal.body,goal.name,local.name))){
      return {goal:r.goal,id,msg:'请展开全称目标，保留待证明的函数体。'}
    }
    const judgment=local.name+' : '+local.type+' ⊢ '+body.type
    return {goal:r.goal,judgment,pass:true}
  })
  const first=results.find(r=>!r.pass)
  const judgments=results.map(r=>r.judgment).filter(Boolean)
  return {...proof,results,first,judgments,pass:!first}
}
