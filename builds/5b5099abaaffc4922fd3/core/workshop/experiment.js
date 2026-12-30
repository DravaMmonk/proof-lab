import {naturalPairs} from '../computation.js'
import * as M from './exact.js'

// A contract describes facts about the user's outputs ($0, $1, ...), never
// a list of accepted graphs. Each model parameterizes an entire case. Examples
// can explain a failure but cannot prove an infinite family of instances.
const {num,print}=M
const bool=[false,true],zero=num(0),one=num(1)
const sampleLists=[[],[2],[2,3],[0,1,2],[4,4,4,4],[0],[1],[0,0],[3,0],[1,1,1],
  [5],[3,2],[0,4],[1,2,3],[2,0,2],[1,0,0,1],[7,1],[2,2,3],[1,2,0,3],[1,1,1,1,1]].map(xs=>xs.map(num))
const lengthOf=xs=>xs.list?xs.count:num(xs.length)
const totalOf=xs=>xs.list?xs.total:xs.reduce(M.add,zero)
const half=a=>M.div(M.sub(a,M.even(a)?zero:one),num(2))
const appendHead=(x,xs)=>xs.list?
  {list:print(x)+' ∷ '+xs.list,count:M.add(one,xs.count),total:M.add(x,xs.total)}:[x,...xs]
const cases=(types,choices)=>{
  let rows=[{}]
  for(const [name,type] of Object.entries(types)){
    const values=choices(name,type)
    if(values.length*rows.length>512)throw Error('检验的分支太多。')
    rows=rows.flatMap(r=>values.map(v=>({...r,[name]:v})))
  }
  return rows
}
function tables(n){
  if(!n)return bool
  const sub=tables(n-1)
  return sub.flatMap(a=>sub.map(b=>{
    const f=x=>x?b:a
    const short=v=>typeof v==='function'?v.label:v?'1':'0'
    f.label=short(a)+short(b)
    return f
  }))
}
function values(name,type,sample){
  if(type==='Prop'||type==='Bool')return bool
  // Length and total are arbitrary nonnegative variables. The overestimate
  // is sound even though an empty list must have total zero.
  if(type==='List Nat')return sample?sampleLists:[{list:name,count:M.variable('L'+name,'~'),total:M.variable('S'+name,'~')}]
  if(type.startsWith('Bool → '))return tables(type.split(' → ').length-1)
  if(sample){
    const positive=type.endsWith('+'),nonzero=type.endsWith('!')
    const natural=type.startsWith('Nat'),rational=type.startsWith('Rat')||type==='fraction'
    const list=[]
    for(let i=0;list.length<20;i++){
      if(!i&&(positive||nonzero))continue
      list.push(num(i))
      if(!natural&&!positive&&i)list.push(num(-i))
      if(rational&&i)list.push(M.div(num(i),num(i+1)))
    }
    return list
  }
  if(type==='fraction'){
    const p=M.variable(name+'₁'),q=M.variable(name+'₂','+')
    return [{...M.div(p,q),pieces:[p,q]}]
  }
  if(type==='signed'){
    const magnitude=M.variable(name,'~')
    return [magnitude,M.neg(magnitude)]
  }
  const d=type.endsWith('+')?'+':type.endsWith('!')?'!':type.startsWith('Nat')?'~':'?'
  return [M.variable(name,d)]
}
const operations={
  '+':M.add,'-':M.sub,'*':M.mul,'/':M.div,'^':M.power,'<':M.lt,'≤':M.le,'=':M.equal,'≠':(a,b)=>!M.equal(a,b),
  if:(b,x,y)=>b?x:y,neg:M.neg,abs:M.abs,min:M.min,max:M.max,even:M.even,cut:(a,b)=>M.max(zero,M.sub(a,b)),
  bits:x=>{
    const k=M.literal(x)
    if(k==null||k<0n)throw Error('这里需要一个确定的自然数。')
    return num(k===0n?0:k.toString(2).length)
  },
  half,sumList:totalOf,length:lengthOf,succ:a=>M.add(a,one),not:a=>!a,and:(a,b)=>a&&b,or:(a,b)=>a||b,imp:(a,b)=>!a||b,
  iff:(a,b)=>a===b,apply:(f,...args)=>args.reduce((g,x)=>g(x),f),
  int:a=>a,rat:a=>a,nat:a=>M.max(zero,a),bit:a=>a,holds:a=>a
}
export function evaluate(tree,env){
  if(typeof tree==='number')return num(tree)
  if(typeof tree==='boolean')return tree
  if(typeof tree==='string'){
    if(!Object.hasOwn(env,tree))throw Error('未知的量 '+tree)
    return env[tree]
  }
  const [op,...children]=tree
  return operations[op](...children.map(v=>evaluate(v,env)))
}
function constant(s){
  if(s==='true'||s==='false')return s==='true'
  if(/^-?\d+$/.test(s))return num(s)
  if(s==='Nat.succ')return operations.succ
  throw Error('未定义的常量 '+s)
}
// Arithmetic abbreviations have already been proved once. Evaluate the user's
// actual implementation on small inputs and use its established law on open
// terms. A freely chosen witness, e.g. inside a rational interval, has no such
// canonical abbreviation and always executes the stored circuit.
const standard={
  predNat:a=>operations.cut(a,one),addNat:M.add,mulNat:M.mul,powNat:M.power,twice:a=>M.add(a,a),
  halfN:half,lengthL:lengthOf,sumL:totalOf,
  subN:operations.cut,evenB:M.even,atMost:M.le,minN:M.min,maxN:M.max,negI:M.neg,plusI:M.add,timesI:M.mul,
  absI:M.abs,distI:(a,b)=>M.abs(M.sub(a,b)),oneQ:()=>one,plusQ:M.add,timesQ:M.mul,negQ:M.neg,invQ:a=>M.div(one,a),divQ:M.div
}
const builtins={
  emptyL:()=>[],pushL:appendHead,testWire:a=>a,low:()=>false,high:()=>true,pFalse:()=>false,pAnd:operations.and,pOr:operations.or,pIf:operations.imp,
  eqBit:M.equal,eachBit:f=>bool.every(x=>f(x)),someBit:f=>bool.some(x=>f(x)),zero:()=>zero,succ:operations.succ,
  lessN:M.lt,equalN:M.equal,balance:M.sub,credit:a=>M.max(zero,a),debt:a=>M.max(zero,M.neg(a)),
  ratio:M.div,topQ:a=>M.quotientParts(a)[0],bottomQ:a=>M.quotientParts(a)[1]
}
const cached=new WeakMap()
function nodesOf(body){
  if(!cached.has(body))cached.set(body,new Map(body.nodes.map(n=>[n.id,n])))
  return cached.get(body)
}
function machine(task,params,abstract,budget,trace,events){
  function fold(base,step,id){
    const fn=xs=>{
      if(!Array.isArray(xs))throw Error('任意长的列表要靠递归规律计算。可先封装总和或长度。')
      // Only the requested concrete call needs a history. Keep each step's
      // local readings together, including steps that ignore the head.
      const call=events&&id?{id,items:xs.map(print),base:print(base),steps:[]}:null
      if(call)events.push(call)
      return xs.reduceRight((r,x)=>{
        spend()
        const start=events?.length
        const result=step(x)(r)
        if(call)call.steps.push({value:print(result),readings:events.splice(start)})
        return result
      },base)
    }
    fn.equations={shape:'list',base,step}
    return fn
  }
  function decreasing(base,step){
    const memo=new Map([[0n,base]])
    function fn(n){
      const i=M.literal(n)
      if(i===undefined||i<0n)throw Error('还不能直接在任意位置展开这次递归。')
      if(memo.has(i))return memo.get(i)
      spend()
      const value=step(n)(j=>{
        if(!M.lt(j,n))throw Error('递归位置必须严格小于当前位置。')
        return fn(j)
      })
      memo.set(i,value)
      return value
    }
    fn.equations={shape:'decrease',base,step}
    return fn
  }
  function rec(base,step){
    const fn=n=>{
      const k=M.literal(n)
      if(k===undefined)throw Error('无法在任意步数上直接运行递归。请先证明这条递推规律。')
      if(k<0n||k>512n)throw Error('递归次数超出观察范围。')
      let result=base
      for(let i=0;i<Number(k);i++){spend();result=step(num(i))(result)}
      return result
    }
    fn.equations={base,step}
    return fn
  }
  function spend(){if(--budget.left<0)throw Error('计算量较大，请试试拆开这条线路。')}
  function execute(body,root,inputs,locals={}){
    const nodes=nodesOf(body)
    function run(id,env){
      const value=read(id,env)
      if(events&&body===task&&value!=null&&typeof value!=='function'&&!id.startsWith('l'))
        events.push({id,value:print(value)})
      return value
    }
    function read(id,env){
      spend()
      if(!id)throw Error('还缺一根接线。')
      if(id.startsWith('l'))return env[id]
      if(id.startsWith('s'))return inputs[Number(id.slice(1))]
      const {op,args,binds}=nodes.get(id)
      if(binds)return x=>{
        if(trace&&body===task)trace.set(binds,x)
        if(events&&body===task)events.push({id:binds,value:print(x)})
        const result=run(args[0],{...env,[binds]:x})
        if(trace&&body===task)trace.set(id,result)
        return result
      }
      const arg=i=>run(args[i],env)
      if(op==='app')return arg(0)(arg(1))
      if(op==='choose')return b=>arg(b?1:0)
      if(op==='recur')return rec(arg(0),arg(1))
      if(op==='foldL')return fold(arg(0),arg(1),body===task?id:null)
      if(op==='earlier')return decreasing(arg(0),arg(1))
      const xs=args.map((_,i)=>arg(i))
      if(Object.hasOwn(builtins,op))return builtins[op](...xs)
      const def=task.programs?.[op]
      if(!def)throw Error('请先完成这个元件的来源任务。')
      if(standard[op]&&(abstract||xs.some(x=>x?.p&&(M.literal(x)===undefined||M.literal(x)>12n))))return standard[op](...xs)
      const ps=def.inputs.map(t=>t===null?xs.shift():constant(t))
      return xs.reduce((v,x)=>v(x),execute(def,def.root,ps))
    }
    return run(root,locals)
  }
  return (root,locals)=>execute(task,root,params,locals)
}
function evaluateCase(task,model,env,sample,budget,trace,events){
  const args=task.given.map(g=>g.constant?constant(g.term):evaluate(model.args?.[g.term]??g.term,env))
  const names=Object.fromEntries(task.given.map((g,i)=>[g.term,args[i]]))
  if(!sample&&model.fractions)for(const [key,p,q] of model.fractions){
    const arg=names[key]
    arg.pieces=[env[p],env[q]]
  }
  const run=machine(task,args,!sample,budget,trace,events)
  const input=task.given.filter(g=>!g.constant).map(({term})=>term+' = '+print(names[term])).join('，')
  return {run,names:{...env,...names},input}
}
const unsupported='这里的线路不能按目标的数学规则计算，请检查函数与实参。'
const reason=e=>e instanceof TypeError||e instanceof RangeError?unsupported:e.message
function judge(task,model,env,sample,budget){
  const {run,names,input}=evaluateCase(task,model,env,sample,budget)
  const {rules,recurrence}=task.workshop
  const outputs=task.goals.map(g=>run(g.root))
  outputs.forEach((v,i)=>names['$'+i]=v)
  if(recurrence){
    const fn=outputs[0],eq=fn.equations
    if(!eq||eq.shape!==recurrence.shape)throw Error('这里要交付一个递归或迭代器，让零步和任意下一步都能单独验证。')
    const prev=recurrence.type==='Bool'?bool:[zero,M.add(one,M.variable('r','~'))]
    if(!M.equal(eq.base,evaluate(recurrence.base,names)))return {error:(recurrence.shape==='list'?'空表':'零步')+'的返回值不符合要求。'}
    const i=M.variable('n','~'),pair=M.mul(num(2),i)
    if(recurrence.shape==='decrease'){
      // An arbitrary history, with equal queries sharing a value. We must
      // establish strict descent for every queried position.
      for(const n of [M.add(pair,one),M.add(pair,num(2))]){
        const entries=[]
        const h=j=>{
          if(!M.lt(j,n))throw Error('查询位置必须比当前位置小。不能依赖当前项或未来的结果。')
          const saved=entries.find(([k])=>M.identical(k,j))
          if(saved)return saved[1]
          const value=M.variable('h'+entries.length,'~')
          entries.push([j,value])
          return value
        }
        const actual=eq.step(n)(h)
        if(!M.identical(actual,evaluate(recurrence.step,{...names,n,h})))return {error:'递推与任意历史结果不符。请检查选择的位置和返回值。'}
      }
      return {work:'零步成立，每次查询严格变小，递推对任意先前结果成立'}
    }
    for(const n of recurrence.parity?[pair,M.add(pair,one)]:[i])for(const r of prev){
      const v=eq.step(n)(r),expected=evaluate(recurrence.step,{...names,n,r})
      if(!M.equal(v,expected))return {error:'递推没有覆盖任意一步。请检查初值、步号和上一项的用途。'}
    }
    return {work:recurrence.shape==='list'?'空表与任意表头、尾表的递归步骤均成立':'零步与归纳步均成立'}
  }
  const gaps=[]
  let identities=0
  for(const {test,message} of rules){
    const [op,...rest]=test
    const xs=rest.map(t=>evaluate(t,names))
    const ok=op==='same'?(typeof xs[0]==='boolean'?xs[0]===xs[1]:M.identical(...xs)):operations[op](...xs)
    if(ok!==true){
      const output=outputs.map(print).join('，')
      const detail=op==='same'&&typeof xs[0]!=='boolean'?'两边为 '+xs.map(print).join(' 和 ')+'。':''
      return {error:(input?input+' 时，':'')+'你的输出为 '+output+'。'+message+detail}
    }
    if(typeof xs[0]==='boolean')continue
    if(op==='same')identities++
    if(op==='<'||op==='≤')gaps.push(print(M.sub(xs[1],xs[0]))+(op==='<'?' > 0':' ≥ 0'))
  }
  const details=[]
  if(identities)details.push(identities===1?'等式两端之差化为 0':identities+' 个等式的两端之差都化为 0')
  if(gaps.length){
    const domains=Object.entries(model.vars).map(([name,type])=>{
      if(type.endsWith('+'))return name+' > 0'
      if(type==='Nat')return name+' ∈ ℕ'
      return ''
    }).filter(Boolean)
    if(model.args&&input)details.unshift(input+(domains.length?'（'+domains.join('，')+'）':'')+'时')
    details.push((gaps.length===1?'右边减左边得 ':'按顺序用右边减左边，得到 ')+gaps.join('、'))
  }
  return {work:details.join('，')}
}

function models(task){
  return task.workshop.models||[{vars:Object.fromEntries(task.given.filter(g=>!g.constant).map(g=>[g.term,g.type]))}]
}
// Concrete inspection is deliberately separate from the proof path. At most a
// few calls are made per model. The symbolic pass below still has to succeed.
function* instances(task,limit,extra={}){
  const groups=models(task).map(m=>{
    const vars=Object.entries({...m.vars,...extra})
    const lists=vars.map(([s,t])=>values(s,t,true))
    const size=lists.reduce((a,b)=>a*b.length,1)
    const paired=vars.length===2&&vars.every(([,type])=>type==='Nat')
    return {m,vars,lists,size,paired}
  })
  // Interleave boundary cases. For a small finite truth table visit every
  // combination in reading order, with the rightmost input changing fastest.
  for(let i=0;i<limit;i++)for(const {m,vars,lists,size,paired} of groups){
    if(i>=size)continue
    if(paired&&i<naturalPairs.length){
      yield [m,Object.fromEntries(vars.map(([k],j)=>[k,num(naturalPairs[i][j])]))]
      continue
    }
    let k=i
    const entries=Array(vars.length)
    for(let j=vars.length-1;j>=0;j--){
      const list=lists[j]
      // Stagger dimensions so a short sample includes unequal pairs in both orders.
      const offset=size>limit?[0,7,13][(vars.length-1-j)%3]*i:0
      entries[j]=[vars[j][0],list[(k+offset)%list.length]]
      k=Math.floor(k/list.length)
    }
    yield [m,Object.fromEntries(entries)]
  }
}
export function checkWorkshop(task){
  const budget={left:100000}
  const notes=new Set()
  let count=0,abstract=false
  try{
    for(const m of models(task)){
      for(const row of cases(m.vars,(name,type)=>{
        if(!['Bool','Prop'].includes(type)&&!type.startsWith('Bool → '))abstract=true
        return values(name,type,false)
      })){
        count++
        const result=judge(task,m,row,false,budget)
        if(result.error)throw Error(result.error)
        if(result.work&&notes.size<5)notes.add(result.work)
      }
    }
    if(!count)throw Error('本题缺少验证范围。')
    const domain=count===1?'任意输入':count+' 类输入'
    const scope=task.workshop.recurrence?'递归方程':abstract?'符号验证 · '+domain:
      count===1?'精确计算':'穷举验证 · '+count+' 种输入'
    return {scope,work:[...notes].join('。')}
  }catch(e){
    if(abstract&&!task.workshop.recurrence){
      const fuel={left:50000}
      for(const [m,env] of instances(task,12)){
        try{
          const {error}=judge(task,m,env,true,fuel)
          if(error)return {msg:'反例 · '+error}
        }catch{if(fuel.left<0)break}
      }
    }
    return {msg:reason(e)}
  }
}

// Function arguments belong to the public call, independently of how many
// binders or intermediate gates the current implementation happens to use.
function callInputs(ir){
  const model=models(ir)[0]
  const extra={},args=[]
  const available=Object.keys(model.vars).filter(k=>!ir.given.some(g=>g.term===k))
  const goal=ir.goals.find(g=>ir.types[g.type].op==='→')
  for(let type=ir.types[goal?.type];type?.op==='→';type=ir.types[type.right]){
    const domain=ir.types[type.left]
    const name=domain.op==='pred'&&ir.types[domain.left].text==='List'?'List Nat':domain.text
    const key=available.shift()??(name==='List Nat'?'xs':domain.text==='Nat'?'n':args.length?'y':'x')
    if(!Object.hasOwn(model.vars,key))extra[key]=name
    args.push(key)
  }
  return {args,extra}
}

export function observe(ir,inspect=[],limit,replay){
  if(!ir.workshop)return []
  const {args,extra}=callInputs(ir)
  const finite=models(ir).every(m=>Object.values({...m.vars,...extra}).every(t=>t==='Prop'||t.startsWith('Bool')))
  const count=limit??(finite?512:20)
  const rows=[],seen=new Set()
  // Allow repeated boundary points in different models without displaying duplicates.
  for(const [m,env] of instances(ir,finite?count:count*3,extra)){
    if(rows.length>=count)break
    const trace=new Map()
    const {input,run}=evaluateCase(ir,m,env,true,{left:15000},trace,replay?.events)
    const label=[input,...args.map(k=>k+' = '+print(env[k]))].filter(Boolean).join('，')||'常量'
    if(seen.has(label))continue
    seen.add(label)
    if(replay&&label!==replay.label)continue
    const results=new Map()
    function show(id,goal=false){
      if(!id||!ir.facts[id]?.valid)return '—'
      if(results.has(id))return results.get(id)
      try{
        if(!ir.facts[id].free.every(k=>trace.has(k)))return '—'
        const v=trace.has(id)?trace.get(id):run(id,Object.fromEntries(trace))
        if(typeof v!=='function')return print(v)
        if(goal||v.equations&&args.length)return print(args.reduce((f,k)=>f(env[k]),v))
        const type=ir.types[ir.facts[id].type]
        if(type.op==='→'&&ir.types[type.left].text==='Bool'){
          const pair=bool.map(x=>v(x))
          if(typeof pair[0]==='function')return pair.map(f=>bool.map(x=>print(f(x))).join(' ')).join(' / ')
          return pair.map(print).join(' / ')
        }
        return v.label||'λ'
      }catch{return '—'}
    }
    const outputs=ir.goals.map(g=>{
      const result=show(g.root,ir.types[g.type].op==='→')
      results.set(g.root,result)
      return result
    })
    rows.push([label,...inspect.map(id=>show(id)),...outputs])
    if(replay)break
  }
  return rows
}
