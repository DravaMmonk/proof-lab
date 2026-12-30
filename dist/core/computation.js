// Evaluate only typed data circuits. Fresh atoms distinguish arbitrary inputs
// from constants, including when both have the same type.
const arg=x=>String(x).includes(' ')?'('+x+')':x
const call=name=>x=>name+' '+arg(x)
const unary=call('f'),second=call('g')
const probe=f=>'λx. '+f('x')
const pair=f=>x=>y=>call(call(f)(x))(y)
const some=call('some')
const step=pair('step')
const successor=x=>arg(x)+' + 1'
const previous='上一步的结果'
const binary=(f)=>({inputs:[false,true],tests:[false,true].flatMap(x=>[false,true].map(y=>[x,y,f(x,y)]))})
const rules={
  apply:{inputs:[unary,'a'],expected:[unary('a')]},
  chain:{inputs:['a',unary,second],expected:[second(unary('a'))]},
  partial:{inputs:[pair('f'),'b','a'],expected:[pair('f')('a')('b'),pair('f')('a')('x')]},
  passId:{inputs:[probe],expected:['λx. x']},
  passConst:{inputs:[probe,'b'],expected:['λx. b']},
  passCompose:{inputs:[second,probe,unary],expected:['λx. '+second(unary('x'))]},
  passBoth:{inputs:['c',f=>g=>[probe(f),probe(g)].join(', ')],expected:['λx. x, λx. c']},
  pack:{inputs:[null,some,'none']},
  identity:{inputs:[],tests:[['x','x']]},
  constant:{inputs:['b'],tests:[['x','b']]},
  nested:{inputs:[],tests:[['y','x','x']]},
  fixed:{inputs:['a',unary],tests:[['x',unary('a')]]},
  compose:{inputs:[unary,second],tests:[['x',second(unary('x'))]]},
  wrap:{inputs:[some,'none'],tests:[['x',some('x')]]},
  lift:{inputs:[_=>x=>x==='[x]'?unary('x'):null,'ok'],tests:[['[x]',unary('x')]]},
  fare:{},one:{},arithmetic:{},
  price:{inputs:[2,7],tests:[[false,2],[true,7]]},
  branches:{inputs:['a','b'],tests:[[false,'a'],[true,'b']]},
  flip:{inputs:[false,true],tests:[[false,true],[true,false]]},
  boolAnd:binary((x,y)=>x&&y),
  boolOr:binary((x,y)=>x||y),
  predNat:{inputs:[0],tests:[[0,0],['n + 1','n']]},
  mulNat:{inputs:['a',0],tests:[[0,0],['n + 1',previous+' + a']]},
  powNat:{inputs:['a'],tests:[[0,1],['n + 1',previous+' * a']]},
  rec:{inputs:['a',step],tests:[[0,'a'],['n + 1',step('n')(previous)]]},
  iterate:{inputs:['a',unary],tests:[[0,'a'],['n + 1',unary(previous)]]},
  addNat:{inputs:['a'],tests:[[0,'a'],['n + 1',successor(previous)]]},
  bits:{inputs:['decreases',d=>n=>d==='decreases'?(n===0?0:successor('bits (n / 2)')):null,body=>n=>body(n)],
    tests:[[0,0],['n > 0',successor('bits (n / 2)')]]}
}
// Each column binds its own sources and arguments. The same call drives
// the preview, live readings and concrete check before the general law.
const naturals=Array.from({length:20},(_,n)=>n)
const pairs=[[0,0],[3,1],[1,3],[2,2],[4,0],[0,2],[1,0],[0,1],[1,1],[2,1],
  [2,0],[3,0],[4,1],[2,3],[1,4],[3,2],[2,4],[4,2],[1,2],[3,3]]
// Keep powers small enough to run the player's nested multiplication circuit.
export const naturalPairs=[...pairs.slice(0,10),[5,2],[3,5],[6,6],[8,3],[3,10],
  [9,0],[0,7],[7,6],[6,7],[12,4]]
const callCase=(inputs,args,expected,fields)=>({inputs,args,expected,fields})
const simple=(names,tests,inputs=[])=>tests.map(test=>{
  const args=test.slice(0,-1)
  return callCase(inputs,args,test.at(-1),Object.fromEntries(names.map((key,i)=>[key,args[i]])))
})
const arithmetic=(fn,extra=[],samples=naturalPairs)=>samples.map(([a,n])=>callCase([a,...extra],[n],fn(a,n),{a,n}))
const transforms=[['x+1',x=>x+1],['2x',x=>2*x],['x²',x=>x*x],['x+3',x=>x+3]]
const examples={
  identity:simple(['x'],[0,7,85,...naturals.filter(x=>x!==0&&x!==7).slice(0,17)].map(x=>[x,x])),
  constant:pairs.map(([b,x])=>callCase([b],[x],b,{b,x})),
  nested:simple(['y','x'],[[2,5],...pairs.slice(1)].map(([y,x])=>[y,x,x])),
  fixed:pairs.map(([a,y],i)=>{
    const [expr,f]=transforms[i%4]
    return callCase([a,f],[y],f(a),{a,'f(x)':expr,y})
  }),
  compose:[0,2,5,...naturals.filter(x=>![0,2,5].includes(x))].map((x,i)=>{
    const [left,f]=transforms[Math.floor(i/5)], [right,g]=transforms[(1+Math.floor(i/3))%4]
    return callCase([f,g],[x],g(f(x)),{'f(x)':left,'g(x)':right,x})
  }),
  wrap:simple(['x'],[0,85,true,false,'"Hello"',...naturals.slice(1,16)].map(x=>[x,some(x)]),[some,'none']),
  lift:naturals.map(n=>{
    const [expr,f]=transforms[n%4],x='['+n+']'
    return callCase([_=>v=>f(Number(v.slice(1,-1))),'ok'],[x],f(n),{'f(x)':expr,'[x]':x})
  }),
  price:simple(['x'],rules.price.tests,rules.price.inputs),
  branches:pairs.slice(0,10).flatMap(([a,b])=>[false,true].map(x=>callCase([a,b],[x],x?b:a,{a,b,x}))),
  flip:simple(['x'],rules.flip.tests,rules.flip.inputs),
  boolAnd:simple(['x','y'],rules.boolAnd.tests,rules.boolAnd.inputs),
  boolOr:simple(['x','y'],rules.boolOr.tests,rules.boolOr.inputs),
  predNat:simple(['n'],naturals.map(n=>[n,Math.max(0,n-1)]),[0]),
  mulNat:arithmetic((a,n)=>a*n,[0]),
  powNat:arithmetic((a,n)=>a**n,[],pairs),
  rec:pairs.map(([a,n],i)=>{
    const d=1+i%3
    return callCase([a,k=>r=>r+k+d],[n],a+n*(n-1)/2+n*d,{a,'F(k,r)':'r+k+'+d,n})
  }),
  iterate:pairs.map(([a,n],i)=>{
    const double=i%2===0
    return callCase([a,double?x=>2*x:x=>x+1],[n],double?a*2**n:a+n,{a,'f(x)':double?'2x':'x+1',n})
  }),
  addNat:arithmetic((a,n)=>a+n),
  bits:simple(['n'],naturals.map(n=>[n,32-Math.clz32(n)]),
    ['decreases',d=>n=>d==='decreases'?32-Math.clz32(n):null,body=>n=>body(n)])
}
const describe=({args,fields},value)=>({input:args.join('、'),fields,output:String(value)})
export function definitionExamples(behavior){
  return examples[behavior].map(c=>describe(c,c.expected))
}
export const computationKind=id=>Object.hasOwn(rules,id)?rules[id].tests?'definition':'construction':null

// Concrete examples use the same constants and equations as the Lean prelude.
const constants={
  false:false,true:true,
  'Nat.succ':n=>n+1,
  'Nat.sub':a=>b=>Math.max(0,a-b),
  'Q.atSeven':f=>f(7),
  'Q.sumAt':f=>g=>f(5)+g(7)
}
function literal({term}){
  return /^\d+$/.test(term)?Number(term):constants[term]
}
// All nested calls share one budget. Each call gets its own source and binder environment.
function evaluator(task,sources,record){
  let fuel=8192,depth=0
  function execute(body,root,params,locals={}){
    const byId=new Map(body.nodes.map(n=>[n.id,n]))
    function run(id,env){
      const value=read(id,env)
      return record&&body===task?record(id,value):value
    }
    function read(id,env){
      if(--fuel<0)throw Error('Evaluation limit')
      if(id.startsWith('l'))return env[id]
      if(id.startsWith('s'))return params[Number(id.slice(1))]
      const node=byId.get(id),input=i=>run(node.args[i],env)
      switch(node.op){
        case 'low':return false
        case 'high':return true
        case 'zero':return 0
        case 'bind':return x=>{
          if(record&&body===task)record(node.binds,x)
          return run(node.args[0],{...env,[node.binds]:x})
        }
        case 'app':return input(0)(input(1))
        case 'succ':{
          const n=input(0)
          return typeof n==='number'?n+1:successor(n)
        }
        case 'choose':return x=>{
          if(typeof x!=='boolean')throw Error('Expected Bool')
          return input(x?1:0)
        }
        case 'recur':return n=>{
          const base=input(0)
          if(n===0)return base
          const next=input(1)
          if(Number.isSafeInteger(n)&&n>0&&n<=fuel){
            let result=base
            for(let i=0;i<n;i++){
              if(--fuel<0)throw Error('Iteration limit')
              result=next(i)(result)
            }
            return result
          }
          // Compare the actual recursive call at n with the one in the successor step.
          // Two recursors with different initial values or bodies cannot share a hypothesis.
          if(n!=='n'&&n!=='n + 1')throw Error('Unknown predecessor')
          const level=++depth
          const step=next('i'+level)('r'+level)
          depth--
          if(typeof base==='function'||typeof step==='function')throw Error('Higher-order recursion')
          const prior='rec['+encodeURIComponent(base)+';'+encodeURIComponent(step)+']'
          if(prior.length>2048)throw Error('Expression limit')
          return n==='n'?prior:next('n')(prior)
        }
        default:{
          const program=task.programs?.[node.op]
          if(!program)throw Error('Missing construction')
          const args=node.args.map((_,i)=>input(i))
          // For open arithmetic terms use previously established equations. Closed
          // examples always run the stored circuit, including all nested definitions.
          if(['addNat','mulNat','powNat'].includes(node.op)&&args.some(x=>typeof x!=='number')){
            const op={addNat:'+',mulNat:'*',powNat:'^'}[node.op]
            return arg(args[0])+' '+op+' '+arg(args[1])
          }
          const params=program.inputs.map(term=>term===null?args.shift():literal({term}))
          return args.reduce((fn,x)=>fn(x),execute(program,program.root,params))
        }
      }
    }
    return run(root,locals)
  }
  return (root,locals)=>execute(task,root,sources,locals)
}

// Trace only the player's circuit. The expected column is never a source of
// readings. A curried gate shows its last completed call in this case.
export function circuitReadings(report,replay){
  const {ir,values}=report
  const sample=examples[ir.behavior]
  const cases=sample??[{}]
  return (replay?[cases[replay.index]]:cases).map(({inputs,args})=>{
    const sources=inputs??(ir.sample?ir.given.map(literal):null)
    const current=new Map(),locals={}
    const facts=Object.entries(ir.facts)
    for(const [id,fact] of facts){
      const term=values[id]?.term?.replace(/fun \(([^ ]+) : [^)]*\) => /g,'λ$1. ')
      current.set(id,fact.valid&&term?(term.length>32?'λ':term):'—')
    }
    if(sources){
      const traced=new Set()
      function record(id,value){
        if(id.startsWith('l'))locals[id]=value
        if(typeof value==='function')return x=>record(id,value(x))
        if(value!=null&&ir.facts[id]?.valid){
          current.set(id,String(value))
          traced.add(id)
          replay?.events.push({id,value:String(value)})
        }
        return value
      }
      const run=evaluator(ir,sources,record)
      for(const {root} of ir.goals){
        if(!root)continue
        // Even an unfinished abstraction can bind its input before its body fails.
        try{
          const value=run(root)
          if(sample)args.reduce((fn,x)=>fn(x),value)
          else if(typeof value==='function'&&ir.sample.argument!=null)value(ir.sample.argument)
        }catch{current.set(root,'—')}
      }
      // Evaluate disconnected branches without overwriting the last call
      // made by the circuit itself, or charging them to its execution budget.
      const inspect=evaluator(ir,sources)
      for(const [id,fact] of facts){
        if(!fact.valid||traced.has(id)||!fact.free.every(k=>Object.hasOwn(locals,k)))continue
        try{
          const value=inspect(id,locals)
          if(typeof value!=='function'&&value!=null)current.set(id,String(value))
        }catch{current.set(id,'—')}
      }
    }
    ir.goals.forEach(({root},i)=>current.set('t'+i,current.get(root)??'—'))
    return {current}
  })
}

export function compute(task,index){
  const rule=rules[task.behavior]
  const pack=task.behavior==='pack'
  const inputs=task.sample?task.given.map(literal):rule.inputs.slice()
  if(pack)inputs[0]=task.given[0].term
  const evaluate=sources=>evaluator(task,sources)(task.goals[index].root)
  try{
    const value=evaluate(inputs)
    if(task.sample){
      const output=typeof value==='function'?value(task.sample.argument):value
      const expected=task.sample.expected[index]
      if(output!==expected)return {msg:task.sample.label+'，应得到 '+expected+'，实际得到 '+output+'。'}
      return {output:String(output)}
    }
    if(pack)return value===some(inputs[0])?{output:value}:{msg:'盒子的类型正确，但里面没有给定的值。请保留输入。'}
    if(rule.expected){
      const output=typeof value==='function'?value('x'):value
      return output===rule.expected[index]?{}:{msg:'类型正确，但构造出的值不符合目标。请检查传入的参数和顺序。'}
    }
    const prior={rec:'rec a step n',iterate:'iterate f a n',addNat:'add a n',mulNat:'mul a n',powNat:'pow a n'}[task.behavior]
    const previousTerm=prior?value('n'):null
    const display=x=>String(x).replace(/rec\[[^\]]*\]/g,'递归结果').replace(previous,prior?'('+prior+')':previous)
    const checks=[],calls=[]
    for(const c of examples[task.behavior]){
      const result=c.args.reduce((f,x)=>f(x),evaluate(c.inputs))
      if(result!==c.expected){
        const input=c.args.length>1?c.args.join('、'):Object.entries(c.fields).map(([key,v])=>key+' = '+v).join('，')
        return {msg:'类型正确，但输入 '+input+' 时应得到 '+display(c.expected)+'，实际得到 '+display(result)+'。'}
      }
      calls.push(describe(c,result))
    }
    for(const test of rule.tests){
      const args=test.slice(0,-1),expected=test.at(-1)
      const result=args.reduce((f,x)=>f(x),value)
      const target=prior&&typeof expected==='string'?expected.replace(previous,()=>previousTerm):expected
      const input=args.join('、')
      if(result!==target)return {msg:'类型正确，但输入 '+input+' 时应得到 '+display(expected)+'，实际得到 '+display(result)+'。'}
      checks.push({input,output:display(expected)})
    }
    return {checks,calls}
  }catch{
    return {msg:'无法核对这条线路的计算结果，请检查函数和输入。'}
  }
}
