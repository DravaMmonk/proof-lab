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
  fare:{},
  price:{inputs:[2,7],tests:[[false,2],[true,7]]},
  branches:{inputs:['a','b'],tests:[[false,'a'],[true,'b']]},
  flip:{inputs:[false,true],tests:[[false,true],[true,false]]},
  rec:{inputs:['a',step],tests:[[0,'a'],['n + 1',step('n')(previous)]]},
  iterate:{inputs:['a',unary],tests:[[0,'a'],['n + 1',unary(previous)]]},
  addNat:{inputs:['a'],tests:[[0,'a'],['n + 1',successor(previous)]]},
  bits:{inputs:['decreases',d=>n=>d==='decreases'?(n===0?0:successor('bits (n / 2)')):null,body=>n=>body(n)],
    tests:[[0,0],['n > 0',successor('bits (n / 2)')]]}
}
// These concrete calls supplement the symbolic equations. Each row keeps
// the same environment while varying only the arguments supplied by the caller.
const plusOne=x=>x+1
const examples={
  identity:{inputs:[],tests:[[0,0],[7,7],[85,85]]},
  constant:{context:'b = 7',inputs:[7],tests:[[0,7],[3,7],[12,7]]},
  nested:{inputs:[],tests:[[2,5,5],[9,5,5],[9,0,0]]},
  fixed:{context:'a = 4，f(x) = x + 1',inputs:[4,plusOne],tests:[[0,5],[3,5],[8,5]]},
  compose:{context:'f(x) = x + 1，g(x) = 2x',inputs:[plusOne,x=>2*x],tests:[[0,2],[2,6],[5,12]]},
  wrap:{inputs:[some,'none'],tests:[[0,'some 0'],[85,'some 85'],[true,'some true'],['"Hello"','some "Hello"']]},
  lift:{context:'按相等分组，f(x) = x + 1',inputs:[_=>x=>plusOne(Number(x.slice(1,-1))),'ok'],tests:[['[0]',1],['[4]',5],['[9]',10]]},
  price:rules.price,
  branches:{...rules.price,context:'a = 2，b = 7'},
  flip:rules.flip,
  rec:{context:'a = 1，step(n, r) = r + n + 1',inputs:[1,n=>r=>r+n+1],tests:[[0,1],[1,2],[2,4],[3,7]]},
  iterate:{context:'a = 2，f(x) = 2x',inputs:[2,x=>2*x],tests:[[0,2],[1,4],[2,8],[3,16]]},
  addNat:{context:'a = 3',inputs:[3],tests:[[0,3],[1,4],[4,7],[10,13]]},
  bits:{inputs:['decreases',d=>n=>d==='decreases'?32-Math.clz32(n):null,body=>n=>body(n)],
    tests:[[0,0],[1,1],[2,2],[7,3],[8,4],[13,4]]}
}
export function definitionExamples(behavior){
  const {context,tests}=examples[behavior]
  return tests.map(test=>({context,input:test.slice(0,-1).join('、'),output:String(test.at(-1))}))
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
export function compute(task,index){
  const rule=rules[task.behavior],byId=new Map(task.nodes.map(n=>[n.id,n]))
  const pack=task.behavior==='pack'
  const inputs=task.sample?task.given.map(literal):rule.inputs.slice()
  if(pack)inputs[0]=task.given[0].term
  function evaluate(sources){
    let fuel=4096
    function run(id,env){
      if(--fuel<0)throw Error('Evaluation limit')
      if(id.startsWith('l'))return env[id]
      if(id.startsWith('s'))return sources[Number(id.slice(1))]
      const node=byId.get(id),input=i=>run(node.args[i],env)
      switch(node.op){
        case 'bind':return x=>run(node.args[0],{...env,[node.binds]:x})
        case 'app':return input(0)(input(1))
        case 'succ':{
          const n=input(0)
          return typeof n==='number'?n+1:successor(n)
        }
        case 'choose':return x=>input(x?1:0)
        case 'recur':return n=>{
          if(n===0)return input(0)
          if(Number.isSafeInteger(n)&&n>0&&n<=fuel){
            let result=input(0)
            const step=input(1)
            for(let i=0;i<n;i++)result=step(i)(result)
            return result
          }
          if(n==='n + 1')return input(1)('n')(previous)
          throw Error('Unknown predecessor')
        }
        default:throw Error('Unsupported operation')
      }
    }
    return run(task.goals[index].root,{})
  }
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
    const prior={rec:'rec a step n',iterate:'iterate f a n',addNat:'add a n'}[task.behavior]
    const display=x=>String(x).replace(previous,prior?'('+prior+')':previous)
    const checks=[],calls=[]
    const sample=examples[task.behavior]
    // Show a concrete counterexample first. Passing the examples still requires the general law.
    for(const spec of sample===rule?[rule]:[sample,rule]){
      const fn=spec===rule?value:evaluate(spec.inputs)
      for(const test of spec.tests){
        const args=test.slice(0,-1),expected=test.at(-1)
        const actual=args.reduce((f,x)=>f(x),fn)
        const input=args.join('、')
        if(actual!==expected)return {msg:'类型正确，但输入 '+input+' 时应得到 '+display(expected)+'，实际得到 '+display(actual)+'。'}
        if(spec===rule)checks.push({input,output:display(actual)})
        if(spec===sample)calls.push({input,output:String(actual),context:spec.context})
      }
    }
    return {checks,calls}
  }catch{
    return {msg:'无法核对这条线路的计算结果，请检查函数和输入。'}
  }
}
