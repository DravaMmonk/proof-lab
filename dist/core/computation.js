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
  branches:{inputs:['a','b'],tests:[[false,'a'],[true,'b']]},
  flip:{inputs:[false,true],tests:[[false,true],[true,false]]},
  rec:{inputs:['a',step],tests:[[0,'a'],['n + 1',step('n')(previous)]]},
  iterate:{inputs:['a',unary],tests:[[0,'a'],['n + 1',unary(previous)]]},
  addNat:{inputs:['a'],tests:[[0,'a'],['n + 1',successor(previous)]]},
  bits:{inputs:['decreases',d=>n=>d==='decreases'?(n===0?0:successor('bits (n / 2)')):null,body=>n=>body(n)],
    tests:[[0,0],['n > 0',successor('bits (n / 2)')]]}
}
export const computationKind=id=>Object.hasOwn(rules,id)?rules[id].tests?'definition':'construction':null

// Concrete examples use the same constants and equations as the Lean prelude.
const constants={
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
  let fuel=4096
  function run(id,env){
    if(--fuel<0)throw Error('Evaluation limit')
    if(id.startsWith('l'))return env[id]
    if(id.startsWith('s'))return inputs[Number(id.slice(1))]
    const node=byId.get(id),input=i=>run(node.args[i],env)
    switch(node.op){
      case 'bind':return x=>run(node.args[0],{...env,[node.binds]:x})
      case 'app':return input(0)(input(1))
      case 'succ':return successor(input(0))
      case 'choose':return x=>input(x?1:0)
      case 'recur':return n=>{
        if(n===0)return input(0)
        if(n==='n + 1')return input(1)('n')(previous)
        throw Error('Unknown predecessor')
      }
      default:throw Error('Unsupported operation')
    }
  }
  try{
    const value=run(task.goals[index].root,{})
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
    const checks=[]
    for(const test of rule.tests){
      const args=test.slice(0,-1),expected=test.at(-1)
      const actual=args.reduce((f,x)=>f(x),value)
      const input=args.join('、')
      if(actual!==expected)return {msg:'类型正确，但输入 '+input+' 时应得到 '+display(expected)+'，实际得到 '+display(actual)+'。'}
      checks.push({input,output:display(actual)})
    }
    return {checks}
  }catch{
    return {msg:'无法核对这条线路的计算结果，请检查函数和输入。'}
  }
}
