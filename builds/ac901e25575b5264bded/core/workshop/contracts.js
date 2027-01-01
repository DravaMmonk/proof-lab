import {ops} from './operators.js'

// Models are surjective changes of variables. E.g. b = a + d with d > 0
// covers every ordered pair, including negative endpoints.
export const model=(vars,args)=>({vars,...(args?{args}:{})})
export const claim=(test,message)=>({test,message})
const same=(expression,msg)=>claim(['same','$0',expression],msg)
const defined=(expression,msg,models)=>({rules:[same(expression,msg)],...(models?{models}:{})})
const B='Bool',N='Nat',I='Int',Q='Rat'
const signs=[model({a:'signed'})],signedPair=[model({a:'signed',b:'signed'})]
export const orderedN=[
  model({x:N},{a:'x',b:'x'}),
  model({x:N,d:'Nat+'},{a:'x',b:['+','x','d']}),
  model({x:N,d:'Nat+'},{a:['+','x','d'],b:'x'})
]
export const orderedI=[
  model({x:I,d:N},{a:'x',b:['+','x',['int','d']]}),
  model({x:I,d:N},{a:['+','x',['int','d']],b:'x'})
]
export const interval=[model({x:Q,d:'Rat+'},{a:'x',b:['+','x','d']})]
const fractions=[model({a:'fraction',b:'fraction'})]
// Cover Int.ofNat n and Int.negSucc n separately. In the second branch
// zero encodes -1. No decision about the sign of a symbolic n is required.
const integers=[model({n:N},{a:['int','n']}),model({n:N},{a:['neg',['int',['succ','n']]]})]
const protectedParts={
  pTrue:{rules:[claim(['iff','$0',true],'这句话必须永远成立。')]},
  pNot:defined(['not','a'],'否定的真假应当与原命题相反。'),
  pIff:defined(['iff','a','b'],'请同时检查两个方向。'),
  setDiff:{models:[model({a:'Bool → Prop',b:'Bool → Prop',x:B})],
    rules:[claim(['same',['apply','$0','x'],['and',['apply','a','x'],['not',['apply','b','x']]]],'保留只属于第一个集合的元素。')]},
  subsetB:defined(['and',... [false,true].map(x=>['imp',['apply','a',x],['apply','b',x]])],'包含关系要对两个元素都成立。'),
  xor:defined(['not',['iff','a','b']],'两路不同才开。'),
  twice:defined(['+','a','a'],'应该合并两份相同的量。'),
  subN:{recurrence:{type:N,base:'a',step:['cut','r',1]}},
  halfN:{recurrence:{type:N,base:0,step:['if',['even','n'],'r',['succ','r']],parity:true}},
  isZeroB:{recurrence:{type:B,base:true,step:false}},
  sameB:defined(['beq','a','b'],'两边都没有剩余时，两个编号才相同。',orderedN),
  foldL:{recurrence:{higher:true,shape:'list',type:N,base:'a',step:['apply','b','n','r']}},
  historyN:{recurrence:{higher:true,shape:'history'}},
  earlier:{models:[model({a:N,b:ops.earlier.inputs[1],n:N})],rules:[
    claim(['same',['apply','$0','n'],['cell','a','b','n','n']],'要读取刚刚写入的那一格。')
  ]},
  lengthL:{recurrence:{shape:'list',type:N,base:0,step:['succ','r']}},
  sumL:{recurrence:{shape:'list',type:N,base:0,step:['+','n','r']}},
  bitLength:{recurrence:{shape:'decrease',type:N,base:0,step:['succ',['apply','h',['half','n']]]}},
  evenB:{recurrence:{type:B,base:true,step:['not','r']}},
  atMost:defined(['≤','a','b'],'检查相等时是否成立。',orderedN),
  lessN:defined(['<','a','b'],'平手时应该得到哪一种判断？',orderedN),
  minN:defined(['min','a','b'],'结果必须是较小的输入。',orderedN),
  maxN:defined(['max','a','b'],'结果必须是较大的输入。',orderedN),
  credit:defined(['nat','a'],'只有非负分支能留下收入。',integers),
  debt:defined(['nat',['neg','a']],'欠款从一开始计数。检查 −1 的记录。',integers),
  balance:defined(['-',['int','a'],['int','b']],'收支相抵得到零，超支要从 −1 开始。',[
    model({x:N,d:N},{a:['+','x','d'],b:'x'}),
    model({x:N,d:N},{a:'x',b:['+','x',['succ','d']]})
  ]),
  negI:defined(['neg','a'],'原数与相反数之和应为零。',signs),
  plusI:defined(['+','a','b'],'检查两份收入与两份支出的合并方式。',signedPair),
  timesI:defined(['*','a','b'],'检查正负搭配对乘积符号的影响。',signedPair),
  absI:defined(['nat',['abs','a']],'零的两侧都要得到距离。',signs),
  distI:defined(['nat',['abs',['-','a','b']]],'交换两端不能改变距离。',orderedI),
  oneQ:defined(['rat',1],'要找到乘法的单位元。'),
  bottomQ:defined(['int',['den','a']],'分母应取最简正分母，再变成整数。',[model({a:'fraction'})]),
  plusQ:defined(['+','a','b'],'检查分母不同的两份量。',fractions),
  timesQ:defined(['*','a','b'],'检查分子、分母分别如何变化。',fractions),
  negQ:defined(['neg','a'],'原数与结果相加必须是零。',[model({a:'fraction'})]),
  invQ:defined(['/',['rat',1],'a'],'检查零以及任意非零分数。',[
    {...model({p:'Int!',q:'Nat+'},{a:['/',['rat','p'],['rat','q']]}),fractions:[['a','p','q']]},model({},{a:['rat',0]})
  ]),
  divQ:defined(['/','a','b'],'分母非零时要能乘回去。',[model({a:Q,b:'Rat!'}),model({a:Q},{b:['rat',0]})]),
  betweenQ:{models:interval,rules:[
    claim(['<','a','$0'],'左端必须严格小于内分点。'),claim(['<','$0','b'],'内分点必须严格小于右端。')
  ]}
}
export function contract(k){
  if(!Object.hasOwn(protectedParts,k))throw Error('未知的产出契约 '+k)
  return structuredClone(protectedParts[k])
}
export function checkOperator(task){
  const key=task.config.creates,spec=ops[key],c=task.cases[0]
  if(!spec||spec.primitive||task.cases.length!==1||c.goals.length!==1||task.scope||task.taskKind==='proof')return false
  const actual=[...c.given.map(g=>g.type),c.goals[0]]
  const expected=[...spec.inputs,spec.out]
  if(c.workshop?.recurrence&&!c.workshop.recurrence.higher)expected.push(expected.splice(-2,2).join(' → '))
  return c.given.every((g,i)=>!g.constant&&!g.local&&g.term==='ab'[i])&&
    JSON.stringify(actual)===JSON.stringify(expected)&&JSON.stringify(c.workshop)===JSON.stringify(contract(key))
}
