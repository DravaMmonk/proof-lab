import {combine} from '../../dist/course/merged-boards.js'
import {taskKey} from '../../dist/course/progress.js'
import {resultName} from '../../dist/course/lessons.js'

// Two propositions worth seeing together. The first two pairs contrast a
// local property with a stronger one. The remaining pairs actually share a
// proof wire, so the intermediate result is no longer given away as a card.
const pairs={
  '06-inj':{
    tasks:['1','onto'],
    introHeading:'一个输出有几个原像？',
    objective:'分别证明恒等函数是单射、是满射。',
    intro:'机器把每个输入原样交还。给出相同的两张输出单，能断定输入相同吗？任意指定一张输出单，能找出一个输入吗？这两个问题合在一起，才能判断机器是否是双射。',
    example:'id(x) = id(y) → x = y　·　∀ y, ∃ x, id(x) = y',
    hints:['单射要从相等的输出找回相等的输入。展开 id 后，等号两边各是什么？','满射要给每个 y 找到一个原像。把 y 本身当作见证，还要说明什么？']
  },
  's6-3-isolated':{
    tasks:['1','2'],
    objective:'证明 N 在原点复可微，并排除它在含原点的开集 S 上全纯的可能。',
    intro:'令 N(z) = z·conj(z)。它作为实映射处处可微，但沿两个坐标轴的导数只有在原点才满足方向等式 CR。开集 S 里还有别的点。它们能通过同一个判据吗？',
    hints:['在原点，把实可微和方向等式交给复可微判据。','另一个目标已假设 S 上全纯，并选出 S 中的非零点 w。全纯性对 w 有什么要求？','用方向等式推出 w = 0，与见证附带的非零性冲突。']
  },
  's7-2-basel':{
    tasks:['1','2'],
    objective:'选出使 C(t) = S 且 B₂(t) = 1/6 的 t ∈ [0,1]，用这份证据证明 ∑ 1/n² = π²/6。',
    intro:'S 从 1 开始，第 n 项为 1/n²。给每项乘上 cos(2πnt)，得到 C(t)。在 [0,1] 上，C(t) 的和是 π² B₂(t)，其中 B₂(t) = t²−t+1/6。哪个 t 能同时去掉所有余弦因子？',
    hints:['先比较各候选点在 n = 1 时的余弦值。','同一份存在证明可以交给第一个目标，也可以接进「使用见证」。用区间条件调用展开式。','一条等式把 C(t) 换成 S，另一条把 B₂(t) 换成 1/6。最后还要整理常数。']
  },
  's8-7-pnt':{
    tasks:['1','2'],
    introHeading:'从素数幂到素数计数',
    objective:'从 ψ(x) ∼ x 出发，先证明 θ(x) ∼ x，再推出素数定理 π(x) ∼ x/log x。',
    intro:'去掉素数的高次幂，ψ 就变成 θ。再用分部求和撤去每个素数的 log p 权重，得到 π(x) = θ(x)/log x + R(x)。前后两次略去误差，要比较的主项相同吗？',
    hints:['ψ−θ 只含高次幂的贡献。和 x 相比，这些贡献有多大？','把第一个目标的证明再接到同除 log x 的规则上。','判断积分余项 R(x) 与 x/log x 的比值，再使用分部求和等式。'],
    outro:'这就是素数定理。π(x) 与 x/log x 的比值趋于 1。要了解差值有多大，接下来会用平滑权重考察 ζ 的零点如何影响误差。'
  },
  's8-9-hardy':{
    tasks:['2','3'],
    introHeading:'反证与临界线上的零点',
    objective:'反驳「Z 的正零点有限」，再证明临界线上有无穷多个不同的非平凡 ζ 零点。',
    intro:'若正零点有限，越过它们后连续函数 Z 就不能再变号。从某个 b 起，每个区间都满足 S(t) = A(t)。怎样用同一个 t 导出矛盾？把每个正零点 t 送到 1/2+it，又怎样保证不同的零点保持分离？',
    hints:['上一个任务得到的规则接受任意起点。用对方给出的 b 取得 t 和严格不等式。','将 b ≤ t 交给等式的证明，让它和严格不等式说的是同一个 t。','把第一个目标的证明交给单射保持无限性的规则，再看像集包含在哪个集合里。']
  }
}

export function pairProofs(level){
  const spec=pairs[level.id]
  if(!spec)return
  const {tasks,...copy}=spec
  const start=level.tasks.findIndex(t=>t.taskId===tasks[0])
  const originals=level.tasks.slice(start,start+2)
  const [a,b]=originals
  if(start<0||b?.taskId!==tasks[1]||a.context&&a.context!==b.context||b.alternativeAnswer||
    a.additionalCases.length!==b.additionalCases.length||
    originals.some(t=>t.taskKind!=='proof'||t.outputs.length!==1||t.scope||
      t.assessment||t.creates||t.consequences||t.components.only||t.components.disabled?.length||t.components.unlock.length))
    throw Error('Review joint proof '+level.id)
  const inputs=[],prior=resultName(level.id,a.taskId,0,0)
  const pair=originals.map(t=>({
    taskId:t.taskId,key:taskKey(level,{config:t,taskId:t.taskId}),start:t.initialBoard,
    inputs:t.inputs.map(g=>{
      if(g.term===prior&&g.role==='constant'&&g.type===a.outputs[0].type)return null
      const n=inputs.length
      inputs.push({...g,id:'s'+n})
      return n
    })
  }))
  const join=(first,second)=>combine([{board:first},{board:second}],pair.map(p=>p.inputs))
  const laws={...a.components.laws,...b.components.laws}
  const goals=cases=>cases.map((c,i)=>({...c.outputs[0],id:'t'+i}))
  const additionalCases=a.additionalCases.map((c,i)=>{
    const d=b.additionalCases[i]
    if(c.context!==d.context||inputs.length||c.inputs.length||d.inputs.length)throw Error('Review joint case '+level.id)
    return {...c,outputs:goals([c,d])}
  })
  const combined={
    ...a,taskId:'together',context:b.context,pair,inputs,outputs:goals(originals),additionalCases,
    components:{unlock:[],...(Object.keys(laws).length?{laws}:{})},
    presentation:{...a.presentation,symbols:{...a.presentation.symbols,...b.presentation.symbols}},
    initialBoard:join(a.initialBoard,b.initialBoard),referenceAnswer:join(a.referenceAnswer,b.referenceAnswer),
    ...(a.alternativeAnswer?{alternativeAnswer:join(a.alternativeAnswer,b.referenceAnswer)}:{}),
    example:b.example,outro:b.outro,...copy
  }
  level.tasks.splice(start,2,combined)
  if(level.id==='s8-7-pnt')level.encyclopedia.definition=combined.intro+' '+combined.outro
}
