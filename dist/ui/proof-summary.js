import {ops} from '../core/workshop/operators.js'
import {signature} from '../core/signatures.js'
import {wireTerms} from '../board/port-pattern.js'
import {componentLabels} from '../course/lessons.js'
import {parts} from '../core/components.js'
import {assess} from '../core/proof.js'

// Show the choices behind a long library expression while leaving its Lean
// rendering intact in the preview. In particular, retain the actual witness.
function comparisonTerm(report,index){
  const {ir,values,results}=report
  const term=results[index].term
  if(term.startsWith('fun '))return '('+term+')'
  if(!ir.symbols||term.length<38)return term
  const nodes=new Map(ir.nodes.map(n=>[n.id,n]))
  function render(id){
    const n=nodes.get(id)
    if(!n)return ir.given.find(g=>g.id===id)?.label||values[id].term
    if(n.op==='probe')return '检验('+render(n.args[0])+')'
    if(n.op==='witness')return '⟨'+n.args.map(render).join('，')+'⟩'
    if(n.op==='app')return render(n.args[0])+'('+render(n.args[1])+')'
    if(['subst','trans'].includes(n.op))return parts[n.op][0]+'('+n.args.map(render).join('，')+')'
    return values[id].term
  }
  return render(ir.goals[index].root)
}

// Compare each goal separately so mixed submissions can differ on both rows.
export function compareTerms(config,task,report){
  const answers=[config.referenceAnswer,config.alternativeAnswer].map(board=>assess(board,task))
  return report.results.map(({term,goal},i)=>{
    const other=answers.find(a=>a.results[i].term!==term)
    return {term:comparisonTerm(report,i),other:comparisonTerm(other,i),goal}
  })
}

export function summaryKind(lesson,report){
  if(report.judgments)return 'subgoals'
  return lesson.taskKind
}

// Keep mathematical fragments separate from prose so the UI can escape and
// typeset them without parsing either user terms or translated sentences.
function line(words,...math){
  return words.flatMap((word,i)=>i<math.length?[word,{math:math[i]}]:[word])
}

function reasoning(node,values,local,output,ir){
  const result=values[node.id],goal=result.type
  const expression=ir.behavior||ir.workshop?result.term:goal
  const [a,b]=node.args.map(id=>values[id])
  if(node.op==='truthIntro')return line`真命题 ${goal} 总是成立，可以直接给出它的证明。`
  if(node.op==='iffChain')return line`将 ${a.type} 和 ${b.type} 的正向蕴含依次复合，再按相反顺序复合两个反向蕴含，得到 ${goal}。`
  if(node.op==='forkImp')return line`把同一份前提交给 ${a.type} 和 ${b.type}，合并两个结论，得到 ${goal}。`
  if(node.op==='mapAnd')return line`把 ${a.type} 用在左项、${b.type} 用在右项，得到 ${goal}。`
  const statement=ir.laws?.[node.op]?.type||ops[node.op]?.law?.type
  if(statement){
    if(!node.args.length)return line`直接引用已验证的结论 ${goal}。`
    const count=signature(node.op,ir).inputs.filter(p=>p.item).length
    if(!count)return line`用已经证明的条件和规则 ${statement}，推出 ${goal}。`
    const objects=node.args.slice(0,count).map(id=>values[id].term)
    if(objects.some(s=>!s||s.length>24))return line`将所选对象代入 ${statement}，得到 ${goal}。`
    return count<node.args.length?
      line`将 ${objects.join('、')} 代入 ${statement}，再用已证明的条件，得到 ${goal}。`:
      line`将 ${objects.join('、')} 代入 ${statement}，得到 ${goal}。`
  }
  if(ops[node.op]?.theorem)return node.args.length?
    line`把 ${node.args.map(id=>values[id].term).join('、')} 代入已证明的规律，得到 ${goal}。`:
    line`取出之前证明的一般规律 ${goal}，还需选择代入的对象。`
  if(ops[node.op])return line`${result.term} 的类型为 ${goal}。${ops[node.op].description}`
  switch(node.op){
    case 'probe':return line`检验 ${a.term} 得到 ${goal}。${result.detail}`
    case 'app':
      if(output!==undefined)return line`把 ${b.term} 传给 ${a.term}，这组输入得到 ${output}。`
      if(result.rule==='代入特例')return line`在 ${a.type} 中取 ${b.term}，得到 ${goal}。`
      if(result.rule==='导出矛盾')return line`把 ${a.type} 的证明当作函数，传入 ${b.type} 的证明，得到矛盾 ${goal}。`
      if(result.rule==='应用条件')return line`我们有 ${a.type}，又已得到 ${b.type}，因此可推出 ${goal}。`
      return line`把 ${b.term} 作为参数传给类型为 ${a.type} 的函数，得到 ${result.term}，类型为 ${goal}。`
    case 'bind':
      if(local.role==='assumption')return line`在假设 ${local.type} 下，我们得到了 ${a.type}。解除这个假设，就证明了 ${goal}。`
      if(local.role==='arbitrary')return line`已经证明 ${a.type}。由于 ${local.name} 是任取的，这就证明了 ${goal}。`
      return line`让输入 ${local.name} 对应到 ${a.term}，得到函数 ${expression}。`
    case 'identity':return line`让每个输入原样返回，得到恒等函数 ${expression}。`
    case 'constant':return line`无论输入是什么，都返回 ${a.term}。这个常值函数的类型是 ${goal}。`
    case 'compose':return line`先用 ${a.term}，再把输出交给 ${b.term}，复合得到 ${expression}。`
    case 'flip':return line`将开关 ${a.term} 取反，得到 ${result.term}。`
    case 'boolAnd':return line`检查 ${a.term} 和 ${b.term} 是否同时为真，得到 ${result.term}。`
    case 'boolOr':return line`检查 ${a.term} 和 ${b.term} 中是否至少一个为真，得到 ${result.term}。`
    case 'flipTwice':return line`把开关 ${a.term} 代入两次取反的定理，得到 ${goal}。`
    case 'iterate':return line`从 ${a.term} 开始，每一步应用 ${b.term}，得到 ${expression}。`
    case 'one':return line`取出先前从零构造的常量 ${result.term}。`
    case 'addNat':return line`从 ${a.term} 开始取 ${b.term} 次后继，得到 ${result.term}。`
    case 'mulNat':return line`从零开始，把 ${a.term} 累加 ${b.term} 次，得到 ${result.term}。`
    case 'powNat':return line`从一开始，连续乘 ${b.term} 次 ${a.term}，得到 ${result.term}。`
    case 'addComm':return line`按加法交换律调换 ${a.term} 和 ${b.term} 的位置，得到 ${goal}。`
    case 'pair':return line`已分别证明 ${a.type} 和 ${b.type}。把两份证明按顺序合在一起，得到 ${goal}。`
    case 'left':return line`从 ${a.type} 中取出左边的证明，得到 ${goal}。`
    case 'right':return line`从 ${a.type} 中取出右边的证明，得到 ${goal}。`
    case 'split':return line`把 ${a.type} 中的两份证据依次交给规则 ${b.type}，推出 ${goal}。`
    case 'andSwap':return line`将 ${a.type} 的左右两份证明交换顺序，得到 ${goal}。`
    case 'inl':return line`已有左侧 ${a.type} 的证明。析取式只需一侧成立，因此 ${goal} 成立。`
    case 'inr':return line`已有右侧 ${a.type} 的证明。析取式只需一侧成立，因此 ${goal} 成立。`
    case 'either':return line`左边成立时用 ${a.type}，右边成立时用 ${b.type}。两种情况都能推出同一结论，合起来得到 ${goal}。`
    case 'witness':return line`取 ${a.term} 作为见证。由 ${b.type} 可知它满足要求，故 ${goal}。`
    case 'unpack':return line`由 ${a.type} 可取一个见证及相应的证明。用 ${b.type} 处理它们，得到与见证选择无关的结论 ${goal}。`
    case 'refl':return line`任何对象都等于自身。对 ${a.term} 使用自反性，得到 ${goal}。`
    case 'symm':return line`将 ${a.type} 的两端对调，得到 ${goal}。`
    case 'trans':case 'leChain':return line`把 ${a.type} 和 ${b.type} 通过相同的中间项连接起来，得到 ${goal}。`
    case 'leAnti':return line`由 ${a.type} 和 ${b.type} 可知两数互不大于对方，因此 ${goal}。`
    case 'subst':return line`根据 ${a.type}，在 ${b.type} 的选定位置用等式右端替换左端，得到 ${goal}。`
    case 'congr':return line`把同一个函数 ${a.term} 作用到 ${b.type} 的两端，得到 ${goal}。`
    case 'addEq':case 'mulEq':return line`将 ${a.type} 和 ${b.type} 的左右两端分别${node.op==='addEq'?'相加':'相乘'}，得 ${goal}。`
    case 'absurd':return line`已经推出矛盾 ${a.type}。由矛盾可以推出任意命题，特别是 ${goal}。`
    case 'contra':return line`若前提成立，按 ${a.type} 就能得到结论，这与 ${b.type} 矛盾。因此 ${goal}。`
    case 'em':return line`按经典逻辑，一个命题和它的否定至少有一个成立，故 ${goal}。`
    case 'dne':return line`已有双重否定 ${a.type}。在经典逻辑中消去两层否定，得到 ${goal}。`
    case 'succ':case 'predNat':return line`取自然数 ${a.term} 的${node.op==='succ'?'后继':'前驱'}，得到 ${result.term}，类型为 ${goal}。`
    case 'choose':return line`输入为 false 时返回 ${a.term}，为 true 时返回 ${b.term}。这覆盖了全部布尔值，得到 ${goal}。`
    case 'recur':return line`从初值 ${a.term} 开始，把位置和上一项交给 ${b.term}，得到 ${expression}。`
    case 'induction':return line`基础情形 ${a.type} 已成立。归纳步骤 ${b.type} 将结论从任意自然数推进到后继，故 ${goal}。`
    case 'strong':return line`利用 ${a.type}，对任意自然数都能从所有更小情形推出当前情形。由强归纳得 ${goal}。`
    default:return line`由${parts[node.op][0]}得到 ${goal}。`
  }
}

function localInput({locals,values},key){
  return key&&(locals[key]||{name:values[key].term,type:values[key].type})
}

// The inspector may be opened on a single finished step in an unfinished
// proof. Never present the expected type of an open port as a conclusion.
export function explainStep(report,id,formulas={}){
  const {ir,values}=report,node=ir.nodes.find(n=>n.id===id)
  if(!node||ir.assessment==='subgoals'||report.judgments)return
  const ready=key=>ir.facts[key]?.valid&&!values[key].empty&&!/[?…]/.test(values[key].type)
  if(!ready(id)||!node.args.every(ready))return
  const inputs={...values}
  for(const key of [id,...node.args])if(formulas[key])inputs[key]={...values[key],term:formulas[key]}
  return reasoning(node,inputs,localInput(report,node.binds),undefined,ir)
}

// Follow the submitted roots only. Introduce each local before its body,
// discharge it afterwards and cite shared steps by number on subsequent uses.
export function proofPath({ir,values,locals,judgments,results}){
  const nodes=new Map(ir.nodes.map(n=>[n.id,n]))
  const outputs=new Map(ir.goals.map((g,i)=>[g.root,results[i].output]))
  if(ir.workshop||ir.behavior){
    const labels=componentLabels(ir.nodes.map(({op,id})=>({kind:op,id})),ir)
    const term=wireTerms(ir,72,{},labels)
    values=Object.fromEntries(Object.entries(values).map(([id,v])=>[id,{...v,term:term(id)}]))
  }
  const steps=[],numbers=new Map(),used=new Set()
  function add(id,title,text,dependencies=[]){
    const refs=[...new Set(dependencies.map(k=>numbers.get(k)).filter(Boolean))].sort((a,b)=>a-b)
    steps.push({id,title,text,refs})
    numbers.set(id,steps.length)
  }
  function visit(id){
    if(!id||numbers.has(id))return
    const node=nodes.get(id)
    if(!node){used.add(id);return}
    const key=node.binds
    const local=localInput({locals,values},key)
    if(local&&!numbers.has(key)){
      if(local.role==='assumption')add(key,'引入假设',line`先假设 ${local.type} 成立，记它的证明为 ${local.name}。`)
      else if(local.role==='arbitrary')add(key,'任取对象',line`任取 ${local.name}，其类型为 ${local.type}。接下来的推理不能依赖它的特殊性质。`)
      else add(key,'引入参数',line`用 ${local.name} 表示类型为 ${local.type} 的任意输入。`)
    }
    node.args.forEach(visit)
    const title=key?({assumption:'引入蕴含',arbitrary:'全称引入'})[local.role]:values[id].rule
    const law=ir.laws?.[node.op]
    add(id,title||law?.label||parts[node.op][0],reasoning(node,values,local,outputs.get(id),ir),[key,...node.args])
  }
  ir.goals.forEach(({root,statement},i)=>{
    if(judgments){
      const key=nodes.get(root).binds,local=locals[key]
      add(key,'任取对象',line`要证明 ${statement}，先任取 ${local.name}，其类型为 ${local.type}。`)
      add(root,'写出子目标',line`把这个对象代入全称命题，得到 ${judgments[i]}。本任务只要求写出子目标，尚未证明原命题。`,[key])
      return
    }
    visit(root)
    if(!nodes.has(root)){
      const v=values[root]
      add(root,'直接使用',line`${v.term} 的类型正是 ${statement}，可以直接满足这个目标。`)
    }
  })
  return {given:ir.given.filter(v=>used.has(v.id)&&!v.local),steps}
}

// Layout only: keep the checked printer's tokens, including argument order,
// parentheses and quoted literals. Break at spaces between complete groups.
function splitGroups(text){
  const groups=[]
  let start=0,depth=0,quoted=false
  for(let i=0;i<text.length;i++){
    const c=text[i]
    if(quoted&&c==='\\'){i++;continue}
    if(c==='"')quoted=!quoted
    if(quoted)continue
    if(c==='(')depth++
    if(c===')')depth--
    if(c===' '&&!depth){
      groups.push(text.slice(start,i))
      start=i+1
    }
  }
  groups.push(text.slice(start))
  return groups
}
function layoutTerm(text,indent){
  if(indent>=24)return text
  const groups=splitGroups(text)
  if(groups.length===1&&text.startsWith('(')&&text.endsWith(')')){
    return '('+layoutTerm(text.slice(1,-1),indent+1)+')'
  }
  if(groups.length===1)return text
  const arrow=groups.indexOf('=>')
  const next='\n'+' '.repeat(indent+2)
  if(groups[0]==='fun'&&arrow>0){
    return groups.slice(0,arrow+1).join(' ')+next+layoutTerm(groups.slice(arrow+1).join(' '),indent+2)
  }
  if(groups.includes(':=')||(text.length+indent<=54&&(groups.length===2||!groups.some(s=>s.startsWith('(')))))return text
  return groups.map((g,i)=>layoutTerm(g,indent+(i?2:0))).join(next)
}
export function formatLean(source){
  return source.split('\n').map(example=>{
    const parts=splitGroups(example),at=parts.indexOf(':=')
    if(at<0)return example
    const head=parts.slice(0,at+1),colon=head.indexOf(':')
    const signature=colon>1&&head.join(' ').length>50
      ?head.slice(0,colon).join('\n    ')+'\n    '+head.slice(colon).join(' ')
      :head.join(' ')
    return signature+'\n  '+layoutTerm(parts.slice(at+1).join(' '),2)
  }).join('\n\n')
}
