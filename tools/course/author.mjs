// Compact authoring notation, expanded to ordinary sockets and board links.
// Strings are input names. Arrays are applications, functions bind one local,
// and reusing the same array object fans out the same physical output.
import {ops} from '../../dist/core/workshop/operators.js'
import {contract,claim,model} from '../../dist/core/workshop/contracts.js'
import {signature} from '../../dist/core/signatures.js'

export {claim,model}
export const B='Bool',P='Prop',N='Nat',I='Int',Q='Rat',S='Bool → Prop'
export const F='Bool → Bool',R='Bool → Bool → Prop'
export function A(f,...xs){
  const op=Array.isArray(f)&&ops[f[0]]
  if(op?.theorem&&op.inputs.length&&f.length===1)f=[f[0],...xs.splice(0,op.inputs.length)]
  return xs.reduce((v,x)=>['app',v,x],f)
}
export const same=(expected,msg='这条线路没有满足约定。',actual='$0')=>claim(['same',actual,expected],msg)
export const at=(...args)=>['apply',...args]
export const rule=(...rules)=>({rules})
export const over=(vars,...rules)=>({models:[model(vars)],rules})
export const all=(models,...rules)=>({models,rules})
export const constant=(type,term,label)=>({type,term,role:'constant',...(label?{label}:{})})
export const blank=()=>({nodes:[],uid:0,links:{},pos:{}})
export function wire(given,roots){
  const board=blank(),used=new Map()
  function visit(expr){
    if(expr===null)return
    if(typeof expr==='string'){
      if(/^l\d+$/.test(expr))return expr
      const id=given.indexOf(expr)
      if(id<0)throw Error('Unknown wire '+expr)
      return 's'+id
    }
    if(used.has(expr))return used.get(expr)
    const i=board.uid++,id='p'+i
    const [kind,...args]=typeof expr==='function'?['bind',expr('l'+i)]:expr
    if(signature(kind)?.inputs.length!==args.length)throw Error('Bad arity '+kind+' '+args.length)
    board.nodes.push({kind,id,...(expr.positions?{positions:expr.positions}:{})})
    used.set(expr,id)
    args.forEach((a,j)=>{const s=visit(a);if(s)board.links[id+'.'+j]=s})
    return id
  }
  roots.forEach((root,i)=>{const s=visit(root);if(s)board.links['t'+i+'.0']=s})
  return board
}

export function task(objective,given,goals,answers,workshop,options={}){
  const {creates,unlock=[],kind,context='',intro,hints=[],outro,alternate,start,lean,hideTerms=false,only,disabled,symbols}=options
  const keys=Object.keys(given)
  const taskKind=kind??(!workshop?'proof':creates&&ops[creates].inputs.length?'definition':'construction')
  const inputs=Object.entries(given).map(([term,v],i)=>({id:'s'+i,...(typeof v==='object'?v:{type:v,term,role:'given'})}))
  const outputs=Object.entries(goals).map(([term,type],i)=>({id:'t'+i,type,...(!hideTerms&&term!=='_'?{term}:{})}))
  if(outputs.length!==answers.length)throw Error('Bad goal count '+objective)
  return {
    objective,taskKind,context,inputs,outputs,additionalCases:[],...(creates?{creates}:{}),...(workshop?{workshop}:{}),
    ...(options.taskId?{taskId:options.taskId}:{}),...(options.formerLevel?{formerLevel:options.formerLevel}:{}),
    components:{unlock,recommended:[],...(only?{only}:{}),...(disabled?{disabled}:{})},
    presentation:{mode:workshop?'build':'proof',layout:'auto',showTerms:!hideTerms,symbols:symbols||{}},
    intro,...(options.introPages?{introPages:options.introPages}:{}),hints,outro,initialBoard:start?wire(keys,start):blank(),referenceAnswer:wire(keys,answers),
    ...(alternate?{alternativeAnswer:wire(keys,alternate)}:{}),...(lean?{lean}:{})
  }
}
export const make=(key,objective,answer,options={})=>{
  const {inputs,out,title}=ops[key]
  const {recurrence}=contract(key)
  const rec=recurrence&&!recurrence.higher
  const domains=rec?inputs.slice(0,-1):inputs
  return task(objective,Object.fromEntries(domains.map((type,i)=>['ab'[i],type])),
    {[title]:rec?inputs.at(-1)+' → '+out:out},[answer],contract(key),{...options,creates:key})
}
export const prove=(objective,given,goal,answer,options)=>task(objective,given,{_:goal},[answer],null,options)
// A return trip has a separate journal entry. Its newer toolkit can never
// become an input to the original proof that unlocked it.
export function revisit(origin,id,title,formula,idea,puzzle){
  return {...lesson(id,title,'revisit',formula,idea,puzzle),revisit:origin}
}
// Adapt a bank lesson's narrative to this route. Keys are stable task IDs,
// which need not follow display order (e.g. 01-letters starts with task 2).
export const withText=(id,tasks,encyclopedia={})=>({fromBank:id,tasks,encyclopedia})

export function lesson(id,title,phase,formula,idea,...tasks){
  const master=phase==='master'
  return {
    id:'lab-'+id,title,phase,version:2,proofWorkspace:'workshop',
    encyclopedia:{title,formula,definition:idea},
    tasks:tasks.map((t,i)=>({
      ...t,taskId:t.taskId??String(i+1),introHeading:master?'独立完成':title,
      intro:t.intro??(master?'从空白画布开始。你可以查阅自己的元件，先用案例检查想法，再提交完整线路。':idea),
      hints:master?[]:t.hints,
      // A chapter conclusion can contain the insight needed for task two.
      outro:t.outro??(master&&i===tasks.length-1?idea:'')
    }))
  }
}
