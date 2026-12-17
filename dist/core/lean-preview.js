import {show} from './type-text.js'
// Teaching syntax only. The printer has no authority to accept a proof.
const paren=x=>x.includes(' ')?'('+x+')':x
const constructors={succ:'Nat.succ',predNat:'Nat.pred',leChain:'Nat.le_trans',leAnti:'Nat.le_antisymm',congr:'congrArg',pair:'And.intro',left:'And.left',right:'And.right',inl:'Or.inl',inr:'Or.inr',refl:'Eq.refl',symm:'Eq.symm',trans:'Eq.trans',witness:'Exists.intro'}
function printStep(node,args,local,params){
  const [a,b]=args,x=a&&paren(a),y=b&&paren(b)
  switch(node.op){
    case 'addEq':case 'mulEq':return 'q_s2_2_'+(node.op==='addEq'?'addEq':'mulEq')+'_1_0_0 _ _ _ _ _ '+x+' '+y
    case 'strong':return '(fun n₀ => Nat.strongRecOn n₀ '+x+')'
    case 'bind':return 'fun ('+local.name+' : '+local.type+') => '+a
    case 'app':return (a.startsWith('fun ')?x:a)+' '+y
    case 'subst':return 'Eq.rec (motive := '+(params.motive||'_')+') '+y+' '+x
    case 'either':return '(fun z₀ => Or.elim z₀ '+x+' '+y+')'
    case 'unpack':return 'Exists.elim '+x+' '+y
    case 'absurd':return 'False.elim '+x
    case 'contra':return '(fun z₀ => '+y+' ('+x+' z₀))'
    case 'twice':return '(fun z₀ => '+x+' ('+x+' z₀))'
    case 'choose':return 'Bool.rec (motive := fun _ => '+params.base+') '+x+' '+y
    case 'recur':return 'Nat.rec (motive := fun _ => '+params.base+') '+x+' '+y
    case 'induction':return 'Nat.rec (motive := '+params.family+') '+x+' '+y
    case 'em':return 'Classical.em ('+params.proposition+')'
    case 'dne':return 'Classical.byContradiction '+x
    case 'split':return 'And.rec '+y+' '+x
    case 'andSwap':return 'And.intro (And.right '+x+') (And.left '+x+')'
    default:
      if(!constructors[node.op])throw Error('Unsupported rule '+node.op)
      return constructors[node.op]+' '+x+(b?' '+y:'')
  }
}
function examples(graph,terms){
  const context=[graph.context,...graph.given.filter(v=>!v.local&&!v.constant).map(v=>'('+v.term+' : '+v.type+')')].filter(Boolean).join(' ')
  const definition=graph.goals.some(g=>/\bBoth /.test(g.statement))?
    'def Both {A : Type} (p q : A → Prop) (x : A) : Prop := p x ∧ q x\n':''
  return definition+graph.goals.map(g=>'example '+(context?context+' ':'')+': '+g.statement+' := '+(terms[g.root]||'_')).join('\n')
}

// Can be run on a serialized graph without a board or live solver objects.
export function preview(ir){
  const {facts,types,nodes}=ir,terms={},cache=[]
  function type(i){
    if(cache[i])return cache[i]
    const t=types[i],v=cache[i]={...t}
    if(t.body!=null)Object.assign(v,{body:type(t.body),dom:type(t.dom)})
    else if(t.left!=null)Object.assign(v,{left:type(t.left),right:type(t.right)})
    return v
  }
  const byId=new Map(nodes.map(n=>[n.id,n]))
  function render(id){
    if(!id||!facts[id].valid)return
    if(terms[id])return terms[id]
    const n=byId.get(id),f=facts[id]
    if(!n)return terms[id]=f.name
    const args=n.args.map(render),l=facts[n.binds],out=type(f.type)
    if(args.some(x=>!x))return
    const text=printStep(n,args,l&&{name:l.name,type:show(type(l.type))},{
      base:(n.op==='choose'||n.op==='recur')&&show(type(f.inputs[0])),
      motive:f.motive&&'fun '+f.motive.name+' _ => '+show(type(f.motive.body)),
      family:n.op==='induction'&&show(out.body.left),
      proposition:n.op==='em'&&show(out.left)
    })
    return terms[id]=text.length>16000?'…':text
  }
  for(const id of Object.keys(facts))render(id)
  return {terms,code:examples(ir,terms)}
}
