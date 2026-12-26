import {readFileSync} from 'node:fs'
import {foundations} from './foundations.mjs'
import {arithmetic} from './arithmetic.mjs'
import {ops} from '../../dist/core/workshop/operators.js'

// Lean-checked proof bank and executable design problems share one route.
// The bank remains replayable independently of chapter order and display names.
export function bank(){
  const read=file=>JSON.parse(readFileSync(new URL('../../dist/levels/'+file,import.meta.url)))
  return read('index.json').map(read)
}
const mandatory=new Set(('02-03 03-contra 03-morgan 04-06 05-places 08-dne 09-member 09-meet 06-inj 09-relation 09-quot 07-option 07-and 07-or 07-twice 07-invariant '+
  's2-1-pred s2-1-zero s2-1-gap s2-2-count s2-2-mul s2-2-power s2-2-comm s2-2-add s2-2-addEq s2-2-mulEq s2-3-minimum s2-3-min s2-6-list s2-6-prefix s2-6-strong s2-6-half s2-6-fix s2-6-parity s2-6-shrink s2-6-min s2-6-sqrt').split(' '))
const replacements={'s2-6-list':'lab-inventory','s2-3-minimum':'lab-meet-order','s2-1-zero':'lab-successor','07-twice':'lab-switch-proof','s2-2-comm':'lab-swap'}
const dataTools=['app','bind','constant','identity','compose','flip','boolAnd','boolOr','choose','recur','iterate',
  'succ','predNat','one','addNat','mulNat','powNat',...Object.keys(ops).filter(k=>!ops[k].theorem)]
// The quick shelf is a chapter vocabulary, never a list derived from a solution.
const shelves={
  1:[],2:['app','bind','compose','testWire','low','high','identity','constant'],
  3:['app','bind','pair','left','right','either','inl','inr','absurd'],
  4:['app','bind','witness','unpack','refl','pair','left','right'],
  5:['app','bind','refl','symm','trans','congr','subst','pair'],
  6:['app','bind','pair','left','right','either','em','absurd','dne'],
  7:['app','bind','pair','left','right','witness','unpack','subst'],
  8:['app','bind','choose','flip','boolAnd','boolOr','recur','iterate','induction','pair'],
  9:['app','bind','succ','one','predNat','recur','iterate','induction','refl','subst'],
  10:['app','bind','recur','iterate','succ','one','addNat','mulNat','powNat','induction'],
  11:['app','bind','pair','leChain','leAnti','subst','trans','induction','unpack'],
  12:['balance','credit','debt','negI','plusI','timesI','absI','distI','zero','one'],
  13:['ratio','topQ','bottomQ','oneQ','plusQ','timesQ','negQ','invQ','divQ','app','bind'],
  14:['app','bind','induction','strong','witness','unpack','pair','left','right','subst']
}
const logic=['testWire','app','bind','pAnd','pOr','pIf','pFalse','pNot','pIff','eachBit','someBit','eqBit','low','high']
const natural=['testWire','zero','one','succ','predNat','addNat','mulNat','powNat','subN','twice','minN','maxN','evenB']
export function shelf(ch,t,known){
  let keys=shelves[ch]
  if(t.workshop){
    if(ch>=3&&ch<=7)keys=logic
    else if(ch===14)keys=['testWire','app','bind','recur','choose','emptyL','pushL','foldL','lengthL','sumL','earlier','halfN',...natural]
    else if(ch>=9&&ch<=11)keys=natural
    else keys=['testWire',...keys]
  }
  const {only,disabled=[],canAdd=true,unlock}=t.components
  if(!canAdd)return []
  return [...new Set([...unlock,...keys])].filter(k=>known.has(k)&&(!only||only.includes(k))&&!disabled.includes(k))
}
export function route(raw=bank()){
  const byId=new Map(raw.map(l=>[l.id,l]))
  const result=[],known=new Set()
  let last
  for(const [s,chapters] of [[1,foundations],[2,arithmetic]]){
    for(const [index,steps] of Object.entries(chapters)){
      const ch=Number(index)+(s===2?8:0)
      const {series,chapter}=raw.find(l=>l.series.id===s&&l.chapter.id==index)
      for(const step of steps){
        const l=structuredClone(typeof step==='string'?byId.get(step):step)
        if(!l)throw Error('Missing '+step)
        // Keep the producers. Their old follow-ups handed out every instance
        // of a truth table or a fully specialized congruence proof.
        if(['07-and','s2-2-mulEq'].includes(l.id))l.tasks=l.tasks.slice(0,1)
        if(l.id==='03-neg'){
          l.tasks=l.tasks.slice(-1)
          l.tasks[0].intro='刚才构造的否定在证明里就是通向矛盾的函数。现在从同一个条件里找出互相冲突的信息。'
        }
        if(l.id==='05-refl'){
          l.tasks=l.tasks.slice(1)
          l.tasks[0].intro='自反性可以证明任意项与自身相等。手里只有命题 P，还不知道它是真是假。要证明 P = P，需要先证明 P 吗？'
        }
        if(!l.chapter)Object.assign(l,{chapter,series})
        if(l.chapter.id!=index||l.series.id!==s)throw Error(l.id)
        if(mandatory.has(l.id))l.tutorial??=l.encyclopedia.title
        l.phase??=l.tutorial?(l.tasks.some(t=>t.creates)?'build':'learn'):'practice'
        const required=new Set(last?[last]:[])
        for(const id of (l.requires||[]).map(id=>replacements[id]||id))if(!result.some(v=>v.id===id&&v.tutorial))required.add(id)
        l.requires=[...required]
        const toolkit=new Set(known)
        for(const t of l.tasks){
          const c=t.components
          c.unlock??=c.recommended
          for(const k of c.unlock)toolkit.add(k)
          if(t.workshop)c.only??=dataTools.filter(k=>toolkit.has(k))
          else if(t.behavior&&!c.only){
            c.dataOnly=true
            c.only=[...toolkit].filter(k=>!Object.hasOwn(ops,k))
          }
          c.recommended=shelf(ch,t,toolkit)
          if(l.phase==='master')t.hints=[]
        }
        if(l.tutorial){
          last=l.id
          for(const k of toolkit)known.add(k)
          for(const t of l.tasks)if(t.creates)known.add(t.creates)
        }
        result.push(l)
      }
    }
  }
  // The general final theorem has the same interface as the square-root
  // lemma consumed by real analysis. Resolve the proof to the new producer.
  const end=result.at(-1)
  if(end.id==='lab-sqrt'){
    end.id='s2-6-sqrt'
    end.tasks[1].inputs.at(-1).term='q_s2_6_sqrt_1_0_0'
    last=end.id
  }
  for(const l of raw.filter(l=>l.series.id>=3)){
    const copy=structuredClone(l)
    copy.requires=[...new Set([last,...(l.requires||[]).map(id=>replacements[id]||id).filter(id=>byId.get(id)?.series.id>=3||!result.find(x=>x.id===id)?.tutorial)])]
    result.push(copy)
  }
  return result
}
