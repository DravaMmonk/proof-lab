import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

// A home controls travel and placement only. A task can belong to many proofs.
export const groves=[
  ['Logic and functions',[
    ['Functions','01-01 01-02 01-03 01-letters lab-ledger 01-04 02-01 02-nested lab-watch lab-again-twice 02-03 02-pass-id 01-05 02-two-modes lab-callbacks 06-inj'],
    ['Implication','02-05 02-06 lab-claims lab-again-promise lab-fixed-truth lab-denial lab-apply-evidence lab-assume lab-deny-proof lab-broken-promise s9-4-circle s9-4-audit'],
    ['Conjunction','lab-both 03-01 03-elim 04-03-reverse 03-project 03-false 03-02 03-neg 03-03 03-06 09-meet lab-outside lab-included lab-image'],
    ['Disjunction','lab-either lab-access 03-04 03-cases 03-mirror lab-negative-chain 03-morgan lab-iff-directions lab-fault lab-equiv 03-iff lab-logic-boundary 08-branch 08-morgan'],
    ['Witnesses','04-01 04-02 04-open 04-03 lab-ranges 04-none 04-06 lab-depend 04-carry 05-counter'],
    ['Negation','08-em 08-conflict 08-deny 08-dne 08-refute 08-equivalence'],
  ]],
  ['Recursion and arithmetic',[
    ['Switches','07-fare 07-select 07-and 07-option 07-or lab-different lab-switch-proof 07-toggle lab-carry lab-memory'],
    ['Iteration','07-rec 07-induct lab-principle 07-invariant lab-mutual s2-1-stride lab-staircase s2-1-all lab-successor s2-1-gap lab-lists lab-total lab-inventory s2-6-prefix s2-6-strong'],
    ['Counting','s2-1-step s2-1-unit s2-1-pred lab-edge s2-2-count lab-join lab-again-double s2-2-addEq lab-left-zero lab-shift lab-swap lab-cancel lab-nest lab-rewire lab-repairs lab-cut lab-overdraft lab-mirror lab-distance lab-merge lab-cross lab-separation lab-symmetry'],
    ['Powers','s2-2-mul s2-2-power lab-loss lab-border s2-2-mulEq s2-2-machine lab-power-tiles lab-halves lab-reduce lab-overflow lab-bit-depth'],
    ['Rational numbers','lab-fraction lab-reciprocal lab-opposite lab-unit lab-product lab-unit-sides lab-cancel-fraction lab-left-inverse lab-unique lab-identify lab-common lab-divide lab-inside lab-affine lab-hole lab-refine lab-smaller lab-scale-down'],
    ['Descent','lab-descent lab-least lab-digits lab-drop s2-6-sqrt s3-5-four s9-4-prefix'],
  ]],
  ['Equality and structure',[
    ['Equality','05-subst 05-trans lab-again-reading 05-symm 05-def 05-refl 05-places 04-04 05-congr lab-collapse 05-chain lab-retract'],
    ['Order','09-member lab-order lab-pay lab-strict lab-lower lab-upper lab-clamp lab-meet-order lab-bounds lab-strict-chain'],
    ['Quotients','09-relation 09-quot 09-distinguish 09-final lab-fibres s4-1-pigeon s4-1-quot s4-1-inverse'],
    ['Symmetries','s4-2-order s4-2-cancel s4-2-kernel s4-2-lagrange s4-8-splitting s4-8-galois s4-8-radicals'],
    ['Fields','s4-3-zero s4-3-ideal s4-3-hom s4-4-division s4-4-finite s4-4-ordered s4-8-algebraic'],
    ['Roots','s4-5-eval s4-5-factor s4-5-double s4-6-rank s4-6-eigen s4-6-det'],
  ]],
  ['Primes and congruences',[
    ['Divisibility','lab-square-even lab-split-even s3-1-witness s3-1-euclid s3-1-cancel s3-1-bounds s3-3-multiset s3-3-exist s3-3-unique s8-1-totient s8-1-mobius s8-1-weight s8-1-invert'],
    ['Primes','s3-2-factor s3-2-test s3-2-factorial s3-2-infinitude s3-6-sieve s3-6-gap s3-6-count s3-6-bertrand s8-3-primes s8-5-progression'],
    ['Congruences','lab-square-sign s3-4-remainder s3-4-inverse s3-4-totient s3-4-crt s3-5-linear s3-5-pyth s3-7-square s3-7-symbol s3-7-reciprocity'],
    ['Characters','s4-7-character s4-7-orthogonal s4-7-dual s8-5-character s8-5-twist s9-5-weight'],
    ['Prime counting','s8-7-count s8-7-regular s8-7-ikehara s8-7-pnt s9-2-error s9-5-epsilon'],
  ]],
  ['Limits and calculus',[
    ['Limits','s5-1-completion s5-1-bounds s5-1-root s5-2-threshold s5-2-uniform s5-2-limit s5-2-cauchy s5-8-radius'],
    ['Continuity','s5-4-open s5-4-closed s5-4-subsequence s5-4-cantor s5-5-delta s5-5-max s5-5-ivt s5-7-measure'],
    ['Slopes','s5-6-slope s5-6-chain s5-6-taylor s5-6-rolle s5-8-differentiate'],
    ['Integration','s5-3-harmonic s5-3-alternate s5-3-product s5-7-riemann s5-7-split s5-7-improper s5-7-fundamental s5-8-parity s5-8-integrate s7-2-basel'],
  ]],
  ['Complex analysis and spectra',[
    ['Complex plane','s6-1-axes s6-1-norm s6-1-polar s6-2-euler s6-2-log s6-3-cr s6-3-isolated s7-1-period'],
    ['Analytic continuation','s6-3-analytic s6-5-taylor s6-5-identity s6-5-bounded s6-5-fta s6-5-maximum s6-7-unique s6-7-argument s6-7-rouche s8-4-continue'],
    ['Contour integrals','s6-4-path s6-4-hole s6-4-recover s6-6-patch s6-6-mode s6-6-singular s6-6-residues s9-3-ideals'],
    ['Frequencies','s7-1-ortho s7-1-alias s7-2-synthesis s7-2-parseval s7-2-filter s7-3-zero s7-3-convolution s7-3-gaussian s7-3-inverse s7-4-periodize'],
    ['Transforms','s7-4-poisson s7-4-theta s7-5-gamma s7-5-jacobi s7-5-mellin s7-5-beta s8-6-equation'],
  ]],
  ['Zeta and its zeros',[
    ['Products','s8-2-term s8-2-product s8-2-boundary s8-3-factors s8-3-euler s8-4-inverse s8-4-pole s8-4-two'],
    ['Reflection','s8-6-dual s8-6-reflect s8-6-xi s8-9-trivial s9-1-quartet s9-1-strip'],
    ['Counting zeros','s8-8-zeros s8-8-perron s8-8-size s8-8-riesz s8-8-explicit s8-9-margin s8-9-window s8-9-rvm'],
    ['Critical line','s8-9-hardy s9-1-model s9-3-test s9-3-spectrum s9-3-gaps'],
    ['Equivalence','s9-2-half s9-2-li s9-2-weil'],
  ]],
  ['Riemann Hypothesis',[
    ['Riemann Hypothesis','s9-5-residue s9-5-power s9-5-gap s9-5-transfer s9-5-line'],
  ]],
]

export const homes=new Map()
for(const [topic,trees] of groves){
  for(const [tree,ids] of trees){
    for(const id of ids.split(' ')){
      assert(!homes.has(id),'Duplicate home for '+id)
      homes.set(id,{topic,tree})
    }
  }
}

// Clockwise from the top. Keep tasks in lesson order inside each small tree.
const clockwise=['Logic and functions','Primes and congruences','Zeta and its zeros',
  'Complex analysis and spectra','Limits and calculus','Equality and structure','Recursion and arithmetic']
const topics=new Map(groves)
const orderedTrees=clockwise.flatMap(topic=>topics.get(topic).map(([tree])=>tree))
export const order=new Map(orderedTrees.map((tree,i)=>[tree,i]))

// Layout is solved offline. Stable task IDs keep the plan independent of
// changes to chapter numbering, save slots and progression.
export function worldLayouts(nodes){
  const plans=JSON.parse(readFileSync(new URL('./course/atlas-plan.json',import.meta.url)))
  function resolve(rows){
    const cells=new Map(),width=rows[0].split(' ').length
    rows.forEach((row,y)=>{
      const ids=row.split(' ')
      assert.equal(ids.length,width)
      ids.forEach((id,x)=>{
        if(id==='.')return
        if(!cells.has(id))cells.set(id,[x,y,1,1])
        else{
          const r=cells.get(id)
          assert.equal(id,'s9-5-line@2')
          assert.equal(x-r[0]+y-r[1],1)
          r[2]+=x-r[0]
          r[3]+=y-r[1]
        }
      })
    })
    assert.equal(cells.size,nodes.length,'Regenerate the map with node tools/arrange-world.mjs')
    const rects=nodes.map(n=>{
      assert(cells.has(n.id),'No location for '+n.id)
      return cells.get(n.id)
    })
    return {width,height:rows.length,rects}
  }
  return {desktop:resolve(plans.desktop),portrait:resolve(plans.portrait)}
}

// Keep the opening and the common center level. Elsewhere grow the columns
// in both directions, giving larger input banks more space. Adjacent tasks
// share the same edge, so staggered rows cannot leave gaps or overlap.
function packColumns(nodes,{rects,width,height},phone){
  const columns=Array.from({length:width},()=>[])
  for(const [i,[x,y,w,h]] of rects.entries()){
    const task=nodes[i].task
    const lanes=Math.max(task.inputs.length,task.outputs.length,1)
    const weight=phone?Math.ceil(lanes/3)+task.initialBoard.nodes.length:lanes
    for(let j=0;j<w;j++)columns[x+j].push({i,y,h,weight:Math.min(weight,5)})
  }
  const result=[]
  for(const [x,items] of columns.entries()){
    items.sort((a,b)=>a.y-b.y)
    const ratio=Math.abs((2*x+1-width)/width),mid=height/2
    const core=ratio<.24
    const reach=1-.07*ratio**3
    function edge(i){
      const a=items[i-1],b=items[i],y=b?.y??a.y+a.h
      const blend=core?Math.max(0,Math.min(1,(y-8)/3,(Math.abs(y-mid)-2)/3)):1
      const spacing=Math.sin(x*2.3+y*.39)*.17+Math.cos(.76*x)*.13
      const bank=a&&b?(a.weight-b.weight)*.025:0
      return Math.round((y+blend*((y-mid)*(reach-1)+spacing+bank))*100)/100
    }
    let top=edge(0)
    for(const [j,{i}] of items.entries()){
      const bottom=edge(j+1)
      const [col,,span]=rects[i]
      const rect=[col,top,span,Math.round((bottom-top)*100)/100]
      assert(rect[3]>.45,'Insufficient space for '+nodes[i].id)
      if(result[i])assert.deepEqual(result[i],rect)
      result[i]=rect
      top=bottom
    }
  }
  const offset=Math.min(...result.map(r=>r[1]))
  for(const r of result)r[1]=Math.round((r[1]-offset)*100)/100
  return result
}

// Ship only coordinates. The browser never loads the reference audit to
// generate the map, nor does it have to replay unopened proofs.
export function placeTasks(levels){
  assert.equal(homes.size,levels.length,'Review the world topics')
  const nodes=levels.flatMap(l=>l.tasks.map(task=>({id:l.id+'@'+task.taskId,tree:homes.get(l.id).tree,task})))
  const {desktop,portrait}=worldLayouts(nodes)
  const desk=packColumns(nodes,desktop,false),phone=packColumns(nodes,portrait,true)
  for(const [i,{task}] of nodes.entries())task.location=[desk[i],phone[i]]
}
