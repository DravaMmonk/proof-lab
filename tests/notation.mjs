import assert from 'node:assert/strict'
import {lessons,targetCase} from './helpers/course.mjs'
import {assess,displayType} from '../dist/core/proof.js'
import {compact,notation} from '../dist/board/notation.js'
import {mathText} from '../dist/board/math-text.js'
import {notationKey} from '../dist/board/notation-key.js'
import {termIndex} from '../dist/board/term-index.js'
import {socketLabels} from '../dist/board/port-display.js'
import {glyphs} from '../dist/assets/fonts/port-glyphs.js'
import {formulaMarkup,slotFormula,rewriteMarkup} from '../dist/ui/dom.js'

const fractionParts=html=>Array.from(html.matchAll(/<mtext><span>(.*?)<\/span><\/mtext>/gs),m=>m[1])
for(const slash of ['/','⁄','∕']){
  assert(glyphs[slash])
  assert.deepEqual(fractionParts(formulaMarkup('π² '+slash+' 6')),['π²','6'])
}
assert.deepEqual(fractionParts(formulaMarkup('分子(x) / 分母(x)')),['分子(x)','分母(x)'])
assert.deepEqual(fractionParts(formulaMarkup('d/2 > 0、d/4 > 0')),['d','2','d','4'])
assert.deepEqual(fractionParts(formulaMarkup('假 / 真，真 假 / 假 假')),[])
assert.deepEqual(fractionParts(formulaMarkup('½ + 1/(n+1)²')),['1','2','1','(n+1)²'])
assert.deepEqual(fractionParts(formulaMarkup('(f(b) − f(a)) / (b − a)')),['f(b) − f(a)','b − a'])
assert.deepEqual(fractionParts(formulaMarkup('|s−1|/|s|')),['|s−1|','|s|'])
assert.deepEqual(fractionParts(rewriteMarkup([{text:'a',changed:true},{text:' / b'}])),['<u>a</u>','b'])
assert.match(fractionParts(slotFormula('○1 / 2'))[0],/<svg .*aria-label="项 1"/)
assert.equal(formulaMarkup('G/ker(f)　ℤ/nℤ　Gal(E/K)　Gal(E/Fix(H))'),'G/ker(f)　ℤ/nℤ　Gal(E/K)　Gal(E/Fix(H))')
assert.equal(formulaMarkup('a/(b/c)').match(/<mfrac/g).length,2)

const goal=(number,index)=>mathText(compact(notation(targetCase(number,index)).goalLabel(0)))
const descent=targetCase('11-6')
const givens=descent.given.map(g=>mathText(notation(descent).full(displayType(g.type))))
assert.deepEqual(givens,['A ≠ ∅','∀x ∈ A, ∃y ∈ A, y < x','(∀x ∈ A, ∃y ∈ A, y < x) ⇒ A = ∅'])
assert(notationKey(descent).includes('A = {x ∈ ℕ ∣ P(x)}'))
assert.equal(goal('11-6',1),'∃x ∈ A, ∀y ∈ A, x ≤ y')
assert.equal(goal('1-2'),'Σ*')
assert.equal(notation(lessons.find(l=>l.number==='7-4').tasks[0].cases[1]).full('Injective f'),'(f : D ↪ E)')
assert.equal(goal('29-2'),'p ∈ 𝒮(E)')
assert.equal(goal('33-2'),'S ∈ 𝒞')
assert.equal(goal('33-4'),'¬(t : ℕ ↠ 𝔹^ℕ)')
assert.equal(goal('33-4',1),'¬(f : ℕ ↠ ℝ)')
const surjection=targetCase('33-4',1)
assert.match(mathText(notation(surjection).full(surjection.given[1].type)),/\(D ∘ f\) : ℕ ↠ 𝔹\^ℕ/)
assert.equal(mathText(notation(targetCase('22-2')).full('Function.Injective f')),'(f : A ↪ B)')
assert.equal(mathText(notation(targetCase('38-2')).full('Q.conjugate (Q.conjugate z)')),'z̿')
assert.equal(mathText(notation(targetCase('58-3',1)).full('Q.more')),'(x ↦ x+1)')
assert.equal(formulaMarkup('𝔹^ℕ'),'𝔹<sup>ℕ</sup>')
for(const mark of ['̄','̿'])assert.equal(glyphs[mark][0],0)
assert.equal(goal('14-9'),'q × q = 2 ⇒ r ∈ D')
assert.equal(goal('10-13'),'2³ + 1 : ℕ')
assert.equal(goal('35-2'),'(g ∘ f)′(x) = (b × a)')
assert.equal(goal('37-3'),'(∑ₙ gₙ)′(x) = ∑ₙ dₙ(x)')
assert.equal(goal('39-1',1),'exp(2πi) = 1')
assert.equal(goal('50-4'),'log ∗ μ = Λ')
assert.equal(mathText('a * b'),'a × b')
assert.match(goal('60-2',1),/^∃f : ℝ → ℝ, f\(x\) = o\(x\)/)
assert.match(goal('63-1'),/∀ε ∈ ℝ, 0 < ε ⇒ ∃C ∈ ℝ/)
assert.match(goal('63-4',1),/^∃C ∈ ℝ, R\(d,x\) ≤ C/)
assert.equal(mathText('P → Q'),'P ⇒ Q')
assert.equal(mathText('f : A → B'),'f : A → B')
assert.equal(mathText('f a ≤ 0 → 0 ≤ f b'),'f(a) ≤ 0 ⇒ 0 ≤ f(b)')
assert.equal(mathText('f(x) → 0'),'f(x) → 0')
assert.equal(mathText('Q.RingLaws → Q.Inverses → Q.FieldLaws'),'R ⇒ I ⇒ F')
assert.equal(mathText('Q.Shrinks → Q.Body'),'H → B')
assert.match(mathText('Q.Shrinks → Q.BitSpec bits'),/^H ⇒ b\(0\)/)
assert.equal(mathText('bits 1 = Nat.succ (bits 0)'),'b(1) = S(b(0))')
assert.equal(mathText('Nat.factorial n'),'n!')
assert.equal(mathText('π ^ 2 / 6'),'π²/6')
assert.equal(formulaMarkup('x ^ |F| = x'),'x<sup>|F|</sup> = x')
assert.equal(formulaMarkup('a ^ φ(p) mod p'),'a<sup>φ(p)</sup> mod p')
assert.equal(notation(targetCase('63-6')).prose('L(s)'), 'L(s,χ₀)')
assert.equal(notation(descent).full('down'),'h₂')
const drafts=notation(targetCase('62-3'))
for(const h of drafts.proofs.values())assert(!['h₁','h₂'].includes(h))
assert.equal(mathText('false true 0 1'),'𝟘 𝟙 0 1')
assert.equal(mathText(compact('∀ h : D(P,R), ∀ k : D(P,R), h = k')),'∀h : D(P,R), ∀k : D(P,R), h = k')
assert.equal(formulaMarkup('a ^ (b + 1) × ζ_{K}'),'a<sup>b + 1</sup> × ζ<sub>K</sub>')
assert.match(slotFormula('○1 ^ ○2'),/<sup><svg .*aria-label="项 2"/)
assert.equal(formulaMarkup('a^{<img>}'),'a<sup>&lt;img&gt;</sup>')

// Font generation fails if either weight lacks an outline. Also guard the
// opposite direction: symbols actually emitted by the course must be included.
const missing=new Set()
function check(text){
  const rendered=mathText(text)
  assert.doesNotMatch(rendered,/\$\d|\bundefined\b/)
  for(const c of rendered){
    if(/[\s\p{Script=Han}\u3000-\u303f\uff00-\uffef]/u.test(c))continue
    if(!Object.hasOwn(glyphs,c))missing.add(c)
  }
}
for(const level of lessons)for(const t of level.tasks)for(const task of t.cases){
  const view=notation(task)
  for(const row of notationKey(task))check(row)
  for(const [i,g] of task.given.entries())check(view.givenLabel(i,view.full(displayType(g.type))))
  task.goals.forEach((_,i)=>check(view.goalLabel(i)))
  for(const board of [t.start,t.config.referenceAnswer]){
    const report=assess(board,task),v=notation(task,report)
    const index=termIndex(task,board,report,v.visible,undefined,v)
    for(const [id,name] of v.proofs){
      assert(!v.visible.has(id))
      if(!id.startsWith('l'))assert.equal(index.names[id],name)
    }
    const seen=new Set()
    for(const row of index.rows){
      const key=row.ports.values().next().value
      const term=v.proofs.get(key)===row.term?row.term:mathText(v.full(row.term))
      if(/^h[₀-₉]+$/u.test(term)){
        assert(!seen.has(term),level.number+' repeats '+term)
        seen.add(term)
      }
      check(term)
      check(v.full(row.type,key))
    }
    const labels=socketLabels(report,v.full,v.visible,index.names)
    for(const label of Object.values(labels))check(compact(label))
  }
}
assert.deepEqual([...missing],[])
