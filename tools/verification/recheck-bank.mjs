// Reuse a committed Lean run only for a byte-identical proof bank. This is
// useful when changing the browser, the solver or adding another workspace.
// New references always require their own Lean run. Never edit the audit,
// axiom sets, project metadata, or proof source files in this mode.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {bank} from '../course/route.mjs'
import {course} from '../../dist/course/lessons.js'
import {proofPackage} from '../../dist/core/proof-package.js'
import {digest,inputsHash,projects} from './verification-inputs.mjs'
import {leanSource} from './lean-source.mjs'

const git=(...args)=>execFileSync('git',args,{maxBuffer:16e6})
const base=git('rev-parse','--verify','--end-of-options',(process.argv[2]||'HEAD')+'^{commit}').toString().trim()
const old=filename=>git('show',base+':'+filename)
const list=new Set(git('ls-tree','-r','--name-only',base).toString().split('\n'))
const filename='dist/generated/verification.json'
const cached=JSON.parse(old(filename))
const inputs=inputsHash()
assert.equal(inputsHash(f=>list.has(f)?old(f):null),cached.inputsSHA256,'Lean project, locks or bank changed. Run verify.mjs')
const {lessons}=course(bank())
const packets=lessons.flatMap(l=>l.tasks.map(t=>proofPackage(lessons,t,t.config.referenceAnswer)))
assert(packets.every(p=>p.policy.boardValid&&p.cases.every(c=>c.exercisePassed)))
assert.equal(digest(JSON.stringify(packets)),cached.referencesSHA256,'Reference graph changed. Run verify.mjs')
const workspace=new Map(lessons.map(l=>[l.id,l.config.proofWorkspace??'course']))
for(const [id,project] of Object.entries(projects)){
  const group=packets.filter(p=>workspace.get(p.level)===id)
  const {source,checks,rows}=leanSource(project,lessons,group)
  const file='dist/generated/'+project.module+'.lean'
  assert.equal(digest(source),cached.projects[id].sourceSHA256)
  assert(Buffer.from(source).equals(old(file))&&readFileSync(file).equals(Buffer.from(source)))
  assert.deepEqual(rows.map(row=>({...row,workspace:id})),cached.rows.filter(r=>r.workspace===id))
  assert.equal(checks.length,cached.projects[id].declarations)
  assert(checks.every(k=>Object.hasOwn(cached.axioms,k)))
  console.log(project.module,checks.length,'unchanged declarations')
}
assert.equal(inputs,inputsHash())
const report={...cached,inputsSHA256:inputs,verifiedAt:cached.verifiedAt||base}
writeFileSync(filename,JSON.stringify(report,null,2)+'\n')
console.log('Identical sources, task graphs, audit rows and pins. Reused the verified bank from',report.verifiedAt)
