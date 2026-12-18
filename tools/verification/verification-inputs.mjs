import {readFileSync as read} from 'node:fs'
import {createHash} from 'node:crypto'
export const digest=x=>createHash('sha256').update(x).digest('hex')
export function inputsHash(){
  const files=['lean-toolchain','lean/Prelude.lean',...['verify','verification-inputs','export-proofs'].map(n=>'tools/verification/'+n+'.mjs'),
    ...['computation','proof','proof-ir','proof-package','lean-preview','components','signatures','type-text'].map(n=>'dist/core/'+n+'.js'),'dist/course/lessons.js',
    'dist/levels/index.json',...JSON.parse(read('dist/levels/index.json')).map(f=>'dist/levels/'+f)]
  return digest(JSON.stringify(files.map(f=>[f,digest(read(f))])))
}
export function checkRelease(){
  const report=JSON.parse(read('dist/generated/verification.json'))
  if(report.inputsSHA256!==inputsHash()||report.sourceSHA256!==digest(read('dist/generated/References.lean')))
    throw Error('关卡或证明代码已变动，请先运行 node tools/verification/verify.mjs 更新 Lean 离线核验。')
}
