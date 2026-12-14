import {readFileSync as read} from 'node:fs'
import {createHash} from 'node:crypto'
export const digest=x=>createHash('sha256').update(x).digest('hex')
export function inputsHash(){
  const files=['lean-toolchain','lean/Prelude.lean','verify.mjs','verification-inputs.mjs','export-proofs.mjs',
    ...['proof','proof-ir','proof-package','lean-preview','lessons','type-text'].map(n=>'dist/'+n+'.js'),
    'dist/levels/index.json',...JSON.parse(read('dist/levels/index.json')).map(f=>'dist/levels/'+f)]
  return digest(JSON.stringify(files.map(f=>[f,digest(read(f))])))
}
export function checkRelease(){
  const report=JSON.parse(read('dist/verification.json'))
  if(report.inputsSHA256!==inputsHash()||report.sourceSHA256!==digest(read('dist/References.lean')))
    throw Error('关卡或证明代码已变动，请先运行 node verify.mjs 更新 Lean 离线核验。')
}
