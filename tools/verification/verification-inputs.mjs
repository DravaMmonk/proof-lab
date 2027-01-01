import {readFileSync as read,readdirSync} from 'node:fs'
import {createHash} from 'node:crypto'

export const digest=x=>createHash('sha256').update(x).digest('hex')
const hashes=files=>files.map(f=>[f,digest(read(f))])
const pins=['lean-toolchain','lakefile.toml','lake-manifest.json']
const project=(dir,module)=>{
  const names=readdirSync(dir).filter(f=>f.endsWith('.lean')&&!['Prelude.lean','Trace.lean'].includes(f))
  const cwd=dir==='lean'?'.':dir
  return {cwd,module,pins:pins.map(f=>cwd+'/'+f),sources:['Prelude.lean',...names.sort()].map(f=>dir+'/'+f)}
}
export const projects={
  course:project('lean','References'),
  frontier:{...project('lean/frontier','Frontier'),after:'lean/frontier/Trace.lean',root:'q_s9_5_line_2_0_0'}
}
export const programFiles=['computation','creations','proof','proof-ir','proof-package','lean-preview','components','signatures','type-text',
  'workshop/operators','workshop/contracts','workshop/experiment','workshop/exact'].map(n=>'dist/core/'+n+'.js')
export function inputsHash(previousCode){
  const files=[...Object.values(projects).flatMap(p=>[...p.pins,...p.sources,...(p.after?[p.after]:[])]),
    ...['verify','lean-source','verification-inputs','export-proofs'].map(n=>'tools/verification/'+n+'.mjs'),
    ...programFiles,'dist/course/lessons.js',
    'dist/levels/index.json',...JSON.parse(read('dist/levels/index.json')).map(f=>'dist/levels/'+f)]
  // In reuse mode the old report still has to authenticate every current level,
  // Lean input, toolchain pin and dependency lock. Only the JS translator can differ.
  if(previousCode){
    const entries=files.flatMap(f=>{
      const bytes=f.endsWith('.js')||f.endsWith('.mjs')?previousCode(f):read(f)
      return bytes==null?[]:[[f,digest(bytes)]]
    })
    return digest(JSON.stringify(entries))
  }
  return digest(JSON.stringify(hashes(files)))
}
export const replayHash=()=>digest(JSON.stringify(hashes([...projects.frontier.pins,'dist/generated/Frontier.lean','tools/verification/replay.mjs'])))
export function workshopHash(){
  const files=[
    ...['author','foundations','arithmetic','applications','curriculum','pacing','paired','route','rules'].map(f=>'tools/course/'+f+'.mjs'),
    'dist/course/merged-boards.js',
    'tools/verification/WorkshopPrelude.lean','tools/verification/workshop-source.mjs','tools/verification/workshop.mjs'
  ]
  return digest(JSON.stringify([inputsHash(),...hashes(files)]))
}
export function checkRelease(){
  const report=JSON.parse(read('dist/generated/verification.json'))
  if(report.inputsSHA256!==inputsHash()||Object.entries(projects).some(([id,p])=>
    report.projects[id].sourceSHA256!==digest(read('dist/generated/'+p.module+'.lean'))))
    throw Error('关卡或证明代码已变动，请先运行 node tools/verification/verify.mjs 更新 Lean 离线核验。')
  const workshop=JSON.parse(read('dist/generated/workshop-check.json'))
  if(workshop.inputsSHA256!==workshopHash()||!workshop.declarations||
    workshop.projects.workshop.sourceSHA256!==digest(read('dist/generated/Workshop.lean')))
    throw Error('新课程或判题代码已变动，请运行 node tools/verification/workshop.mjs 核验新课程。')
  const replay=JSON.parse(read('dist/generated/frontier-check.json'))
  if(replay.inputsSHA256!==replayHash()||replay.root!==projects.frontier.root||!replay.declarations)
    throw Error('请运行 node tools/verification/replay.mjs 复核终章。')
}
