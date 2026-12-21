// Recheck the closed final term and all constants it mentions using the
// independent checker shipped with the pinned frontier toolchain.
import {execFileSync,spawnSync} from 'node:child_process'
import {copyFileSync,readFileSync as read,writeFileSync,mkdtempSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join,delimiter} from 'node:path'
import {projects,digest,replayHash} from './verification-inputs.mjs'

const {cwd,module,root}=projects.frontier
const {projects:{frontier}}=JSON.parse(read('dist/generated/verification.json'))
const src='dist/generated/'+module+'.lean'
const inputsSHA256=replayHash()
if(frontier.trace.root!==root||frontier.sourceSHA256!==digest(read(src)))throw Error('Verify the current references first')
const tmp=mkdtempSync(join(tmpdir(),'qed-replay-'))
const env=(...args)=>execFileSync('lake',['env',...args],{cwd,encoding:'utf8',maxBuffer:32e6}).trim()
try{
  const file=join(tmp,module+'.lean')
  copyFileSync(src,file)
  if(env('lean','--version')!==frontier.version)throw Error('Run verify.mjs with the same toolchain first')
  env('lean','-j4','-R',tmp,'-o',join(tmp,module+'.olean'),file)
  const path=tmp+delimiter+env('printenv','LEAN_PATH')
  const check=spawnSync('lake',['env','con-leche','--verified','--jobs=4','--olean',
    '--constant='+root,'--search-path='+path,module],{cwd,encoding:'utf8',maxBuffer:16e6})
  const output=check.stdout+check.stderr
  const accepted=output.match(/accepted (\d+) declarations \(--verified\)/)
  if(check.status!==0||!accepted)throw check.error||Error('Independent check failed\n'+output)
  if(inputsSHA256!==replayHash())throw Error('Replay inputs changed during the check')
  const report={root,checker:'con-leche',mode:'verified',declarations:Number(accepted[1]),
    sourceSHA256:frontier.sourceSHA256,inputsSHA256}
  writeFileSync('dist/generated/frontier-check.json',JSON.stringify(report,null,2)+'\n')
  console.log(root,accepted[0])
}finally{rmSync(tmp,{recursive:true,force:true})}
