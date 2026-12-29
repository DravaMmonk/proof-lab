import {notation} from '../board/notation.js'
import {session} from '../course/session.js'
import {displayType,choiceSource} from '../core/proof.js'
import {parts} from '../core/components.js'
import {esc,code} from './dom.js'
import {actionBar,dialog,primary} from './dialogs.js'

export function showDependencies(){
  if(session.task.assessment!=='noChoice')return
  const {ir}=session.report,used=new Set(ir.used)
  const via=choiceSource(ir),{full}=notation(session.task,session.report)
  const rules=Object.entries(ir.laws||{}).map(([op,rule])=>({...rule,id:ir.nodes.find(n=>n.op===op&&used.has(n.id))?.id}))
  const cards=[...ir.given,...rules].map(g=>{
    const status=used.has(g.id)?'<small class="used">接入目标</small>':'<small>未使用</small>'
    const origin=g.constant?'公理依赖　'+(g.axioms.join('、')||'无'):'由题目给出'
    return '<div class="dependency"><b>'+esc(g.label||g.term)+'</b>'+status+
      '<p>'+code(full(displayType(g.type)))+'</p><p>'+esc(origin)+'</p></div>'
  }).join('')
  const finding=via?'「'+(via.label||via.term||ir.laws?.[via.op]?.label||parts[via.op][0])+'」把选择公理带入了当前推导。':
    '沿当前目标回溯，未发现对选择公理的依赖。'
  dialog('查看依赖','<p class="grading-note">'+esc(finding)+'</p><p>从目标沿线往回看。画布上没有参与这份推导的卡片不计入依赖。</p>'+
    cards+'<p>卡片的公理清单由 Lean 离线核对。排中律和双重否定消去也会用到选择公理。本题由游戏按当前接线检查。</p>'+
    actionBar(primary('close','回到画布','undo')),'reading dependencies bottom-sheet')
}
