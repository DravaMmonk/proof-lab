import {icon} from '../assets/art.js'
import {$,esc,textBtn} from './dom.js'
import {lessons,number,data,session,slot} from '../course/session.js'
import {go} from '../board/board.js'
import {dialog,topDialog,actionBar,primary} from './dialogs.js'
import {configButton} from './settings.js'

function closeSlots(focus=false){
  const menu=$('slot-menu')
  if(!menu||menu.hidden)return
  menu.hidden=true
  const trigger=menu.previousElementSibling
  trigger.setAttribute('aria-expanded','false')
  if(focus)trigger.focus({preventScroll:true})
}
function slots(trigger){
  const menu=$('slot-menu')
  if(!menu.hidden)return closeSlots(true)
  menu.innerHTML='<div class="slot-list">'+session.group.saves.map((s,i)=>
    textBtn('slot:'+i,s.name,i===session.group.index?'check':'file','slot-choice','aria-pressed="'+(i===session.group.index)+'"')).join('')+'</div>'+
    '<div class="slot-actions">'+textBtn('duplicate','另存为','copy')+textBtn('rename','重命名','edit')+
    textBtn('import','导入电路','file')+textBtn('export','导出电路','save')+'</div>'+
    textBtn('notebook','我的证明','book')+configButton()
  menu.hidden=false
  trigger.setAttribute('aria-expanded','true')
  const bounds=menu.getBoundingClientRect()
  menu.style.maxHeight=innerHeight-bounds.top-14+'px'
  menu.scrollTop=0
  const selected=menu.querySelector('[aria-pressed=true]')
  selected.scrollIntoView({block:'nearest'})
}
document.addEventListener('focusin',e=>{
  if(!e.target.closest('.board-corner'))closeSlots()
})
function naming(dup){
  const d=dialog(dup?'另存为':'重命名','<label>方案名称<input id="name" maxlength="20" value="'+esc(dup?'方案 '+(session.group.saves.length+1):slot().name)+'"></label><p class="form-error"></p>'+actionBar(textBtn('close','取消'),primary(dup?'savecopy':'savename','保存')))
  d.querySelector('input').select()
}
function exportConfig(){
  if(!data.developer)return
  const src=JSON.stringify(lessons[session.at].config,null,2)+'\n'
  const filename=session.lesson.id+'.json'
  dialog('导出本关配置','<h3>'+number(session.at)+'　'+esc(session.lesson.name)+'</h3><p>包含本关全部任务的题面、案例、元件规则、初始接线、参考答案、提示和通关结语。个人方案与进度另行保存。</p>'+
    '<a class="all-configs btn dev-control" href="./generated/proof-levels-v2.zip" download>'+icon('code',17)+'下载全部关卡配置（含参考答案）</a>'+
    textBtn('get-proof','导出当前任务证明图','save','btn dev-control')+
    '<p class="sub">证明图 JSON 包含当前接线在所有案例中的推断结果，保留未完成的输入。仅供开发检查，不包含个人档案。</p>'+
    '<pre class="config-preview" tabindex="0">'+esc(src)+'</pre>'+
    actionBar(textBtn('copy','复制 JSON','copy','btn dev-control'),textBtn('get-config','下载 '+filename,'save','btn dev-control')),'reading')
}
function downloadJSON(contents,filename){
  const u=URL.createObjectURL(new Blob([contents],{type:'application/json;charset=utf-8'}))
  const a=document.createElement('a')
  a.href=u;a.download=filename;document.body.append(a);a.click();a.remove()
  setTimeout(()=>URL.revokeObjectURL(u),5000)
}
function transfer(out){
  dialog(out?'导出电路':'导入电路','<p>'+(out?'可复制接线文本，或下载为 JSON 文件。':'粘贴或选取当前任务的接线文件。导入后将新建方案。')+'</p>'+
    (out?'':'<input type="file" id="upload" accept=".json,application/json">')+
    '<textarea id="transfer" spellcheck="false" aria-label="电路文本" '+(out?'readonly':'')+'>'+(out?esc(JSON.stringify({version:1,level:session.lesson.id,taskId:session.lesson.taskId,board:session.board})): '')+'</textarea><p class="form-error"></p>'+
    actionBar(...(out?[textBtn('copy','复制','copy'),primary('download','下载文件')]:[textBtn('close','取消'),primary('load','导入')])))
}
function addSlot(name,b){
  delete session.group.returnIndex
  session.group.index=session.group.saves.push({name,board:b})-1
  go(session.at,true)
}
async function copyText(){
  const el=topDialog().querySelector('pre,textarea'),v=el.value||el.textContent
  try{await navigator.clipboard.writeText(v)}
  catch{
    const area=document.createElement('textarea')
    area.value=v;topDialog().append(area);area.select()
    const ok=document.execCommand('copy')
    area.remove()
    if(!ok){el.focus();el.select?.();return}
  }
  topDialog()?.querySelector('[data-do="copy"] span')?.replaceChildren('已复制')
}

export {closeSlots,slots,naming,exportConfig,downloadJSON,transfer,addSlot,copyText}
