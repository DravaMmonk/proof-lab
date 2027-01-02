import {applyTheme} from './theme.js'
import {insertSketch} from './notebook.js'
import {proofPackage} from '../core/proof-package.js'
import {migrateCircuit,taskStatus,solved} from '../course/progress.js'
import {savedSubmission} from '../course/library.js'
import {sameCircuit} from '../board/submission.js'
import {retiredBoards} from '../course/merged-boards.js'
import {starter,validate} from '../core/proof.js'
import {restoreAudio,toggleAudio,cue} from '../assets/sound.js'
import {$,all,esc,btn,textBtn,toast,slotFormula} from './dom.js'
import {lessons,number,archive,profileId,data,hardMode,session,canAdvance,slot,save,canPlace,unavailable,unlocked} from '../course/session.js'
import {workspace,toggleWatch} from '../board/workspace.js'
import {mission,introduction,preface,book,hint} from './mission.js'
import {tools,controls} from './toolbar.js'
import {render,arrange,switchCase,go,edit,history,pick,pickPart,add,remove,stopRun} from '../board/board.js'
import {overlayHeight,revealFirstRow,revealCard,applyView} from '../board/layout.js'
import {matchingPorts} from '../board/port-state.js'
import {alternatives,terms,paintTerms,highlightTerms,syncReadings,renderBoard,refresh,labels} from '../board/render.js'
import {locateNode,submit} from '../board/run.js'
import {dialog,topDialog,close,closeAll,actionBar,primary} from './dialogs.js'
import {summary} from './summary.js'
import {otherSolution} from './solutions.js'
import {showVerification} from './verification.js'
import {showSource,showInputs} from './origins.js'
import {showDependencies} from './dependencies.js'
import {locateLevel} from './map.js'
import {showTooltip} from './tooltip.js'
import {exportConfig,showCurriculum,showChangelog,showAbout,manageProfiles,editProfile,updateProfile,manageProgress,confirmProgress,settings} from './settings.js'
import {catalog,drawCatalog,inspectPart} from './tray.js'
import {toggleReplay,caseDetail} from './case-replay.js'
import {choosePositions,detail,notebook} from './inspector.js'
import {closeSlots,slots,naming,downloadJSON,transfer,addSlot,copyText} from './slots.js'

function browsePart(el,k){
  const d=el.closest('.picker')
  if(d.currentKind||!canPlace(k))inspectPart(d,k)
  else{d.close();pickPart(k)}
}
function action(act,el){
  const [cmd,k]=act.split(':'),i=+k
  if(cmd==='task'&&i===session.taskIndex)return
  if(session.busy&&!['submit','terms','highlightTerm'].includes(cmd)){stopRun();controls()}
  if(el.closest('#slot-menu'))closeSlots(true)
  if(el.closest('.quick-tools'))close()
  switch(cmd){
    case 'close':close();break
    case 'continue':
    case 'map':
      workspace.port=workspace.moveTarget=null
      refresh()
      if(cmd==='continue')workspace.map.proceed()
      else{closeAll();workspace.map.open()}
      break
    case 'atlas':workspace.map.action(k);break
    case 'progress':showTooltip(el,true);break
    case 'locate':locateLevel(el.closest('dialog'));break
    case 'level':go(i);break
    case 'unwatch':{
      if(!workspace.watched.delete(k))break
      if(workspace.casesOpen){
        mission()
        if(workspace.phone)applyView()
      }
      refresh()
      break}
    case 'observe':
    case 'cases':{
      const previousTop=workspace.phone&&overlayHeight()
      const observe=cmd==='observe'
      const focus=el.matches(':focus-visible')
      if(observe){
        toggleWatch(workspace.sel)
        workspace.moveTarget=null
      }
      if(workspace.phone)workspace.phoneCasesOpen=observe||!workspace.phoneCasesOpen
      if(workspace.phone&&workspace.casesOpen){
        workspace.phoneTermsOpen=false
        paintTerms()
      }
      mission();controls();refresh();syncReadings()
      if(workspace.casesOpen)revealFirstRow(previousTop)
      else if(workspace.phone)applyView()
      if(observe)revealCard(workspace.sel)
      $('mission').scrollTop=0
      if(!observe||focus)$(observe?'selection':'dock').querySelector('[data-do="'+cmd+'"]').focus({preventScroll:true})
      break}
    case 'case-detail':caseDetail(labels);break
    case 'case-replay':toggleReplay(el);break
    case 'sample':{
      switchCase(i)
      $('case-panel').querySelector('button[tabindex="0"]')?.focus({preventScroll:true})
      break
    }
    case 'task':
      if(lessons[session.at].tasks[i]&&taskStatus(data,lessons[session.at],i,true)!=='locked')workspace.map.task(i)
      break
    case 'nextTask':if(canAdvance())workspace.map.task(session.taskIndex+1);break
    case 'unlock':if(data.developer)manageProgress();break
    case 'apply-progress':if(data.developer)confirmProgress();break
    case 'emblem':break
    case 'profiles':manageProfiles();break
    case 'retired':downloadJSON(JSON.stringify(retiredBoards(data),null,2)+'\n','QED-旧题方案.json');break
    case 'newProfile':editProfile();break
    case 'renameProfile':editProfile(i);break
    case 'switchProfile':updateProfile('switch',i);break
    case 'saveProfile':updateProfile('rename',i,topDialog().querySelector('input').value);break
    case 'createProfile':updateProfile('create',null,topDialog().querySelector('input').value);break
    case 'deleteProfile':{
      const entry=archive.profiles.find(p=>p.id===i)
      if(entry&&i!==profileId)dialog('删除档案？','<p>「'+esc(entry.name)+'」的进度和全部拼装方案将永久删除，无法恢复。</p><p class="form-error" role="alert"></p>'+
        actionBar(textBtn('close','取消','close'),textBtn('removeProfile:'+i,'确认删除','delete','btn danger')),'bottom-sheet')
      break}
    case 'removeProfile':updateProfile('delete',i);break
    case 'settings':settings();break
    case 'preface':preface();break
    case 'dependencies':showDependencies();break
    case 'guide':introduction();break
    case 'about':showAbout();break
    case 'changelog':showChangelog();break
    case 'restoreSound':restoreAudio();break
    case 'sound':toggleAudio();break
    case 'difficulty':
      if(k===data.difficulty||!['normal','hard'].includes(k))break
      data.difficulty=k
      toast('')
      save()
      render(true)
      all('.difficulty button').forEach(b=>b.setAttribute('aria-pressed',b===el))
      break
    case 'theme':data.theme=k;applyTheme(k);save();all('[data-do^="theme:"]').forEach(b=>b.setAttribute('aria-pressed',b===el));renderBoard();break
    case 'book':book();break
    case 'hint':hint();break
    case 'more':close();session.tipCount++;hint();break
    case 'terms':
      workspace.phoneTermsOpen=!workspace.phoneTermsOpen
      workspace.termFocus=''
      paintTerms()
      el.setAttribute('aria-pressed',workspace.phoneTermsOpen)
      el.setAttribute('aria-expanded',workspace.phoneTermsOpen)
      break
    case 'highlightTerm':{
      const r=terms.rows[i],key=JSON.stringify([r.term,r.type])
      workspace.termFocus=workspace.termFocus===key?'':key
      const port=r.ports.values().next().value
      if(workspace.termFocus&&port)locateNode(port.split('.')[0])
      highlightTerms()
      break
    }
    case 'tray':
      workspace.trayOpen=!workspace.trayOpen
      $('shelf').classList.toggle('open',workspace.trayOpen);controls()
      break
    case 'fold':
      workspace.closed=workspace.casesOpen?false:!workspace.closed
      workspace.phoneCasesOpen=false
      mission();controls();applyView()
      syncReadings();refresh()
      break
    case 'copy':copyText();break
    case 'find-input':case 'proof-step':{
      const node=$('node-'+k)
      if(!node||!el.closest('dialog.success,dialog.dependencies,dialog.part-detail'))return
      closeAll()
      if(workspace.map.browsing)workspace.map.hide()
      workspace.port=workspace.moveTarget=null
      workspace.sel=k
      locateNode(k,true)
      node.focus({preventScroll:true})
      break
    }
    case 'summary':summary();break
    case 'other-solution':otherSolution();break
    case 'submit':submit();break
    case 'confirm-restart':
      dialog('恢复开局？','<p>当前方案的元件、位置和连线将恢复到本关的初始状态。恢复后可以撤销。</p>'+
        actionBar(textBtn('close','取消','close'),primary('restart','恢复开局','reset')))
      break
    case 'restart':close();workspace.watched.clear();edit(starter(session.lesson),true);break
    case 'undo':history(true);break
    case 'redo':history(false);break
    case 'arrange':arrange();break
    case 'add':pickPart(k);break
    case 'notebook':notebook();break
    case 'source':showSource(k);break
    case 'source-cite':{
      const row=el.closest('.origin-index')?.querySelectorAll(':scope > ol > li')[i]
      row?.focus({preventScroll:true})
      row?.scrollIntoView({block:'start'})
      break
    }
    case 'sources':showInputs();break
    case 'source-level':{
      const [index,id]=k.split('/'),level=lessons[index]
      const task=level?.tasks.findIndex(t=>t.taskId===id)
      if(!level||task<0)return
      if(unlocked(+index))session.sourceTrail.push({level:session.at,task:session.taskIndex})
      go(+index,false,taskStatus(data,level,task,true)==='locked'?level.tasks.findIndex(t=>!solved(data,level,t)):task)
      break
    }
    case 'return-source':{
      const back=session.sourceTrail.at(-1)
      if(back)go(back.level,false,back.task)
      break
    }
    case 'use-part':if(canPlace(k)){closeAll();add(k)}break
    case 'reuse':{
      const e=topDialog()?.proofEntries?.[i]
      if(!e)return
      const {next,reason,focus}=insertSketch(session.board,session.lesson,e,session.at)
      if(reason||unavailable(next))return toast(reason||'本关未解锁相应元件')
      closeAll();edit(next,false,focus);locateNode(focus,true);cue('place')
      toast('已放入 '+e.shape.nodes.length+' 个元件，原题的输入和目标已断开。')
      break
    }
    case 'parts':if(el.closest('.picker'))close();catalog();break
    case 'view-mode':{const d=el.closest('.picker');drawCatalog(d,!d.classList.contains('compact'));break}
    case 'hide-part':{
      const d=el.closest('.picker')
      if(d.classList.contains('tray-browser'))d.close()
      else{
        d.querySelector('.part-sheet').hidden=true
        d.currentKind=null
        drawCatalog(d,d.classList.contains('compact'))
      }
      break
    }
    case 'place-part':if(canPlace(k)){el.closest('.picker').close();pickPart(k)}break
    case 'browse':browsePart(el,k);break
    case 'inspect':workspace.moveTarget=null;refresh();detail();break
    case 'positions':choosePositions();break
    case 'move':
      workspace.moveTarget=workspace.moveTarget?null:workspace.sel
      refresh()
      $('announcement').textContent=workspace.moveTarget?'点击画布放置元件':'已退出移动模式'
      if(el.matches(':focus-visible'))$('selection').querySelector('[data-do=move]').focus()
      break
    case 'remove':remove(workspace.sel);break
    case 'ports':{
      const ports=all('.port',$('ports')).map(e=>e.dataset.port)
      const list=matchingPorts(session.board,session.task,workspace.port,ports,hardMode())
      if(!list.length){dialog('选择另一端','<p>当前没有可连接的端口。</p>');break}
      dialog('选择另一端','<div class="stack">'+list.map(key=>{
        const e=$('port-'+key)
        const name=e.getAttribute('aria-label')
        const items=e.dataset.label.split(' 或 ')
        const label=items.length>1?alternatives(items.map(text=>slotFormula(text))):slotFormula(items[0])
        return btn('join:'+e.dataset.port,name,'wire','btn','','<span>'+label+'</span>')
      }).join('')+'</div>');break}
    case 'join':close();pick(k);break
    case 'slots':slots(el);break
    case 'slot':
      if(i!==session.group.index){session.group.index=i;delete session.group.returnIndex;go(session.at,true)}
      $('tools').querySelector('.slots-toggle').focus({preventScroll:true})
      break
    case 'duplicate':case 'rename':naming(cmd==='duplicate');break
    case 'savecopy':case 'savename':{
      const name=$('name').value.trim()
      if(!name||session.group.saves.some((s,i)=>s.name===name&&(cmd==='savecopy'||i!==session.group.index)))return topDialog().querySelector('.form-error').textContent='请填写未使用的名称。'
      if(cmd==='savecopy')addSlot(name,structuredClone(session.board))
      else{
        const submitted=savedSubmission(data,lessons[session.at],session.lesson)
        if(submitted?.name===slot().name&&sameCircuit(submitted.board,session.board))submitted.name=name
        slot().name=name;save();closeAll();tools()
      }
      break}
    case 'export':case 'import':transfer(cmd==='export');break
    case 'lean-report':showVerification(true);break
    case 'reference-check':if(!hardMode())showVerification();break
    case 'curriculum':showCurriculum();break
    case 'config':exportConfig();break
    case 'get-proof':
      if(data.developer)downloadJSON(JSON.stringify(proofPackage(lessons,session.lesson,session.board),null,2)+'\n',session.lesson.id+'-'+session.lesson.taskId+'.proof.json')
      break
    case 'get-config':if(data.developer)downloadJSON(JSON.stringify(lessons[session.at].config,null,2)+'\n',session.lesson.id+'.json');break
    case 'download':downloadJSON($('transfer').value,'QED-'+number(session.at)+'.json');break
    case 'load':{
      try{
        if($('transfer').value.length>80000)throw Error()
        const obj=JSON.parse($('transfer').value)
        obj.board=migrateCircuit(obj.board,session.lesson)
        const same=obj.level===session.lesson.id&&(obj.taskId??'1')===session.lesson.taskId
        const moved=session.lesson.config.formerLevel&&obj.level===session.lesson.config.formerLevel&&(obj.taskId??'1')==='1'
        if(obj.version!==1||!(same||moved)||!validate(obj.board,session.lesson))throw Error()
        if(unavailable(obj.board)){topDialog().querySelector('.form-error').textContent='方案含有尚未解锁的元件。';return}
        const {nodes,links,pos,uid}=obj.board
        addSlot('导入方案 '+(session.group.saves.length+1),{nodes:nodes.map(({id,kind,positions})=>positions?{id,kind,positions}:{id,kind}),links,pos,uid})
      }catch{topDialog().querySelector('.form-error').textContent='文件无效。请使用本关导出的完整电路文本。'}
      break}
  }
}

export {action}
