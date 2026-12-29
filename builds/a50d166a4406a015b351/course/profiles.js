// Browser preferences are shared. Everything else belongs to one playthrough.
// The workshop course has its own journal. Never import or erase an older run.
export const archiveKey='qed.profiles.v2'
export function splitState({theme='cartoon',wiresFront=true,developer=false,...play}={}){
  delete play.mathFont // Retired preference in single-player saves.
  return {preferences:{theme,wiresFront,developer},play}
}
export function readArchive(storage){
  const raw=storage.getItem(archiveKey)
  if(raw){
    const archive=JSON.parse(raw)
    delete archive.preferences.mathFont
    return archive
  }
  const {preferences,play}=splitState()
  return {active:1,serial:1,preferences,profiles:[{id:1,name:'档案 1',play}]}
}
export function loadPlayer(archive,id=archive.active){
  const entry=archive.profiles.find(p=>p.id===id)
  if(!entry)throw Error('该档案已被删除，请刷新页面。')
  return {difficulty:'normal',at:'',done:[],sets:{},grants:[],open:false,...structuredClone(archive.preferences.developer?entry.sandbox||{}:entry.play),...archive.preferences}
}
export function changeProfile(archive,action,id,name){
  const entry=archive.profiles.find(p=>p.id===id)
  if(action!=='create'&&!entry)throw Error('未找到档案。')
  if(action==='create'||action==='rename'){
    name=name.trim()
    if(!name||name.length>20||archive.profiles.some(p=>(action==='create'||p!==entry)&&p.name===name))
      throw Error('请填写未使用的档案名称，最多 20 个字符。')
  }
  if(action==='create'){
    archive.active=++archive.serial
    archive.profiles.push({id:archive.active,name,play:{}})
  }else if(action==='rename')entry.name=name
  else if(action==='switch')archive.active=id
  else if(action==='delete'){
    if(id===archive.active)throw Error('请先切换到其他档案。')
    archive.profiles=archive.profiles.filter(p=>p!==entry)
  }else throw Error('无效的档案操作。')
}
export function writePlayer(storage,id,state,operation){
  // Re-read other profiles so a tab open on another playthrough cannot overwrite them.
  const archive=readArchive(storage)
  const entry=archive.profiles.find(p=>p.id===id)
  if(!entry)throw Error('该档案已被删除，请刷新页面。')
  const {preferences,play}=splitState(state)
  entry[preferences.developer?'sandbox':'play']=play
  archive.preferences=preferences
  if(operation?.[0]==='developer')preferences.developer=operation[1]
  else if(operation)changeProfile(archive,...operation)
  storage.setItem(archiveKey,JSON.stringify(archive))
  return archive
}
