import {session} from '../course/session.js'

// Transient workbench state is never serialized into a player profile.
export const workspace={
  phone:undefined,phoneCasesOpen:false,closed:false,moveTarget:null,trayOpen:false,trayPosition:null,
  camera:{x:0,y:0,z:1},size:null,gesture:null,needsRestore:false,ignoreClick:0,map:null,
  get casesOpen(){return !!session.lesson?.hasCases&&(!this.phone||this.phoneCasesOpen)},
  // A case and a card share a single selection. The active input stays in session.caseIndex.
  get selectedCase(){return this.sel==='case'},
  get selectedPart(){return this.sel?.startsWith('p')?this.sel:null},
  watched:new Map(),sel:null,port:null,wiring:null,phoneTermsOpen:false,termFocus:''
}

// Reuse free letters without renumbering the remaining cards. Terminals
// and local inputs can push the total past two full alphabets.
export function toggleWatch(id,watched=workspace.watched){
  if(watched.delete(id))return null
  const used=new Set(watched.values())
  for(let i=0;;i++){
    let name=''
    for(let n=i+1;n;n=Math.floor((n-1)/26))name=String.fromCharCode(65+(n-1)%26)+name
    if(!used.has(name)){
      watched.set(id,name)
      return name
    }
  }
}
