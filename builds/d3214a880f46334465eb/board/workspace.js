// Transient workbench state is never serialized into a player profile.
export const workspace={
  phone:undefined,closed:false,moveTarget:null,trayOpen:false,trayPosition:null,
  camera:{x:0,y:0,z:1},minZoom:1,size:null,gesture:null,ignoreClick:0,
  sel:null,port:null,invalidInputs:new Set(),phoneTermsOpen:false,termFocus:''
}
