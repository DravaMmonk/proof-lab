// Line icons and the illustrated term pieces.
const paths={
 terms:"M3 5h4m-4 7h4m-4 7h4M13 5h8m-8 7h6m-6 7h8M10 4v.1m0 1.9v.1m0 4.9v.1m0 1.9v.1m0 4.9v.1m0 1.9v.1",
 arrange:'M4 3h5v5H4zM15 3h5v5h-5zM6.5 8v4h11V8M12 12v4M9 16h6v5H9z',
 replace:'M3 7h17l-4-4m5 14H4l4 4M4 12h5m6 0h5',
 grid:'M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z',
 move:'M3 12h18M12 3v18M6 9l-3 3 3 3m12-6 3 3-3 3M9 6l3-3 3 3M9 18l3 3 3-3',
 map:'M3 5l6-2 6 2 6-2v16l-6 2-6-2-6 2z M9 3v16m6-14v16',
 taskNext:'M9 5l7 7-7 7',
 down:'M6 9l6 6 6-6',up:'M6 15l6-6 6 6',check:'M4 12l5 5L20 6',close:'M6 6l12 12M18 6L6 18',
 book:'M12 6Q7 3 2 5v14q5-2 10 1 5-3 10-1V5q-5-2-10 1v14',
 guide:'M21.5 12a9.5 9.5 0 1 1-19 0 9.5 9.5 0 0 1 19 0zM9 9a3 3 0 1 1 4.2 2.75Q12 12.3 12 14m0 3h.01',
 sound:'M3 9h4l5-4v14l-5-4H3z M16 8q4 4 0 8M19 5q7 7 0 14',
 mute:'M3 9h4l5-4v14l-5-4H3zM17 9l5 6m0-6-5 6',
 gear:'M10 2h4l.7 2.4 2.2 1.3 2.4-.6 2 3.5-1.7 1.8v3.2l1.7 1.8-2 3.5-2.4-.6-2.2 1.3L14 22h-4l-.7-2.4-2.2-1.3-2.4.6-2-3.5 1.7-1.8v-3.2L2.7 8.6l2-3.5 2.4.6 2.2-1.3z M15.5 12a3.5 3.5 0 1 1-7 0 3.5 3.5 0 1 1 7 0',
 hint:'M8.5 15.5C8.5 13 5 12.7 5 8.5a7 7 0 1 1 14 0c0 4.2-3.5 4.5-3.5 7z M9 19h6m-5 3h4',
 search:'M17 10a7 7 0 1 1-14 0 7 7 0 1 1 14 0zM15 15l6 6',
 scroll:'M6 3h12a3 3 0 0 1 3 3v2h-4M17 6a3 3 0 0 1 3-3M17 6v12a3 3 0 0 1-3 3H5a3 3 0 0 1-3-3v-2h9v2a3 3 0 0 0 3 3M5 16V6a3 3 0 0 1 3-3M9 8h4m-4 4h4',
 slots:'M2 7l10-5 10 5-10 5zM2 12l10 5 10-5M2 17l10 5 10-5',
 undo:'M9 5L3 11l6 6M3 11h12a6 6 0 0 1 6 6v2',redo:'M15 5l6 6-6 6m6-6H9a6 6 0 0 0-6 6v2',
 delete:'M3 6h18M9 6V3h6v3m4 0-1 14a1 1 0 0 1-1 1H7a1 1 0 0 1-1-1L5 6m5 4v7m4-7v7',
 reset:'M3 10a9 9 0 1 1 1 7M3 4v6h6',
 fit:'M8 4H4v4m12-4h4v4M4 16v4h4m8 0h4v-4',minus:'M5 12h14',plus:'M5 12h14M12 5v14',
 flag:'M5 21V4c5-4 9 4 15 0v10c-6 4-10-4-15 0',
 wave:'M2 12h4l3-8 5 16 3-8h5',
 monitor:'M3 4h18v13H3zM8 21h8m-4-4v4M6 11h2l2-4 3 7 2-4h3',
 code:'M7 7l-5 5 5 5m10-10 5 5-5 5M14 4l-4 16',
 copy:'M9 9h12v12H9zM15 6V3H3v12h3',
 edit:'M3 21l4.5-1L21 6.5 17.5 3 4 16.5zM14.5 6l3.5 3.5',
 lock:'M5 10h14v11H5z M8 10V7a4 4 0 0 1 8 0v3m-4 5v2',
 pointer:'M5 3l14 9-7 1-3 7zM13 14l5 6',
 mouse:'M5 10V9a7 7 0 0 1 14 0v6a7 7 0 0 1-14 0zM5 10h14m-7 0V2',
 tray:'M2 14l4-9h12l4 9v6H2zM2 14h6l1 3h6l1-3h6',
 pin:'M9 3h9l-2 8 3 4H5l3-4zM12 15v7',info:'M21.5 12a9.5 9.5 0 1 1-19 0 9.5 9.5 0 0 1 19 0zM12 11v5m0-9v.3',
 detach:'M2 12h3m0-4h3a4 4 0 0 1 0 8H5zM18 8v8h2a2 2 0 0 0 2-2v-4a2 2 0 0 0-2-2zM18 10h-3m3 4h-3M10 3l2 2m3 0 2-2',
 wire:'M3 7a2 2 0 1 0 4 0 2 2 0 1 0-4 0M17 17a2 2 0 1 0 4 0 2 2 0 1 0-4 0M7 7c8 0 2 10 10 10',
 save:'M4 3h13l4 4v14H3V3zM8 3v6h8V3M7 21v-8h10v8',
 wireFront:'M6 8V5h12v3M6 16v3h12v-3M2 12h20',
 wireBack:'M6 5h12v14H6zM2 12h4m12 0h4',
 eye:'M2 12q10-16 20 0-10 16-20 0M15 12a3 3 0 1 1-6 0 3 3 0 1 1 6 0',
 hidden:'M3 3l18 18M8 5q7-3 14 7l-3 4m-4 3q-7 2-13-7l3-4',
 fast:'M3 5v14l9-7zM13 5v14l9-7z',file:'M5 3h9l5 5v13H5z M14 3v6h5m-10 4h6m-6 4h6',
}
export function icon(id,n=20,fill='none'){
  return '<svg aria-hidden="true" width="'+n+'" height="'+n+'" viewBox="0 0 24 24" fill="'+fill+'" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="'+paths[id]+'"/></svg>'
}
const art={
 num:'<path fill="#f4a443" d="M5 14 25 4l19 10v23L25 47 5 37z"/><path fill="#ffdb77" d="M5 14 25 4l19 10-19 10z"/><path fill="#ffbf4c" d="M5 14l20 10v23L5 37z"/><path d="M10 20v13l10 5" stroke="#ffea99"/><g fill="#26424d" stroke="none"><ellipse cx="19" cy="13" rx="3.1" ry="1.9"/><ellipse cx="29" cy="15" rx="3.1" ry="1.9"/><circle cx="15.5" cy="30" r="3.3"/><ellipse cx="31" cy="26" rx="2.1" ry="2.8"/><ellipse cx="38" cy="32" rx="2.1" ry="2.8"/></g>',
 bool:'<rect x="3" y="13" width="44" height="27" rx="13.5" fill="#2c9c8a"/><rect x="3" y="10" width="44" height="26" rx="13" fill="#75deae"/><path d="M8 22q1-7 9-7" stroke="#ceffcf"/><circle cx="33" cy="23" r="9.2" fill="#fffbe7"/><path d="m28.8 23 3.2 3.4 5.2-6.1" fill="none" stroke-width="2.7"/>',
 off:'<rect x="3" y="13" width="44" height="27" rx="13.5" fill="#d07264"/><rect x="3" y="10" width="44" height="26" rx="13" fill="#ffaca2"/><circle cx="17" cy="23" r="9" fill="#fffbe7"/><path d="M14 20l6 6m-6 0 6-6"/>',
 type:'<path fill="#a28adb" d="m4 31 22-10 20 9v5L24 46 4 36Z"/><path fill="#d2bcf5" d="m4 31 22-10 20 9-22 11z"/><path fill="#8d73c9" d="m4 21 22-10 20 9v5L24 36 4 26Z"/><path fill="#c6a7f0" d="m4 21 22-10 20 9-22 11z"/><path fill="#9877d5" d="M4 13 26 3l20 9v5L24 28 4 18Z"/><path fill="#ddc4ff" d="M4 13 26 3l20 9-22 11z"/><path stroke="white" d="m13 13 12-6"/>',
 prop:'<path fill="#ffd572" d="m8 5 29 2-1 38-29-3z"/><path fill="#fffbea" d="m13 4 30 4-4 36-30-3z"/><path d="M19 14h16m-17 6h12m-10 9 5 5 9-9" fill="none"/>',
 proof:'<path fill="#8bc9fb" d="m6 10 19-7 19 7v15q-2 14-19 21Q8 39 6 25z"/><path d="m15 23 7 7 13-14" fill="none" stroke-width="4"/>',
}
export function picture(key){
  return '<svg aria-hidden="true" class="picture" viewBox="0 0 50 50" fill="none" stroke="#233f4d" stroke-width="2.3" stroke-linecap="round" stroke-linejoin="round">'+art[key]+'</svg>'
}
export function termArt(term,type){
  const key=term==='true'?'bool':term==='false'?'off':type.startsWith('Type')?'type':type==='Prop'?'prop':type==='Nat'?'num':'proof'
  return picture(key)
}
const marks={
  addLeft:'M12 3h8v7h-8zM16 10v6H6v3m10-3h10v6m-4 0h8v7h-8zM2 26h8m-4-4v8',
  addRight:'M12 3h8v7h-8zM16 10v6H6v6m10-6h10v3M2 22h8v7H2zM22 26h8m-4-4v8',
  split:'M11 3h10v8H11zM16 11v5H6v6m10-6h10v6M2 25a4 4 0 1 0 8 0 4 4 0 1 0-8 0m20 0a4 4 0 1 0 8 0 4 4 0 1 0-8 0',subst:'M3 6h16v15H3zM7 11h8m-8 5h8M12 26h16V12m-6 6 6-6 2 7',congr:'M3 8h26M3 24h26M8 4v9m-4-4 4 4 4-4m12-5v9m-4-4 4 4 4-4M12 17h8m-8 4h8',apply:'M3 7h8l7 9-7 9H3l7-9zM17 7l7 9-7 9M28 16a3 3 0 1 1-6 0 3 3 0 1 1 6 0',lambda:'M9 6c5-1 5 3 9 12s4 9 7 8M7 26l8-14',join:'M6 9v8h20V9M16 17v8M2 7a4 4 0 1 1 8 0 4 4 0 1 1-8 0m20 0a4 4 0 1 1 8 0 4 4 0 1 1-8 0M10 21h12v8H10z',left:'M13 6h8v8h-8zM17 14v4H7v8m10-8h9v6M3 23h8v7H3z',right:'M11 6h8v8h-8zM15 14v4h10v8m-10-8H6v6m15-1h8v7h-8z',eq:'M4 16a12 12 0 1 1 24 0 12 12 0 1 1-24 0M10 13h12m-12 6h12',swap:'M4 10h24l-5-5M28 22H4l5 5',chain:'M17 10q9-10 12 0l-7 9q-7 4-9-2m2 5q-9 10-12 0l7-9q7-4 9 2',exists:'M8 5h16v22H8m3-11h12'}
export const partArt=def=>'<svg aria-hidden="true" class="part-art" data-tone="'+def[1]+'" viewBox="0 0 32 32" fill="#fff9e9" stroke="#233f4d" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"><path d="'+marks[def[2]]+'"/></svg>'
