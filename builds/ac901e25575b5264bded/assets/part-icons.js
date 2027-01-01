import {ops} from '../core/workshop/operators.js'
// The first path identifies the operation, the second highlights its operand or direction.
const fn='M2 20q3 1 4-4l2-9q1-5 5-4M3 10h8'
const exists='M3 4h10v8H3M13 12v2M3 20h7'
const equal='M6 15h12M6 20h12'
const plus='M7 7h10M12 2v10'
const minusOne='M3 12h9M16 8l4-3v14'
const dot=(x,y,r=2.5)=>'M'+(x-r)+' '+y+'a'+r+' '+r+' 0 1 0 '+2*r+' 0a'+r+' '+r+' 0 1 0 -'+2*r+' 0'
const fork='M5 8v3h14V8M12 11v3'
const branches=dot(5,5)+dot(19,5)
const steps='M3 20h6v-6h6V8h6'
const marks={
  localLaw:['M4 3h12l4 4v14H4zM15 3v5h5','M8 12h8M8 16h6'],
  earnedLaw:['M4 3h12l4 4v14H4zM15 3v5h5','M8 14l3 3 5-6'],
  identity:['M3 12h18l-5-5m5 5-5 5',dot(5,12,2)],
  constant:['M3 5l8 7-8 7M11 12h7',dot(19,12,3)],
  compose:[fn,dot(16,12,4)+'M19 15l3 3'],
  flip:['M3 4l13 8-13 8z',dot(19,12,3)],
  boolAnd:[branches+fork,'M6 20l6-6 6 6'],
  boolOr:[branches+fork,'M6 15l6 6 6-6'],
  flipTwice:['M3 9a9 9 0 0 1 17-1l-5-1m6 8a9 9 0 0 1-17 1l5 1','M8 11h8M8 14h8'],
  iterate:[fn,'M14 10a6 6 0 1 1-3 6M14 6v5h5'],
  one:['M8 8l5-4v16M7 20h12'],
  addNat:['M4 12h16','M12 4v16'],
  mulNat:['M5 5l14 14','M19 5L5 19'],
  powNat:['M3 11h9v9H3z','M15 6l3-3 3 3M18 3v9'],
  addComm:['M3 5h18l-4-3M21 19H3l4 3','M8 12h8M12 8v8'],
  probe:[dot(10,10,7)+'M15 15l6 6','M6.8 10l2.3 2.4 4.5-5'],
  bind:['M5 4q4-1 6 4l5 10q1 2 4 2M4 20l7-12'],
  app:[fn,'M15 8q-5 6 0 12M20 8q5 6 0 12M17.5 14v.1'],
  pair:[branches+fork,'M7 21l5-7 5 7'],
  split:['M3 10l5-7 5 7M3 19h5l5-7h3M8 10l5 2',dot(19,12,3)],
  left:['M5 11l7-8 7 8','M20 17H4l4-4m-4 4 4 4'],
  right:['M5 11l7-8 7 8','M4 17h16l-4-4m4 4-4 4'],
  andSwap:['M7 9l5-6 5 6','M3 14h18l-3-3M21 18H3l3 3'],
  inl:['M5 11l7 10 7-10'+dot(5,5),'M16 5h6M19 2v6'],
  inr:['M5 11l7 10 7-10'+dot(19,5),'M2 5h6M5 2v6'],
  either:['M5 3l7 8 7-8M3 9v3l9 6 9-6V9',dot(12,19)],
  absurd:['M12 3v12M6 15h12','M3 7l2 2M21 7l-2 2M12 19v2M4 20l2-2M20 20l-2-2'],
  contra:['M3 6h17l-4-4M21 18H4l4 4','M8 11h8v3'],
  em:['M3 7l9 14 9-14','M9 3h7v5'],
  dne:['M3 6h8v5M13 6h8v5','M6 16h13l-4-4m4 4-4 4'],
  witness:[exists,'M12 17l4 4 6-9'],
  unpack:['M3 4h10v4M3 12h5M3 20h10v-4','M11 12h11l-4-4m4 4-4 4'],
  refl:[dot(12,12,9),'M8 10h8M8 14h8'],
  symm:['M3 7h18l-4-4M21 17H3l4 4','M9 10h6M9 14h6'],
  trans:['M10 7l3-3a5 5 0 0 1 7 7l-3 3M14 17l-3 3a5 5 0 0 1-7-7l3-3','M8 16l8-8'],
  subst:['M4 4h11v12H4zM7 8h5M7 12h5','M9 20h7q4 0 4-4v-6l-3 3m3-3 2 3'],
  congr:[fn,'M13 12h9M13 17h9'],
  addEq:[equal,plus],
  mulEq:[equal,'M8 3l8 8M16 3l-8 8'],
  succ:[minusOne,'M7.5 7.5v9'],
  ofNatI:['M3 20V9l7 11V9','M17 19V3m-5 5 5-5 5 5'],
  predNat:[minusOne],
  leChain:['M10 4L3 9l7 5M3 18h7','M21 4l-7 5 7 5M14 18h7'],
  leAnti:[equal,'M9 3L3 7l6 4M15 3l6 4-6 4'],
  choose:['M12 3v6l-7 6m7-6 7 6','M2 19l2 2 4-5M16 17l5 5m-5 0 5-5'],
  recur:['M20 10a8 8 0 1 0-2 8M20 4v6h-6','M10 11l2-2v7'],
  induction:[steps,'M3 12l9-9H6m6 0v6'],
  truthIntro:['M3 5h15M10 5v14','M14 15l3 3 5-6'],
  timesCommI:['M8 7h8l-8 10h8','M3 3h18l-3-2M21 21H3l3 2'],
  timesCommQ:['M17 12a5 5 0 1 1-10 0 5 5 0 1 1 10 0M14 14l4 4','M3 3h18l-3-2M21 21H3l3 2'],
  unitRightQ:['M3 7l8 8M3 15l8-8M15 8l3-3v11m-3 0h6','M3 21h18'],
  iffChain:['M3 7h18M7 3L3 7l4 4M17 3l4 4-4 4','M3 17h18M7 13l-4 4 4 4M17 13l4 4-4 4'],
  pIff:['M3 10h18M8 5l-5 5 5 5M16 5l5 5-5 5','M4 21h16'],
  strong:[steps,'M2 12l5-4 5 4M2 6l5-4 5 4']
}

export function partArt([,tone,key]){
  const s=ops[key]
  if(s&&!marks[key])return '<svg aria-hidden="true" class="part-art" data-tone="'+tone+'" viewBox="0 0 24 24">'+
    '<path d="M4 21h16" stroke="currentColor" stroke-width="2" stroke-linecap="round" class="part-accent"/>'+
    '<text x="12" y="16" fill="currentColor" font-size="'+([...s.mark].length===1?17:[...s.mark].length===2?13:10)+'" text-anchor="middle" font-family="serif" font-weight="bold">'+s.mark.replaceAll('&','&amp;').replaceAll('<','&lt;')+'</text></svg>'
  const [main,accent]=marks[key]
  return '<svg aria-hidden="true" class="part-art" data-tone="'+tone+'" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">'+
    '<path d="'+main+'"/>'+(accent?'<path class="part-accent" d="'+accent+'"/>':'')+'</svg>'
}
