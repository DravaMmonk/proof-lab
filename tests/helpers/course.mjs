import {readFileSync} from 'node:fs'
import {course} from '../../dist/course/lessons.js'

const read=file=>JSON.parse(readFileSync(new URL('../../dist/levels/'+file,import.meta.url)))
export const {lessons,chapters}=course(read('index.json').map(read))
export const atNumber=n=>lessons.find(l=>l.number===n)
export const targetCase=n=>atNumber(n).cases[0]
export const reference=n=>atNumber(n).tasks[0].config.referenceAnswer
export const puzzle=(kinds,links={})=>({
  nodes:kinds.map((kind,i)=>({id:'p'+i,kind})),uid:kinds.length,links,pos:{}
})
export const current=lessons[7]
export const player=()=>({
  developer:true,open:false,done:[],grants:[],
  sets:{[current.id]:{index:0,saves:[{name:'方案 1',board:structuredClone(current.start)}]}}
})
