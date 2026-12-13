// node export-proofs.mjs > references.json
import {readFileSync} from 'node:fs'
import {course} from './dist/lessons.js'
import {proofPackage} from './dist/proof-package.js'
const read=name=>JSON.parse(readFileSync(new URL('./dist/levels/'+name,import.meta.url)))
const {lessons}=course(read('index.json').map(read))
const tasks=lessons.flatMap(l=>l.tasks.map(t=>proofPackage(lessons,t,t.config.referenceAnswer)))
for(const t of tasks){
  if(!t.policy.boardValid||t.cases.some(c=>!c.exercisePassed))throw Error(t.level+'/'+t.task)
}
console.log(JSON.stringify(tasks))
