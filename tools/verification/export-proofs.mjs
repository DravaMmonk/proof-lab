// node tools/verification/export-proofs.mjs > references.json
import {readFileSync} from 'node:fs'
import {course} from '../../dist/course/lessons.js'
import {proofPackage} from '../../dist/core/proof-package.js'
const read=name=>JSON.parse(readFileSync(new URL('../../dist/levels/'+name,import.meta.url)))
const {lessons}=course(read('index.json').map(read))
const tasks=lessons.flatMap(l=>l.tasks.map(t=>proofPackage(lessons,t,t.config.referenceAnswer)))
for(const t of tasks){
  if(!t.policy.boardValid||t.cases.some(c=>!c.exercisePassed))throw Error(t.level+'/'+t.task)
}
console.log(JSON.stringify(tasks))
