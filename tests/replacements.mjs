import assert from 'node:assert/strict'
import {lessons} from './helpers/course.mjs'
import {assess} from '../dist/core/proof.js'
import {notation} from '../dist/board/notation.js'
import {replacementRows,replacementPage,replacementSites} from '../dist/board/replacements.js'

const task=lessons.find(l=>l.id==='s2-1-step').tasks[1]
const board=structuredClone(task.config.referenceAnswer),example=task.cases[0]
function rows(){
  const r=assess(board,example)
  return replacementRows(r,'p0',!!board.links['t0.0'],notation(example,r).full)
    .map(row=>row.map(({text,changed})=>changed?'_'+text+'_':text).join(''))
}
const target='S(b) = S(_a_)'
assert.deepEqual(rows(),[target])
delete board.nodes[0].positions
assert.deepEqual(rows(),[target])
assert(assess(board,example).pass)
delete board.links['t0.0']
assert.deepEqual(rows(),['S(_a_) = S(b)',target,'S(_a_) = S(_a_)'])
board.nodes[0].positions=[0,1]
assert.deepEqual(rows(),['S(_a_) = S(_a_)'])

const sites=replacementSites({count:4,from:'a',to:'b',template:'R §0§ §1§ ∧ R §2§ §3§'},x=>x)
const pages=[1n,8n,15n].map(start=>replacementPage(sites,start))
assert.deepEqual(pages.map(p=>p.more),[true,true,false])
assert.equal(new Set(pages.flatMap(p=>p.rows.map(row=>row.map(x=>x.text).join('')))).size,15)
