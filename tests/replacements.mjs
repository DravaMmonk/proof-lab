import assert from 'node:assert/strict'
import {lessons} from './helpers/course.mjs'
import {assess,checkGraph} from '../dist/core/proof.js'
import {portState,matchingPorts} from '../dist/board/port-state.js'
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

// Both substitutions are wired before the player chooses any occurrences.
for(const id of ['s2-2-addEq','s2-2-mulEq','s2-2-frame']){
  const {config,cases:[goal]}=lessons.find(l=>l.id===id).tasks[0]
  const chain=structuredClone(config.referenceAnswer)
  const expected=assess(chain,goal)
  const first=chain.nodes.find(n=>n.positions)
  delete first.positions
  for(const nodes of [chain.nodes,chain.nodes.toReversed()]){
    const graph={...chain,nodes},report=assess(graph,goal)
    assert(report.pass,id)
    assert.equal(report.results[0].term,expected.results[0].term)
    assert.equal(checkGraph(report.ir).results[0].term,expected.results[0].term)
    assert.equal(portState(graph,goal,report).invalid.size,0)
    assert.equal(report.values[first.id].sites.selected,undefined)
    const lines=r=>replacementRows(r,first.id,true,notation(goal,r).full)
    assert.deepEqual(lines(report),lines(expected))
  }
  const links={...chain.links}
  delete links['p0.1']
  assert.deepEqual(matchingPorts({...chain,links},goal,'p0.1',[first.id]),[first.id])
  const reversed={...goal,goals:[goal.goals[0].split(' = ').reverse().join(' = ')]}
  assert(assess(chain,reversed).pass)
  assert(!assess(chain,{...goal,goals:['a = a']}).pass)
  for(const positions of [[0],[0,1]]){
    first.positions=positions
    assert(!assess(chain,goal).pass)
  }
}

const sites=replacementSites({count:4,from:'a',to:'b',template:'R §0§ §1§ ∧ R §2§ §3§'},x=>x)
const pages=[1n,8n,15n].map(start=>replacementPage(sites,start))
assert.deepEqual(pages.map(p=>p.more),[true,true,false])
assert.equal(new Set(pages.flatMap(p=>p.rows.map(row=>row.map(x=>x.text).join('')))).size,15)
