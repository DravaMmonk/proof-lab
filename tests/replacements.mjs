import assert from 'node:assert/strict'
import {lessons,puzzle} from './helpers/course.mjs'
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

// Transitivity constrains the shape of the result before the goal is wired.
{
  const {config,cases:[goal]}=lessons.find(l=>l.id==='s2-2-pow').tasks[1]
  const open=structuredClone(config.referenceAnswer)
  delete open.links['t0.0']
  const intermediate='a ^ (b + 1 + 1) = a ^ b * a * a'
  for(const nodes of [open.nodes,open.nodes.toReversed()]){
    const graph={...open,nodes},r=assess(graph,goal)
    assert.equal(r.values.p1.type,intermediate)
    assert.equal(r.ports['p0.0'].type,intermediate)
    assert.equal(r.values.p0.type,goal.goals[0])
    assert(r.ir.facts.p1.motive)
    assert.equal(r.values.p0.term,assess(config.referenceAnswer,goal).results[0].term)
    assert.equal(checkGraph(r.ir).values.p0.type,goal.goals[0])
    assert.equal(portState(graph,goal,r).invalid.size,0)
    assert(!r.pass)
    assert.deepEqual(matchingPorts(graph,goal,'p0',['t0.0']),['t0.0'])
  }
  delete open.links['p0.1']
  const oneSide=assess(open,goal)
  assert.equal(oneSide.values.p1.type,intermediate)
  assert(oneSide.values.p0.type.startsWith('a ^ (b + 1 + 1) = ?'))
  assert(oneSide.ports['p0.1'].type.startsWith('a ^ b * a * a = ?'))
}

// Repeated terms leave a choice on the right, but never affect the left.
{
  const goal={context:'(a b c d : Nat)',goals:['c = d'],
    given:['a = b','c = a + a','b + a = d'].map((type,i)=>({term:'h'+i,type}))}
  const graph=puzzle(['trans','subst'],{'p1.0':'s0','p1.1':'s1','p0.0':'p1'})
  const r=assess(graph,goal)
  assert.match(r.values.p1.type,/^c = \?/)
  assert.match(r.values.p0.type,/^c = \?/)
  assert.equal(r.values.p1.sites.selected,undefined)
  graph.links['p0.1']='s2'
  assert.equal(assess(graph,goal).values.p0.type,'c = d')
  graph.nodes[1].positions=[1]
  assert(portState(graph,goal).invalid.size)
  delete graph.links['p0.1']
  assert.equal(assess(graph,goal).values.p1.type,'c = a + b')
}

// Both substitutions are wired before the player chooses any occurrences.
for(const id of ['s2-2-addEq','s2-2-mulEq','s2-2-frame']){
  const {config,cases:[goal]}=lessons.find(l=>l.id===id).tasks[0]
  const chain=structuredClone(config.referenceAnswer)
  const expected=assess(chain,goal)
  const first=chain.nodes.find(n=>n.positions)
  delete first.positions
  // Connecting the next substitution alone does not choose any sites.
  const open=structuredClone(chain)
  delete open.links['t0.0']
  const waiting=assess(open,goal)
  const choices=r=>replacementRows(r,first.id,true,notation(goal,r).full)
  assert.equal(choices(waiting).length,3,id)
  assert.equal(waiting.values[first.id].term,undefined)
  assert.equal(waiting.ir.facts[first.id].motive,undefined)
  assert.equal(waiting.values.p0.sites,undefined)
  assert.equal(waiting.ports['p0.1'].type,waiting.values[first.id].type)
  assert.match(waiting.ports['p0.1'].type,/^\?/)
  const state=portState(open,goal,waiting)
  assert.equal(state.states['p0.1'],'pending')
  assert.equal(state.invalid.size,0)
  assert.deepEqual(matchingPorts(open,goal,'p0',['t0.0']),['t0.0'])
  for(const positions of [[0],[1],[0,1]]){
    open.nodes.find(n=>n.id===first.id).positions=positions
    const chosen=assess(open,goal)
    assert.equal(choices(chosen).length,1)
    assert.equal(chosen.ports['p0.1'].filled,true)
    assert.equal(replacementRows(chosen,'p0',false,notation(goal,chosen).full).length,3)
  }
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
