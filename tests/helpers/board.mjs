import assert from 'node:assert/strict'
import {task as puzzle} from '../../tools/course/author.mjs'
import {validate} from '../../dist/core/proof.js'

// Tests construct other boards with the public authoring syntax. They are
// always checked against the installed problem and its own interface.
export function boardFor(t,...answers){
  const c=t.cases[0]
  const given=Object.fromEntries(c.given.map(g=>[g.term,g.type]))
  const board=puzzle('test',given,c.goals,answers,null).referenceAnswer
  assert(validate(board,t),t.id)
  return board
}
