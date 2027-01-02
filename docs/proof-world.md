# A compact proof map with the Riemann Hypothesis at its center

## Exploring the map

The atlas places 406 levels in one compact cluster. Each level has one outline, label and selection target, even when it contains several of the 556 tasks. Every preview inside that outline leads to the same destination. Returning to the current level preserves the edited task. A different level opens at the first unfinished task or, once completed, at the last visited task.

Start with terms, universes and propositions. At 1-3 the first fork opens a short practice route through 1-4 and the next main lesson on function application at 2-1. Choose a highlighted region directly on the map. Colored entrance markers point ahead. A faint gray chevron without a background marks the way in to the focused level. When a single new task opens, Continue takes the player there directly.

| Action | Desktop | Portrait |
| --- | --- | --- |
| Inspect nearby levels | Drag empty canvas. Bring a neighbor into focus and release to enter. | Drag sideways, or scroll past the top or bottom and hold for 165 ms before continuing. |
| Undo a crossing | Pull back before releasing to cancel. Release an incomplete pan to recenter. | The same gesture works after crossing the scroll limit. Ordinary scrolling keeps its reading position. |
| Change tasks | Drag along a task connection or use the task buttons. | Drag vertically across a task boundary or tap the task buttons. |
| Open the neighborhood | Zoom out, press minus or click the map button. | Pinch inward or tap the map button. |
| Browse the neighborhood | Drag to focus a level. Release to center it, then click or press Enter to play. | Drag with one finger, release to center a level and tap to play. |
| Open the whole map | Zoom out again or select the atlas button. | Pinch inward again or tap the atlas button. |
| Explore the atlas | Drag, scroll to zoom, or use arrows and plus/minus keys. | Pan with one finger and pinch with two. |
| Zoom back in | Click a region in the atlas to see its neighborhood. Click an unlocked level or zoom toward it and pause to enter. | Tap a region to focus its neighborhood. Tap an unlocked level or spread two fingers and pause to enter. |
| Read progress | Hover over a check or star counter, or focus it with Tab. | Tap or hold either counter. |
| Return one view at a time | Press Escape or click the back arrow. | Tap the back arrow. |

A [quiet period](../dist/board/world-camera.js) of 265 ms at the zoom threshold separates the three scales. Reversing the gesture cancels the change. Only the active editor accepts edits. A canceled drag preserves the draft, case, observation list and undo history. In the neighborhood, Home centers the current level. At a fork, the camera keeps both adjacent targets within reach and clear of the toolbar.

The full map shows 405 paths, one per direct unlock. Each path passes through the shared boundary and meets the next path at the level center. The destination determines its color. Gray indicates a locked level, gold leads to a playable level and teal marks a completed one. Hover over a level to trace its immediate connections. Playable levels also have a mint background and a solid rim. The progress counters count each completed level and each star once.

## Laying out a course

The [curriculum](../tools/course/curriculum.mjs) orders the main path and one optional trail for each of the first 56 chapters. The last chapter brings the main path to the central destination at 57-7. The directory records 23 milestones. The full map labels nine surrounding mathematical challenges and the Riemann Hypothesis. A star counts a whole challenge or extension level once.

Run `node tools/arrange-world.mjs` after editing the route. The generator builds the main path from its central end, places trails next to their parent, and writes both orientations to [atlas-plan.json](../tools/course/atlas-plan.json). Check the output with `node tools/proof-world.mjs`. After a change to initial boards, run `node tools/measure-world.mjs` with Chromium available and then `node stamp.mjs`. The [layout](../dist/board/world-layout.js) fits the actual card dimensions to those positions. The [workbench](../dist/board/neighborhood.js) uses the same relative bearings. An unopened task can show a silhouette of its starter. It must never expose an old draft or a reference circuit.

Each new level has one immediate parent. A [knot](../dist/board/world-wires.js) sits on a straight segment of the shared boundary, with clearance on either side. Its arrow and unlock pulse point into the new region. No wire runs from this knot into input or goal cards. A tile can have at most two exits. Nearby unrelated tiles never acquire an entrance just by touching. The workbench also shows crossings between consecutive tasks. These stay inside the level.

## What a player has learned

Travel and proof reuse answer different questions. `requires` determines the next local step. `proofRequires` records the reduced knowledge prerequisites when these differ. Main solutions can be built without visiting any optional trail. The course builder checks that each required source lies on the path to the new task. Replaying a saved personal solution also checks any optional shortcut that solution actually used.

The [source index](../dist/course/origin-index.js) starts at a checked personal result and follows the rules and inputs reachable from its goals. It shows shared proofs once, lists their immediate uses, and distinguishes primitive operations, local assumptions and supplied results. A citation can cross the map without adding any unlock. When a proof has two goals, each later citation still names the exact case and output used.

| Question | Result | Scope |
| --- | --- | --- |
| What must a fresh profile finish to reach and finish 57-7? | 164 levels, 217 tasks | All main levels, including the final one. |
| Which submissions does the final reference circuit use recursively? | 17 tasks including the root, 22 distinct edges | Seven earlier producers and ten tasks in chapter 57. |
| Which chapter 57 declarations occur in the final Lean proof? | 10 | The audited `q_s9_5_*` steps in the [frontier trace](../dist/generated/verification.json). |

To reproduce the middle count, compile the playable [course](../dist/course/lessons.js) and assess each reference board at `creationCase ?? 0`. Resolve each reachable `ir.rules` entry through `sources` or its task-local `ir.laws[kind].origins`. Include origins on used inputs in `ir.given`. Deduplicate by producer level and task, and walk back from `s9-5-line@2`. A different personal solution can have a different set of sources.

The game and Lean measure different kinds of reuse. For example, the browser requires the player's earned `leAnti` part, built in 20-5. The [Lean translation](../dist/core/lean-preview.js) emits `le_antisymm`. Keep the player's wiring, the checked reference and the imported proof separately inspectable.

### The 17 tasks in the reference circuit

The numbers in the first column give teaching order within this slice. They are local to this document. Names in the third column describe **player** inputs only. Each lesson can also use primitive rules, local variables and supplied facts.

| Step | Stable task | Earlier steps | Decision left to the player |
| --- | --- | --- | --- |
| 1 | `02-01@1` | — | Return the bound input. |
| 2 | `02-01@2` | — | Return the given constant. |
| 3 | `03-project@1` | 2 | Keep the first proof when unpacking a pair. |
| 4 | `03-project@right` | 1, 2 | Ignore the first proof and return the second. |
| 5 | `05-trans@1` | — | Substitute along two equalities. |
| 6 | `05-symm@1` | — | Choose a reflexive equality and reverse the given equality. |
| 7 | `lab-meet-order@2` | 5, 6 | Combine the two minimum identities into antisymmetry. |
| 8 | `s9-5-residue@1` | 6 | Check both residue conditions, then transport them to the defined residue. |
| 9 | `s9-5-power@1` | — | Choose a positive error parameter that gives the required exponent. |
| 10 | `s9-5-power@2` | 3, 4, 9 | Apply the supplied one-sided estimate and rewrite its exponent. |
| 11 | `s9-5-power@3` | 10 | Package a bound for every prime in the class. |
| 12 | `s9-5-gap@1` | 3, 4, 8, 11 | Feed the residue, estimate and strict inequalities to the nonvanishing criterion. |
| 13 | `s9-5-gap@2` | 12 | Choose a point strictly between one half and the real part. |
| 14 | `s9-5-transfer@1` | 5 | Carry a zeta zero through the lifting identity away from the pole. |
| 15 | `s9-5-transfer@2` | 13, 14 | Exclude a zero on the right by contradiction. |
| 16 | `s9-5-line@1` | 15 | Reflect a nontrivial zero and apply the right bound again. |
| 17 | `s9-5-line@2` | 7, 15, 16 | Combine both inequalities, discharge the local assumptions and close the root. |

## Leaves, presets and the boundary of the proof

Primitive operations and explicit hypotheses supply the leaves of the playable proof. The reference slice uses nine kinds, namely `bind`, `app`, `pair`, `split`, `refl`, `subst`, `witness`, `unpack` and `probe`. A variable or local hypothesis is a socket inside a binder. A reusable result has a producing task. Its public interface becomes available when its level is finished. An earlier submission from the same level can supply an explicitly named premise.

The board presets leave decisions for the player. A proved part comes from its producing task. Imported facts remain scoped to the task that declares them. Keep their assumptions visible when explaining an outcome.

The slice uses 21 task-local rule entries without player origins, counted once per used rule key per task. These include definitions, projections and simple arithmetic as well as deep results. Three particularly important inputs are the [prime remainder bound](../lean/frontier/Estimate.lean), the nonvanishing criterion in the same file and [zero reflection](../dist/generated/Frontier.lean#L582). The [audit](../lean/frontier/Trace.lean) requires all three and excludes the finished RH theorem as an input.

This gives a playable tree with primitive leaves and folded external work. A literal expansion of every mathematical result into the game's 39 primitive interfaces remains a separate research and authoring task. The Lean environment also has its own foundations. Mark a branch as externally supplied until there is a verified expansion. Never imply the player constructed the entire imported library.

The first expansion worth trying is [51-5](../dist/levels/analytic-number-theory/s8-6-reflect.json) into 57-7. The source takes `Q.NontrivRoot`. The target uses `Q.zero` in a different [Lean workspace](lean-replay.md) and currently calls a library lemma. Prove the correspondence and replay the earlier derivation in the target workspace before recording it as a source. A matching title or displayed formula cannot establish that link. The [upstream guide](https://github.com/leanprover-community/riemann-hypothesis/blob/main/GUIDE.md) suggests later subdivisions of the estimate into prime sums, determinant bounds, their comparison and the passage from integer to real cutoffs.

## Continuous network experiment

Run `node tools/proof-world.mjs --network` to emit the reference cards, socket sources and placement hints. The export keeps 1,052 individual import uses across 847 task pairs, plus 5,316 local wires on 5,431 cards. The board also offers a Boolean from the first task of 1-3 that this solution leaves unused. It takes one reference case per task. A derived component points at the output of its producing task. A referenced result points at the recorded goal. Generated integer indices are local to this export.

Run `node tools/benchmark-proof-network.mjs` to compare those imports with the reference audit, check both layouts and exercise cuts, repair, cycle rejection and card moves. Cutting the incoming wire on the right bound touches 11 cards across three tasks. Cutting the input of transitivity touches 811 cards across 152 tasks. Both counts include the edited card. These figures describe the reference circuits.

## Design references

* [shapez map drawing](https://raw.githubusercontent.com/tobspr-games/shapez.io/master/src/js/game/map_view.js) and [controls](https://github.com/tobspr-games/shapez.io/blob/master/translations/base-en.yaml) illustrate how to move around a continuous factory and draw visible chunks at different scales. The source index traces a mathematical result back to the submitted circuit.
* [A Monster’s Expedition](https://www.monsterexpedition.com/) and [a player's account of its fog](https://www.wurb.com/stack/archives/6294) suggest how a faint coastline can invite exploration. Preserve that uncertainty with incomplete silhouettes of preset circuits.
* [The Witness, Jonathan Blow](https://blog.playstation.com/?p=100088) describes short travel between puzzles. Keep neighboring results discoverable while preserving the guided teaching order.
* [A Monster’s Expedition, Draknek](https://blog.playstation.com/?p=364827) separates help with navigation from help with solving. Keep the return-to-task control available even when mathematical hints are disabled.
* [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) provides a precedent for inspecting dependencies and proof status. [The upstream formalization](https://github.com/leanprover-community/riemann-hypothesis), [independent verification records](https://math.mit.edu/~drew/grh/) and the [Clay Mathematics Institute update](https://www.claymath.org/year_type/2026/) distinguish machine checking, human understanding and the status of an award. The game should report what the player's circuit establishes and cite its sources.
