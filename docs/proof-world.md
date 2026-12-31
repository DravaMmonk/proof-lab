# A compact proof map with the Riemann Hypothesis at its center

## Exploring the map

The atlas contains 360 regions for 519 tasks. All the tasks of a level share one outline. Zoom in to see the individual task numbers. Solve the first matching puzzle to open three adjacent exits. They lead to type universes, propositions and another matching exercise. All three are immediately playable.

| Action | Desktop | Portrait |
| --- | --- | --- |
| Inspect nearby levels | Drag empty canvas. Bring a neighbor into focus and release to enter. | Drag sideways, or scroll past the top or bottom and hold for 165 ms before continuing. |
| Undo a crossing | Pull back before releasing to cancel. Release an incomplete pan to recenter. | The same gesture works after crossing the scroll limit. Ordinary scrolling keeps its reading position. |
| Change tasks | Drag along a task connection or use the task buttons. | Drag vertically across a task boundary or tap the task buttons. |
| Open the neighborhood | Zoom out, press minus or click the map button. | Pinch inward or tap the map button. |
| Browse the neighborhood | Drag to focus a task. Release to center it, then click or press Enter to play. | Drag with one finger, release to center a task and tap to play. |
| Open the whole map | Zoom out again or select the atlas button. | Pinch inward again or tap the atlas button. |
| Explore the atlas | Drag, scroll to zoom, or use arrows and plus/minus keys. | Pan with one finger and pinch with two. |
| Zoom back in | Click a region in the atlas to see its neighborhood. Click an unlocked task or zoom toward it and pause to enter. | Tap a region to focus its neighborhood. Tap a task or spread two fingers and pause to enter. |
| Return one view at a time | Press Escape or click the back arrow. | Tap the back arrow. |

The [camera](../dist/board/world-camera.js) waits for 265 ms of quiet input at the zoom threshold. Reversing direction cancels the switch. Workbench panning stays in a [local view](../dist/board/neighborhood.js) with all incoming and outgoing connections of the active task. The closest connected boards and siblings get first choice of eight bearings. Adjacent atlas levels fill any remaining places with their active tasks, without adding links or changing unlocks. Additional direct connections can extend past the first ring. A single neighboring level may contribute multiple distinct task boards. Task numbers distinguish local boards such as 1-4.1 and 1-4.2 within the same atlas region. Its editable center initially takes 95% of the width and height between the controls. A long proof extends beyond that window. Only the center accepts edits. Shared edges between tasks of the same level are hit areas only. They never draw dividing dashes. The [pan handler](../dist/board/world-pan.js) previews the destination until release. On a phone, the controls fade away once the destination is in focus. They keep their layout space, so revealing a board never moves its cards. Reversing or canceling a drag leaves the editor, selected case, observation list and undo history untouched.

The neighborhood and the full atlas share the same positions, orthogonal boundaries and contact points. The neighborhood shows the task under the screen center in color, including its selected readings and observation letters when it is the current editor. The surrounding boards use the workbench’s muted previews. The active outline closes around just one task of a multi-step level. A focused task’s own links stand out against nearby connections. Hover over a connected task to trace an individual lead.

The camera follows a single pointer with a small pull toward the center of each board. It settles there on release without opening the editor. Pinching and reading a highly magnified circuit keep their own anchors. The player can travel across the entire map without changing the open draft. Returning from the atlas recovers the last neighborhood focus. Home locates the editor. Returning from the neighborhood restores the original board, including its camera and selection.

The first successful submission saves progress immediately. Continue compares the available tasks before and after submission. If exactly one task opened, the workbench slides straight to it, within this level or across levels. With multiple new tasks, the neighborhood opens and a [pulse](../dist/board/world-pulse.js) follows each direct route. With no new paths, the neighborhood suggests a ready task or reports completion. Players can also stay on their board or browse the map from the result dialog.

During a [task switch](../dist/board/world-transition.js) a single camera moves both complete boards. Each card stays attached to its own sockets and leads. When a drag already shows the destination, the incoming board aligns with the visible preview. Both the preview and the atlas show the two terminals in their own regions. An unfinished task opens its introduction after the camera, cards and arrival signal have settled. Repeated taps and held keys cannot activate the next screen during a trip. Escape cancels the pending introduction. Rotation and backgrounding pause the trip until the editor is visible again. Reduced motion preserves the same destinations. Returning from the atlas follows the current editor camera back to the original working position.

## Unlocks and evidence

The [curriculum](../tools/course/curriculum.mjs) gives each main lesson its concept prerequisites. Side lessons name the concepts they apply and form trails of at least three levels. [Route construction](../tools/course/route.mjs) adds the providers required by starter nodes, the primary solution and explicit citations in every case and rule. It reduces the knowledge graph and the navigation graph separately. For example, 5-9 follows 5-8, which already leads back to 5-5. The map draws only the immediate step. Journal replay still checks the source at 5-5, preserving existing submissions when the practice order changes.

A tool from another branch can become available when earned. The library checks the player's actual submission before a reusable part can be used. Optional shortcuts do not become entrance requirements. The tests replay a separate journal for each destination containing only its ancestors and the destination itself.

Dashed leads show prerequisites. A direct use of a checked output makes its lead solid violet. A solution using an independent source adds its own lead. The [world model](../dist/board/world.js) records all origins and uses even when an earlier source is already reachable along the route. Multiple pins join at a common junction. A checked construction example must match both the value and type. The first matching puzzle supplies examples used in two of its neighbors. A zero-argument theorem can become an input, while parameterized rules keep their argument sockets. The submitted board, its assumptions and downstream checks remain available through the library.

## Revisiting a puzzle

Four return trips have independent tasks and keys. They revisit function application, implications, equality chains and addition after players have learned composition, Boolean operations, congruence and multiplication. Each trip preserves the earlier board.

A separate draft is available for the 64 puzzles with authored alternatives. The game [compares reachable expressions](../dist/course/solutions.js) in goal and pin order, ignoring layout, unused cards and internal IDs. Two distinct checked submissions can be viewed together. Only the latest supplies dependencies. Journal replay revalidates the pair.

## Rendering and fog

The [world model](../dist/board/world.js) reads the selected draft, a submitted circuit or the starter in that order. Locked tasks use only their preset shapes, with no text, saved drafts or reference answers. The opening atlas includes 1,942 cards and 374 internal wires. A locked part of a level stays gray even when its preceding task is pulsing.

The [placement pass](../tools/arrange-world.mjs) assigns one cell per level. The desktop plan tapers from a 23 by 20 grid and the portrait plan from a 19 by 24 grid. The five levels in the last chapter occupy central cells. The final proof stays at the center in both orientations. Shorter outer columns give the cluster a roughly oval shape. The [opening measurements](../tools/measure-world.mjs) capture both orientations in the running editor. The [packing pass](../dist/board/world-layout.js) staggers board centers in both axes and packs outwards using each circuit’s measured size. Neighboring columns share space to bring diagonal prerequisites into contact without overlapping the cards. The last circuit in each direction sets the edge of its region. Opening forks share a common axis even when a large proof displaces its neighbors. Workbench edits update the active diagram and its incoming references immediately. Local previews keep the last atlas bearings and place their own cards. Opening the atlas repacks the accumulated edits once. The [partition](../dist/board/world-regions.js) sweeps changes of ownership and circuit width. Adjacent levels meet at shared orthogonal cuts. Each cut receives one dashed stroke. The combined regions form the visible outline, leaving open space between uneven ends of columns. Those gaps have no hit target. The camera uses the same occupied strips to keep the outer tasks within reach.

The [painter](../dist/board/world-paint.js) separates static artwork from breathing and traveling lights. The editor and visible unlocked [neighbors](../dist/board/world-preview.js) use the same card faces. Previews keep the measured frame, sockets and wiring, with no focus targets or editable controls. The workbench shows neighbors in grayscale. The neighborhood highlights the focused task and keeps only visible circuit faces mounted. The atlas uses that frame in board pixels. The editor and nearby restored drafts share [card measurements](../dist/board/face-layout.js) for multiline formulas, socket anchors and example readings. The game measures drafts within one pan of the workbench, batching their layout reads. Intro cards follow the actual screen width and short phones reclaim the hidden reading row. Those preview measurements stay in the map and expire when the editor opens the task. A remount with the same card dimensions restores the measurement without writing to the player’s save. A column index limits work near the camera. The workbench, previews and atlas share [cubic wires](../dist/board/wire-shape.js). A lead keeps its socket tangents and bends locally to clear unrelated sockets. Circuit wires cross above the card faces and below the sockets. Focus raises a lead over other leads. A dragged card rises above stationary wires together with its attached leads and their endpoints, in the same order. A live cable stays in front of the circuit except at its own endpoints. In the editor, cross-task leads stay thin and faint until a neighboring board enters the usable area between the controls. Their weight and opacity ease in and out over 240 ms. The atlas draws thinner leads behind the circuits at full extent and softens long routes until focused. The focused branch and unlock signals keep their contrast. A small ring marks the current task while its number is too small to read. A full-sheet bitmap sized to the display, up to 2,560 pixels per edge, serves wide views. During a zoom, the camera redraws visible boundaries and circuits at their actual scale and blends in detailed faces near the neighborhood stop. At close range each visible seam keeps its original dash pattern while offscreen strokes are skipped. Only the camera changes scale. No zoom threshold hides an entire circuit. Run `node --test tests/world.mjs tests/curriculum.mjs` to check coverage, shared cuts, input origins, motion, fog and independent progression.

## Seven topics around a common center

Give each teaching sequence, challenge and side route a home by mathematical subject. The following order runs clockwise around the packed center. A small tree can end in several propositions.

| Topic | Small trees | Example of grouping across the course |
| --- | ---: | --- |
| Logic and functions | 6 | Bring implication puzzles together with circular reasoning and proof provenance. |
| Primes and congruences | 5 | Group characters with their later uses in weighted sums. Keep the conditional RH reduction near prime counting. |
| Zeta and its zeros | 5 | Keep reflection, counterexamples and conditional equivalences together. |
| Complex analysis and spectra | 5 | Group the theta transform, summation and the functional equation. Bring analytic continuation of zeta to the other continuation puzzles. |
| Limits and calculus | 4 | Place the Basel problem near integration and summation. Keep the common zero and Rolle challenges close. |
| Equality and structure | 6 | Put rewriting and comparison near the center. Keep symmetry, quotients and fields together. |
| Recursion and arithmetic | 6 | Follow descent from choosing a minimal witness to the irrationality of a square root and the fourth-power problem. |

The topic registry assigns ten tasks directly to RH and the other 509 tasks to 37 small trees. Every topic and each small tree occupies a connected group of cells when diagonal neighbors are included. Task identities survive changes to the chapter order.

| Example tree | Local goal and branches | Relation to the central tree |
| --- | --- | --- |
| Switch pricing | Define NOT and AND, combine them into OR, then charge the higher price if either flag is set. | A self-contained use of player-defined functions. |
| Arithmetic | Build iteration, one, addition, multiplication and powers. End a challenge with the equality between adding one on either side of a power. | If iteration imports the constant function, point to that one submission. The arithmetic challenge does not become a prerequisite for RH. |
| A symmetric counterexample | The three Hardy tasks in 68-4 feed the two model tasks in 69-3. The player constructs a symmetric point set with infinitely many points on the line and some off it. | The root refutes an invalid inference about point sets. It says nothing against RH itself. |
| Error estimate | Both tasks of 73-3 end in a conditional implication from a fine error bound to RH. | Keep the outstanding premise on the result. Finishing the small tree does not fill the main root. |

Give each task one home and one save key. A second tree can display a reference to a shared producer, with the same circuit and a return path. The registry uses stable level IDs. Adding a level without a home or assigning it twice fails the audit. Chapters determine neither neighborhood nor terminal status.

The offline [placement pass](../tools/arrange-world.mjs) pins the opening forks, the conjunction trail and the final convergence. The search favors shared sides along practice trails and penalizes long routes more steeply as they approach half the map. It also considers the sources of parts and premises in the reference circuits. These are placement hints only. Live links still come from the player’s work. Of the 359 noninitial levels, 328 in the [desktop plan and 326 in the portrait plan](../tools/course/atlas-plan.json) sit next to at least one prerequisite, including diagonals. Stamping reads both plans without rerunning the search.

## One leaf, many destinations

Start at the substitution piece in 9-2. The player has `x = y` and `y = z`. Substituting in the first equality proves `x = z`. Keep the submitted circuit beside the tasks that use it. Four examples follow the same result into different topics.

| Destination | What the player does with transitivity |
| --- | --- |
| RH, 73-7 task 2 | Follow it through the proof of antisymmetry at 19-7 task 2. Later, use antisymmetry to turn the two bounds into an equality. There is also a route through lifting in 73-6. |
| Two clocks, 28-4 task 2 | Connect two equalities for one modulus, reversing the second. Repeat the reasoning for the other modulus and combine the results. |
| Rolle's theorem, 45-4 | Join the derivative's equality to the secant slope with the proof that this slope is zero. |
| Fourier inversion, 57-4 | Join the first signal to a common reconstruction, then to the second signal. |

The same pattern works for projection out of a conjunction. At 5-5 task 1, follow the left projection to the infinitude of primes in 26-4, a common zero in 44-3, Rolle's theorem in 45-4 or the nonvanishing criterion in 73-5. Rolle's theorem appears on both the projection and transitivity paths, with one task in the calculus index and one position on the board. A challenge can also contribute to another task while remaining a goal in its own right.

### How much of the map can share a route?

Run `node tools/proof-world.mjs` for the [reference audit](../tools/proof-world.mjs) or pass `--map` for the task IDs, topics, small trees and directed uses. Walk backward from the RH goal, then walk forward from **every** result on those paths. Exclude the 17 starting tasks from the second count. The second walk finds 277 other tasks, including 201 directly using a result in the central proof. Of the 377 other tasks with no later reference use, 195 share such a source. For [stage challenges](../dist/course/advanced.js) with no later use, the corresponding count is **21 of 24**. This excludes RH itself and component extensions. A terminal here is a task with no outgoing reference edge, regardless of how many goals its board contains.

This measures sharing in the current reference circuits. It does not establish a dependence of RH on any of those 277 tasks. It also leaves room for new links when players submit different solutions. Never require a challenge reward to finish the main route.

## What the current route actually contains

The playable [course](../dist/generated/course.json) has 360 levels in 73 chapters, with 189 main and 330 optional tasks. The 42 primitive kinds and 86 derived kinds come from the runtime [catalog](../dist/core/components.js), including workshop operators. Three different questions give three different counts.

| Question | Result on the current route | What it counts |
| --- | --- | --- |
| What must a fresh profile finish to reach and finish 73-7? | 91 levels, 129 tasks | The last level and its prerequisite closure. All 91 are on the main path. No optional reward is needed. |
| Which earlier submissions does the last reference circuit use, recursively? | 17 tasks including the root, 22 distinct task-to-task edges | Seven earlier producers and ten tasks in chapter 73. This is one reference solution. |
| Which chapter 73 declarations occur in the final Lean proof? | 10 | The audited `q_s9_5_*` steps in the [frontier trace](../dist/generated/verification.json). These are part of a much larger external proof. |

To reproduce the middle count, compile the playable course with [course](../dist/course/lessons.js). For each task assess its reference board at `creationCase ?? 0`. Resolve every reachable `ir.rules` entry through `sources` or its task-local `ir.laws[kind].origins`. Include origins on used inputs in `ir.given`. Deduplicate by producer level and task, then walk back from `s9-5-line@2`. This count excludes unused cards, lesson order and mere topic overlap. Preserve case and goal indices on real wires. Use the accepted board for each player, including alternate implementations.

The game and Lean measure different kinds of reuse. For instance, the browser requires the player's earned `leAnti` part. The [Lean translation](../dist/core/lean-preview.js) emits `le_antisymm`. It does not insert that player's workshop proof body into the frontier proof. Keep the player's wiring, the checked reference and the imported proof separately inspectable.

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

Only primitives appear as playable leaves. The reference slice uses nine kinds, namely `bind`, `app`, `pair`, `split`, `refl`, `subst`, `witness`, `unpack` and `probe`. A variable or local hypothesis is a socket inside a binder. A reusable result has a producing task. Its public interface becomes available when its level is finished. An earlier submission from the same level can supply an explicitly named premise.

The board presets leave decisions for the player. A proved part comes from its producing task. Imported facts remain scoped to the task that declares them. Keep their assumptions visible when explaining an outcome.

The slice uses 21 task-local rule entries without player origins, counted once per used rule key per task. These include definitions, projections and simple arithmetic as well as deep results. Three particularly important inputs are the [prime remainder bound](../lean/frontier/Estimate.lean), the nonvanishing criterion in the same file and [zero reflection](../dist/generated/Frontier.lean#L582). The [audit](../lean/frontier/Trace.lean) requires all three and excludes the finished RH theorem as an input.

This gives a playable tree with primitive leaves and folded external work. A literal expansion of every mathematical result into the game's 42 primitives remains a separate research and authoring task. The Lean environment also has its own foundations. Mark a branch as externally supplied until there is a verified expansion. Never imply the player constructed the entire imported library.

The first expansion worth trying is [65-3](../dist/levels/analytic-number-theory/s8-6-reflect.json) into 73-7. The source takes `Q.NontrivRoot`. The target uses `Q.zero` in a different [Lean workspace](lean-replay.md) and currently calls a library lemma. Prove the correspondence and replay the earlier derivation in the target workspace before drawing a solid wire. A matching title or displayed formula cannot establish that link. The [upstream guide](https://github.com/leanprover-community/riemann-hypothesis/blob/main/GUIDE.md) suggests later subdivisions of the estimate into prime sums, determinant bounds, their comparison and the passage from integer to real cutoffs.


## The final convergence

The minimum workshop at 19-7 supplies antisymmetry. The final four lessons use the earlier results to choose an error parameter, derive a nonvanishing region, transfer it to zeta and combine both bounds. The last task at 73-7 is the central destination. The 19 landmarks include optional mathematical endpoints, so there are still places to explore after reaching the center.

### Continuous network experiment

Run `node tools/proof-world.mjs --network` to emit the reference cards, socket sources and both sets of placement hints. The export keeps 871 individual import uses across 689 task pairs. Together with 4,708 local wires, this gives 5,579 directed connections. The atlas also shows two cited inputs left unused by these particular solutions. The model includes one reference case per task. A derived component points at the output of the producing task. A referenced result points at the recorded goal. Generated integer indices are local to this export.

Run `node tools/benchmark-proof-network.mjs` to compare the imported task pairs to the reference audit and check both layouts. It also tests two simultaneous cuts, repair, cycle rejection and whether moving cards leaves the proof state intact. Cutting the incoming wire on the right bound touches 11 cards across three tasks. Cutting the input of the transitivity result touches 648 cards across 126 tasks. Both counts include the edited card. The check follows the current reference circuits. It cannot predict the effects of an alternative player implementation.

## Design references

* [shapez map drawing](https://raw.githubusercontent.com/tobspr-games/shapez.io/master/src/js/game/map_view.js) and [controls](https://github.com/tobspr-games/shapez.io/blob/master/translations/base-en.yaml) illustrate how to move around a continuous factory and draw visible chunks at different scales. Here, selecting a wire traces the origin of a mathematical result.
* [A Monster’s Expedition](https://www.monsterexpedition.com/) and [a player's account of its fog](https://www.wurb.com/stack/archives/6294) suggest how a faint coastline can invite exploration. Preserve that uncertainty with incomplete silhouettes of preset circuits.
* [The Witness, Jonathan Blow](https://blog.playstation.com/?p=100088) describes short travel between puzzles. Keep neighboring results discoverable while preserving the guided teaching order.
* [A Monster’s Expedition, Draknek](https://blog.playstation.com/?p=364827) separates help with navigation from help with solving. Keep the return-to-task control available even when mathematical hints are disabled.
* [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) provides a precedent for inspecting dependencies and proof status. [The upstream formalization](https://github.com/leanprover-community/riemann-hypothesis), [independent verification records](https://math.mit.edu/~drew/grh/) and the [Clay Mathematics Institute update](https://www.claymath.org/year_type/2026/) distinguish machine checking, human understanding and the status of an award. The game should report what the player's circuit establishes and cite its sources.
