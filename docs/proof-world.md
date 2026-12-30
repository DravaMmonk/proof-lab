# A compact proof map with the Riemann Hypothesis at its center

## Exploring the map

The world contains 356 levels and 515 task locations. Start on the existing workbench, complete the first matching puzzle, then open the map. The lesson on type universes, the introduction to propositions and the extra matching exercise are adjacent. Players can follow any of those branches.

| Action | Desktop | Portrait |
| --- | --- | --- |
| Leave the workbench | Use the map button, zoom out or drag the task past the center. | Tap the map, pinch inward, swipe sideways or pull beyond an end of the scroll area. |
| Look around | Pan, scroll to zoom or use the arrow and plus/minus keys. | Pan with one finger, pinch with two, or use the bottom controls. |
| Enter | Click a nearby circuit, press Enter or zoom toward the center and pause. | Tap a nearby circuit or spread two fingers and pause. |
| Find a prerequisite | Center a gray task and follow the prerequisite button. | The same button is below the map. |
| Return | Press Escape or use the return button. | Tap the return button. |

The [camera](../dist/board/world-camera.js) waits for 265 ms of quiet input. New input cancels the switch. Releasing a pan beyond the edge can focus the adjacent task. Zooming out leaves the player in the overview. A narrow neutral strip between tasks prevents a snap on a seam. The [map controller](../dist/ui/world.js) handles focus, directory navigation, result links and the reduced-motion setting.

Only the focused workbench can change a circuit. Its native ports, tray, case viewer and submission checks stay in place. Returning to the same task keeps undo history. Changing tasks uses the normal draft and profile machinery. The portrait workbench holds its horizontal position and scrolls vertically when a proof exceeds the available height. A drag that scrolls a long board must end before a new pull can leave it. The surrounding map pans freely along both axes.

## Unlocks and evidence

The [curriculum](../tools/course/curriculum.mjs) gives each main lesson its concept prerequisites. Side lessons name the concepts they apply. [Route construction](../tools/course/route.mjs) adds the providers required by starter nodes, the primary solution and explicit citations in every case and rule. It removes redundant transitive edges. A new level opens when its prerequisites are complete. Steps in a single lesson keep their authored order. The directory and next-level button retain a suggested sequence.

A tool from another branch can become available when earned. The library checks the player's actual submission before a reusable part can be used. Optional shortcuts do not become entrance requirements. The tests replay a separate journal for each destination containing only its ancestors and the destination itself.

A dotted trail marks a nearby teaching dependency. A solid cable connects sockets on one board. Violet marks show result transfers. Choose the wire icon in the map controls to follow a source or destination. Long transfers use paired endpoints and draw their path when selected. The [world model](../dist/board/world.js) resolves inputs through their explicit origins and rules through player part sources or the local law entry. Spatial proximity never changes the proof context.

## Rendering and fog

The map reads saved work through the same stable keys as the editor. An unlocked task shows its selected draft, its submitted work if there is no draft, or its starter. A task with an unavailable dependency always projects the starter alone. Its cards have neutral outlines and no labels or imports. The initial world contains 1,895 cards and 371 starter wires, including the outlines in the fog. The static course download still contains reference solutions.

The [painter](../dist/board/world-paint.js) uses a single canvas. It shares the settled editor bounds while a board is active. In the overview, column lookup limits drawing to visible content plus a margin. Reverse links are collected in small batches with a 2.5 ms time budget. At wide scales the renderer keeps all circuits in a bitmap with a maximum edge of 2,400 pixels. No separate editor is mounted for an offscreen task. The foreground canvas backing store is limited to four million pixels and twice the CSS pixel density. Motion updates coalesce into one draw per animation frame.

The [layout generator](../tools/proof-world-layout.mjs) assigns the following seed grids. A fixed neighborhood near the opening and the 29 central tasks stay together. The surrounding columns vary in spacing with the size of the preset input banks. The build emits two compact location rectangles per task. The editor saves desktop and portrait card placements separately.

| Placement seed | Task grid | Central sample | RH anchor |
| --- | --- | --- | --- |
| Desktop | 26 columns × 20 rows | 6 × 5 | Two cells side by side |
| Portrait | 19 columns × 28 rows | 3 × 10 | Two cells stacked |

The root has one board and one save key. The generator checks the central slice, duplicate homes and boundaries. A new task requires a topic and sufficient space in both plans. Run `node --test tests/world.mjs tests/curriculum.mjs` to check hit testing, camera bounds, fog, reference fan-out, gestures and independent progression.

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

The topic registry assigns ten tasks directly to RH and the other 505 tasks to 37 small trees. Seven early producers from the reference proof and twelve other tasks occupy central cells while retaining their original topic. Each appears once on the map. The guided route can change without moving a single card.

| Example tree | Local goal and branches | Relation to the central tree |
| --- | --- | --- |
| Switch pricing | Define NOT and AND, combine them into OR, then charge the higher price if either flag is set. | A self-contained use of player-defined functions. |
| Arithmetic | Build iteration, one, addition, multiplication and powers. End a challenge with the equality between adding one on either side of a power. | If iteration imports the constant function, point to that one submission. The arithmetic challenge does not become a prerequisite for RH. |
| A symmetric counterexample | The three Hardy tasks in 68-4 feed the two model tasks in 69-3. The player constructs a symmetric point set with infinitely many points on the line and some off it. | The root refutes an invalid inference about point sets. It says nothing against RH itself. |
| Error estimate | Both tasks of 73-3 end in a conditional implication from a fine error bound to RH. | Keep the outstanding premise on the result. Finishing the small tree does not fill the main root. |

Give each task one home and one save key. A second tree can display a reference to a shared producer, with the same circuit and a return path. The registry uses stable level IDs. Adding a level without a home or assigning it twice fails the audit. Chapters determine neither neighborhood nor terminal status.

Removing the 17 central tasks from the graph before grouping would cut the shared sources away. Ignoring edge direction on the remaining 498 tasks produces 294 connected components, of which 264 are singletons and one contains 138 tasks. Retain the sources when finding destinations. Use the topic registry for geography, including goals that share only a subject or a primitive.

## One leaf, many destinations

Start at the substitution piece in 9-2. The player has `x = y` and `y = z`. Substituting in the first equality proves `x = z`. Keep the submitted circuit beside the tasks that use it. Select its output to show four destinations.

| Destination | What the player does with transitivity |
| --- | --- |
| RH, 73-7 task 2 | Follow it through the proof of antisymmetry at 19-7 task 2. Later, use antisymmetry to turn the two bounds into an equality. There is also a route through lifting in 73-6. |
| Two clocks, 28-4 task 2 | Connect two equalities for one modulus, reversing the second. Repeat the reasoning for the other modulus and combine the results. |
| Rolle's theorem, 45-4 | Join the derivative's equality to the secant slope with the proof that this slope is zero. |
| Fourier inversion, 57-4 | Join the first signal to a common reconstruction, then to the second signal. |

The same pattern works for projection out of a conjunction. At 5-5 task 1, follow the left projection to the infinitude of primes in 26-4, a common zero in 44-3, Rolle's theorem in 45-4 or the nonvanishing criterion in 73-5. Rolle's theorem appears on both the projection and transitivity paths, with one task in the calculus index and one position on the board. A challenge can also contribute to another task while remaining a goal in its own right.

### How much of the map can share a route?

Run `node tools/proof-world.mjs` for the [reference audit](../tools/proof-world.mjs) or pass `--map` for the task IDs, topics, small trees and directed uses. Walk backward from the RH goal, then walk forward from **every** result on those paths. Exclude the 17 starting tasks from the second count. The second walk finds 275 other tasks, including 200 directly using a result in the central proof. Of the 374 other tasks with no later reference use, 193 share such a source. For [stage challenges](../dist/course/advanced.js) with no later use, the corresponding count is **21 of 24**. This excludes RH itself and component extensions. A terminal here is a task with no outgoing reference edge, regardless of how many goals its board contains.

This measures sharing in the current reference circuits. It does not establish a dependence of RH on any of those 275 tasks. It also leaves room for new links when players submit different solutions. Never require a challenge reward to finish the main route.

## What the current route actually contains

The playable [course](../dist/generated/course.json) has 356 levels in 73 chapters, with 177 main and 338 optional tasks. The 42 primitive kinds and 86 derived kinds come from the runtime [catalog](../dist/core/components.js), including workshop operators. Three different questions give three different counts.

| Question | Result on the current route | What it counts |
| --- | --- | --- |
| What must a fresh profile finish to reach and finish 73-7? | 91 levels, 129 tasks | The last level and its prerequisite closure. This includes 86 main lessons and five optional levels containing 12 tasks. |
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


## Earlier design experiments

The following feasibility studies were run against 0.17.2 (`8e85941`). The runtime retains the authored main and side classifications, and uses one focused editor for interaction. The full reference network stays in the development tools.

### An alternative main route

The 0.17.2 main route ends at 73-3 with a reduction. It still takes a fine error estimate as input. The unconditioned goal is the second task of 73-7. Promoting all five required optional levels alone would put 23 of 38 frontier tasks on the main path and leave chapter 73 without a branch. The following trial keeps the existing per-series 30–40% range, a branch in every chapter and all 515 save keys.

| Location in 0.17.2 | Proposed edit | Reason |
| --- | --- | --- |
| 19-7 | Put `lab-meet-order` on the main route. In task 3 preset the five binders, the comparison conversion and the two minimum identities with their inputs. | Earn antisymmetry before the finale. The starter leaves the associativity, two substitutions and equality chain to wire. |
| Chapter 69 | Teach `s9-1-strip` first. Move `s9-1-quartet` to a branch. | Practice transferring a bound across reflection. |
| Chapters 69–71 | Attach the quartet, model and gap-statistics branches to the strip and reflection lessons. Attach Li to the strip and equivalence lessons. Move the spectral model to a branch attached to the strip and test-function lessons. | Keep conditional models available without treating them as evidence for the root. |
| Chapter 73 | Keep the residue lesson on the main path. Move weight cancellation and the error-bound reduction to branches, citing residues with characters and error scales with residues respectively. Promote power, gap, transfer and line in that order. | Follow the ten audited steps. The two side excursions are useful independently. |

This produces **134 main levels, 181 main tasks and 334 optional tasks**. Arithmetic has 35 of 103 tasks on the main path and the frontier has 15 of 38. Teach all 181 in sequence. The guided route moves among the same trees as the optional puzzles. Connect results to the central proof only if a checked circuit consumes them.

### Continuous network experiment

Run `node tools/proof-world.mjs --network` to emit the reference cards, socket sources and both sets of placement hints. The export keeps 861 individual import uses across the 679 task pairs. Together with 4,689 local wires, this gives 5,550 directed connections. The model includes one reference case per task. A derived component points at the output of the producing task. A referenced result points at the recorded goal. Generated integer indices are local to this export.

Run `node tools/benchmark-proof-network.mjs` to compare the imported task pairs to the reference audit and check both layouts. It also tests two simultaneous cuts, repair, cycle rejection and whether moving cards leaves the proof state intact. Cutting the incoming wire on the right bound touches 11 cards across three tasks. Cutting the input of the transitivity result touches 645 cards across 125 tasks. Both counts include the edited card. The check follows the current reference circuits. It cannot predict the effects of an alternative player implementation.

## Design references

* [shapez map drawing](https://raw.githubusercontent.com/tobspr-games/shapez.io/master/src/js/game/map_view.js) and [controls](https://github.com/tobspr-games/shapez.io/blob/master/translations/base-en.yaml) illustrate how to move around a continuous factory and draw visible chunks at different scales. Here, selecting a wire traces the origin of a mathematical result.
* [A Monster’s Expedition](https://www.monsterexpedition.com/) and [a player's account of its fog](https://www.wurb.com/stack/archives/6294) suggest how a faint coastline can invite exploration. Preserve that uncertainty with incomplete silhouettes of preset circuits.
* [The Witness, Jonathan Blow](https://blog.playstation.com/?p=100088) describes short travel between puzzles. Keep neighboring results discoverable while preserving the guided teaching order.
* [A Monster’s Expedition, Draknek](https://blog.playstation.com/?p=364827) separates help with navigation from help with solving. Keep the return-to-task control available even when mathematical hints are disabled.
* [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) provides a precedent for inspecting dependencies and proof status. [The upstream formalization](https://github.com/leanprover-community/riemann-hypothesis), [independent verification records](https://math.mit.edu/~drew/grh/) and the [Clay Mathematics Institute update](https://www.claymath.org/year_type/2026/) distinguish machine checking, human understanding and the status of an award. The game should report what the player's circuit establishes and cite its sources.
