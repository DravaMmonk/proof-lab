# Proof Lab · 证明完毕

The game runs as native ES modules. Serve or publish the entire `dist/` directory over HTTP. It contains the editable application source and must be kept in version control. No bundler, server-side game logic, or browser-side Lean installation is required.

## Build the tools you use

Players start with basic language rules, constructors and eliminators. They build a value, define a function or prove a theorem, then use that work as a part in a later puzzle. For example, a player defines addition by recursion, builds multiplication from addition and exponentiation from multiplication, then combines those definitions with a proof of commutativity.

Each profile stores submitted circuits separately from editable drafts. The library rechecks those circuits in dependency order. Players can inspect what a part uses, trace a premise back to an earlier task, or bring the internal wiring into a new puzzle. A finite example, a partial goal or a conditional result keeps its original scope. The course specifies which results have an interface suitable for independent reuse.

The 164 main levels introduce, extend and combine concepts. Each of the first 56 chapters also offers one optional path of at least three levels. The 52 stars mark challenges and extensions. For instance, chapter five moves from projecting the two proofs of a conjunction through combining two rules into one, then applies both rules to a receipt whose outputs are in reverse order.

Chapter one checks the wiring on screen. Later tasks with concrete examples keep the case table and live readings visible on desktop. Select a column to compare readings across the circuit, or mark a component to follow its values across examples. The phone layout keeps the table collapsible. Submission checks finite truth tables, symbolic arithmetic or recursion equations and the scope of proof terms. The game never requires a typed expression or a multiple-choice answer.

Each level is one target on the [proof map](docs/proof-world.md). Zoom out once to browse nearby levels with full component faces, then again for the entire atlas. Drag to center a level and click anywhere in its region to enter. Switch tasks inside the level by dragging or using the task buttons. Continue slides to a single new task or reveals the two choices at a fork.

The Riemann Hypothesis occupies the center, with nine smaller mathematical destinations around it. The atlas connects adjacent levels with continuous paths. Gray leads to locked levels, gold to open challenges and teal to completed levels. The neighborhood marks each crossing on the shared boundary. The source index in the component inspector traces the actual solution back to earlier submissions, assumptions and basic operations, including citations from distant regions.

The portrait layout supports 320 × 520 CSS pixels and above. Longer boards scroll vertically. The desktop layout starts at 1024 × 600 CSS pixels. The two layouts share a journal and have independent positions for cards.

The course has 406 levels and 556 tasks in 57 chapters. Progress counts each level once, after its last task passes. Each of the nine series uses 30–40% of its tasks to introduce concepts. On load, the library replays the player's own submissions in proof order. Replacing a reusable result also checks dependent solutions. An unfinished repair preserves the original boards. The teaching order is specified in `tools/course/curriculum.mjs`, the new applications in `tools/course/applications.mjs`, and the starting boards and multi-goal adaptations in `tools/course/pacing.mjs` and `tools/course/paired.mjs`. See the [level guide](docs/levels-guide.md).

## Preview and test

Run commands from the repository root with Node.js 22.12 or later.

- Serve the static site with `python3 -m http.server 8000 --directory dist`.
- On macOS, open `preview.command` for local and LAN previews. The desktop and phone views use separate browser saves. For private remote access, point Tailscale Serve at `http://127.0.0.1:8961` and open `/phone` on the phone.
- On the configured Mac, double-click `remote-preview.command` and scan the QR code. Keep the terminal open and press Control+C to stop. Reopening the launcher displays the active code. The hostname stays fixed for browser saves, but each launch requires a fresh scan. Anyone with the full link can access that session.
- To issue a temporary link when starting a new preview, run `node tools/preview/remote.mjs --invite`. The link accepts visitors for 30 minutes. Guest access ends when the launcher stops or 24 hours after startup, whichever comes first. Share it privately.
- The remote launcher requires `cloudflared`, `qrencode` and a private tunnel token at `~/.cloudflared/proof-lab-preview.token` (mode 600). Never commit the token. The `proof-lab-preview` Worker uses `tools/preview/worker.mjs` with a `PREVIEW` VPC service binding to `127.0.0.1:8963` through the named tunnel. The QR display on port 8962 stays local. Deploy Worker changes separately from the static site.
- Both preview launchers reload the game after changes in `dist/`. Reload waits for gestures and validation to finish and pauses if saving progress fails. The published site still asks before refreshing.
- Run `node --test tests/*.mjs test-versions.mjs` for the full suite. The release workflow also calls `node test-versions.mjs` independently.
- After rebuilding the course, run `node tools/check-playthrough.mjs` for two complete playthroughs. It submits answers in main-first and directory order, checks every unlock, tries the alternative solutions and reloads both journals.
- With the optional `playwright` package and browser binaries installed, run `node tools/check-interactions.mjs chromium` and `node tools/check-interactions.mjs webkit`. Each run starts a loopback preview and an isolated player profile. Set `PROOF_BROWSER_PATH` to use a local browser executable.

## Runtime

| Path under dist/ | Responsibility |
| --- | --- |
| `index.html`, `game.js` | Load the course, start the session and connect layout and release observers |
| `core/` | Component definitions, proof graph, inference, validation and Lean preview |
| `course/` | Compile lessons, manage prerequisites and progress, read and write profiles |
| `board/` | Edit circuits, lay out cards, render ports and wires, handle gestures and run submissions |
| `ui/` | Map, missions, tray, dialogs, settings, notebook and action dispatch |
| `developer/` | On-demand curriculum and design review |
| `styles/`, `assets/` | Ordered stylesheets, fonts, illustrations and audio |
| `levels/` | Reference bank, including retired exercises needed to replay the original proofs |
| `generated/` | Downloadable configuration archive, Lean source and verification report |

Keep proof logic independent of player state. `course/session.js` owns the current task, board and undo history. `board/workspace.js` holds transient selections, gestures and camera state. Only the profile writer persists player data.

## Content and release

The [course builder](tools/course/route.mjs) combines the [reference bank](dist/levels/index.json) with the new [Foundations](tools/course/foundations.mjs) and [Arithmetic](tools/course/arithmetic.mjs) exercises. Each reference circuit expands into ordinary board nodes and links. Stamping writes the active course to `dist/generated/course.json`. The teaching order is specified in `tools/course/curriculum.mjs` and the stable task order and starting boards in `tools/course/pacing.mjs`. See the [level guide](docs/levels-guide.md) and [the proof format](docs/proof-ir.md).

- Edit the two new series in `tools/course/`. Edit reusable bank exercises and subsequent series in the individual JSON files. Preserve level and task IDs when moving files.
- Refresh the two downloads with `python3 -B tools/content/bundle.py` after stamping the playable course.
- Run the offline checks below after changing a level or a proof dependency.
- Run `node stamp.mjs`, review the pending changes in `dist/changelog.json`, then stamp again. Follow [AGENTS.md](AGENTS.md) for commit and push boundaries.

## Offline verification

The course and frontier use different versions of Lean and Mathlib. Prepare both pinned projects after a checkout or a dependency change. Let elan select the toolchain in each directory. See [the replay guide](docs/lean-replay.md) for source provenance, caches and the independent check.

```sh
lake exe cache get
lake build $(awk '/^import / && $2!="Mathlib" {print $2}' lean/Prelude.lean)
(
  cd lean/frontier
  lake exe mathlib/cache get
  lake build $(awk '/^import / {print $2}' Prelude.lean)
)
```

Run the following from the repository root after changing the levels or proof code.

```sh
node tools/verification/verify.mjs
node tools/verification/replay.mjs
node tools/verification/workshop.mjs
node stamp.mjs
python3 -B tools/content/bundle.py
npm test
node test-versions.mjs
```

For changes confined to `tools/course/` and the workshop verifier, start with `node tools/verification/workshop.mjs`. It only needs the root Lean toolchain and its standard library. If the shared JS translator changed, `node tools/verification/recheck-bank.mjs <verified-commit>` can reuse a past bank run only after checking all project inputs and verifying that regenerated graphs, Lean files and audit rows match the committed evidence. Any change in those proofs, levels or pinned dependencies requires a fresh bank run.

The verifier checks each reference, alternative, constant, trial and computation law. It audits the axiom dependencies and checks conditional statements in their declared context. The replay script uses con-leche to check the final closed term and its dependencies independently. Reuse the existing replay report when the frontier source, pins and replay script have not changed. The browser evaluates player submissions locally.

## Automatic publishing

A push to `main` runs the tests, stamps the published batch and stages a static site with `node tools/pages.mjs site` for publication to `gh-pages`. Each build loads modules, styles and course data under its own release digest. The root release manifest stays at a stable URL for update checks. The workflow requests a Pages build explicitly. The same workflow can be run again from Actions without creating a new game version.
