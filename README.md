# Proof Lab · 证明完毕

The game runs as native ES modules. Serve or publish the entire `dist/` directory over HTTP. It contains the editable application source and must be kept in version control. No bundler, server-side game logic, or browser-side Lean installation is required.

## Preview and test

Run commands from the repository root with Node.js 22.12 or later.

- Serve the static site with `python3 -m http.server 8000 --directory dist`.
- On macOS, open `preview.command` for local and LAN previews. The desktop and phone views use separate browser saves. For private remote access, point Tailscale Serve at `http://127.0.0.1:8961` and open `/phone` on the phone.
- On the configured Mac, double-click `remote-preview.command` and scan the QR code. Keep the terminal open and press Control+C to stop. Reopening the launcher displays the active code. The hostname stays fixed for browser saves, but each launch requires a fresh scan. Anyone with the full link can access that session.
- To issue a temporary link when starting a new preview, run `node tools/preview/remote.mjs --invite`. The link accepts visitors for 30 minutes. Guest access ends when the launcher stops or 24 hours after startup, whichever comes first. Share it privately.
- The remote launcher requires `cloudflared`, `qrencode` and a private tunnel token at `~/.cloudflared/proof-lab-preview.token` (mode 600). Never commit the token. The `proof-lab-preview` Worker uses `tools/preview/worker.mjs` with a `PREVIEW` VPC service binding to `127.0.0.1:8963` through the named tunnel. The QR display on port 8962 stays local. Deploy Worker changes separately from the static site.
- Both preview launchers reload the game after changes in `dist/`. Reload waits for gestures and validation to finish and pauses if saving progress fails. The published site still asks before refreshing.
- Run `node --test tests/*.mjs test-versions.mjs` for the full suite. The release workflow also calls `node test-versions.mjs` independently.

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
| `levels/` | Ordered course manifest and one JSON file per level, grouped by series |
| `generated/` | Downloadable configuration archive, Lean source and verification report |

Keep proof logic independent of player state. `course/session.js` owns the current task, board and undo history. `board/workspace.js` holds transient selections, gestures and camera state. Only the profile writer persists player data.

## Content and release

The stamp script, tests and verifier read [the level manifest](dist/levels/index.json). Stamping combines the listed levels into `dist/generated/course.json` for one browser request. Preserve level and task IDs when moving files. See [the level guide](docs/levels-guide.md) and [the proof format](docs/proof-ir.md).

- To update the downloadable archive from the current JSON and guide, run `python3 -B tools/content/bundle.py`.
- Edit the individual JSON files directly. They are authoritative for every series. Keep the manifest in prerequisite order. Packaging never regenerates or overwrites authored levels.
- Run the offline checks below after changing a level or a proof dependency.
- Run `node stamp.mjs`, review the pending changes in `dist/changelog.json`, then stamp again. Follow [AGENTS.md](AGENTS.md) for commit and push boundaries.

## Offline verification

Use the Lean version in `lean-toolchain` and the locked revisions in `lake-manifest.json`. [Mathlib](https://github.com/leanprover-community/mathlib4), [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) and [Riemann Hypothesis Lean](https://github.com/artifish26/riemann-hypothesis-lean) provide the imported mathematical results. An import supplies individual theorems. It makes no claim about every result in a library.

```sh
lake exe cache get
lake build $(awk '/^import / && $2!="Mathlib" {print $2}' lean/Prelude.lean)
lake env node tools/verification/verify.mjs
```

The first two commands prepare a new checkout or a changed dependency set. The last command checks each reference, alternative, constant and trial, including counterexamples. It also audits the transitive axioms of the resulting declarations. A conditional task binds its premises as parameters. Its conclusion only follows given those premises. The game checks player submissions locally, without invoking Lean.

## Automatic publishing

A push to `main` runs the tests, stamps the published batch and stages a static site with `node tools/pages.mjs site` for publication to `gh-pages`. Each build loads modules, styles and course data under its own release digest. The root release manifest stays at a stable URL for update checks. The workflow requests a Pages build explicitly. The same workflow can be run again from Actions without creating a new game version.
