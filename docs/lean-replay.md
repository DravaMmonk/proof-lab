# Proof Lab reference checks

Unpack into an empty directory. The archive contains a standalone standard library file and two independent Lean projects with their locked package revisions. It does not contain downloaded libraries, build products, or player submissions. Use Git, a POSIX shell, and [elan](https://github.com/leanprover/elan). Allow for substantial download, disk, memory, and build time on the first run. Let elan select each project's toolchain. Keep the included manifests unchanged.

## Foundations and Arithmetic workshops

Use the root Lean 4.32.2 toolchain in the extracted directory.

```sh
lean -j4 Workshop.lean
```

This file imports only Std. It includes the reference functions, their proof obligations on arbitrary inputs, the proof circuits, and the axiom reports. For example, `q_lab_digits_1_0_0_step` unfolds one recursive step at a positive integer. Its contract proves the relation to `Nat.log2`. The endpoint `q_s2_6_sqrt_2_0_0` has the same statement used by the course bank. Each file is checked independently.

## Course

In the extracted directory, run

```sh
lake exe cache get
lake build $(awk '/^import / && $2!="Mathlib" {print $2}' References.lean)
lake env lean -j4 References.lean
```

This project uses Lean 4.32.2 with Mathlib, [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/v4.32.2), and [Riemann Hypothesis Lean](https://github.com/artifish26/riemann-hypothesis-lean/tree/v0.3.0). Its last exercises compare statements, assess conditional arguments, and audit proof dependencies.

## Frontier

Use the nested project for the smoothed explicit formula, the Riemann–von Mangoldt count, and the last chapter. It pins Lean 4.38.0-rc2 and the [community edition of the formal proof](https://github.com/leanprover-community/riemann-hypothesis/tree/90056462036bae07b5ed614d7b705ab39f3d53fb), including its Tau Ceti dependency. Start in the extracted directory.

```sh
cd frontier
lake exe mathlib/cache get
lake build $(awk '/^import / {print $2}' Frontier.lean)
lake env lean -j4 -o Frontier.olean Frontier.lean
lake env con-leche --verified --jobs=4 --olean \
  --search-path="$PWD:$(lake env printenv LEAN_PATH)" \
  --constant=q_s9_5_line_2_0_0 Frontier
```

The imported projects are large. The two cache commands in this guide fetch Mathlib artifacts. Building the remaining imported modules from source can take considerable time. The [upstream cache notes](https://github.com/leanprover-community/riemann-hypothesis/blob/90056462036bae07b5ed614d7b705ab39f3d53fb/CACHE.md) describe the shared package caches.

## Reading the evidence

- Look up active levels with `proofWorkspace` equal to `workshop` in `workshop-check.json`. For all other levels use `verification.json`, which also retains the superseded bank exercises for reproducibility. Match by workspace, level, task and case together. The report rows identify the workspace, task, one-based case, reference targets, alternatives, and other checks. Generated Lean names use zero-based case and goal numbers. An unused candidate's certificate can have different axioms from the reference proof.
- Check each file against its `projects.*.sourceSHA256` using `shasum -a 256 Workshop.lean References.lean frontier/Frontier.lean` from the extracted directory. The wider input digests include authoring files and verifier code from the repository.
- The course prints Lean's axiom reports. The frontier project prints `QED-AXIOMS` for each reference using the checked environment, and emits the final proof's dependency count, required results, excluded shortcuts, and reachable course steps. To query any declaration separately, append a line such as `#print axioms q_s9_5_line_2_0_0` to a copy and check it with the same Lean toolchain.
- `q_s9_5_line_2_0_0` has type `RiemannHypothesis` with no hypotheses. The source checks the exact expansion of this proposition. It uses the published prime-remainder estimate and nonvanishing criterion. The proof of those external results is in the imported project. The last command independently checks the final constant and its dependencies. Compare the accepted count to `frontier-check.json`.
- The unsmoothed contour exercise and the spectral-model exercise explicitly bind assumptions. Their proofs establish implications. Conditional exercises, earlier equivalences, and the optional prime-counting reduction are outside the final proof's dependency chain. Passing an exercise in the browser checks the player's wiring locally.
