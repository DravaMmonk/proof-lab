-- The proof has the library statement itself, with no extra hypotheses.
example : RiemannHypothesis = (∀ s : ℂ, riemannZeta s = 0 →
    (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2) := rfl
example : RiemannHypothesis := q_s9_5_line_2_0_0

-- Walk kernel declarations, including opaque proof bodies. A graph of imports,
-- or the list of cards present in a lesson, would overstate actual dependencies.
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let finalProof := ``q_s9_5_line_2_0_0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut verified : NameSet := {}
  for root in finalProof :: referenceNames.erase finalProof do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut pending := [root]
    while let n :: more := pending do
      pending := more
      if seen.contains n then continue
      -- A previously audited subtree cannot add anything once every permitted
      -- axiom has actually been found in the current proof.
      if axioms.size == allowed.length && verified.contains n then continue
      seen := seen.insert n
      let some decl := env.find? n | throwError "Unknown dependency {n}"
      if decl.isAxiom then
        unless allowed.contains n do throwError "Unaudited dependency {n} in {root}"
        axioms := axioms.insert n
      for name in decl.getUsedConstantsAsSet do
        if !seen.contains name then pending := name :: pending
    IO.println s!"QED-AXIOMS {root} {axioms.toList}"
    for n in seen do verified := verified.insert n
    if root == finalProof then
      let required := [``New.eventually_primeRemainder_le_mul_rpow,
        ``New.LFunction_ne_zero_of_primeRemainder_le, ``TauCeti.riemannZeta_one_sub_eq_zero]
      let excluded := [`New.grh, `New.zeta_zeros_on_line, `riemannHypothesis, `q_s9_5_epsilon_2_0_0]
      for n in required do
        unless seen.contains n do throwError "Missing input {n}"
      for n in excluded do
        if seen.contains n then throwError "Unexpected shortcut {n}"
      IO.println s!"QED-TRACE {seen.size}"
      for n in required do IO.println s!"QED-INPUT {n}"
      for n in excluded do IO.println s!"QED-EXCLUDED {n}"
      for n in seen do
        if n.toString.startsWith "q_s9_5_" then IO.println s!"QED-STEP {n}"
