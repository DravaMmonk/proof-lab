namespace Q

abbrev Draft (P R : Prop) := (¬¬(P ∨ R)) → ¬P → ¬¬R

-- Both submissions elaborate. Only the first extracts a disjunction classically.
theorem draftA (P R : Prop) : Draft P R :=
  fun h hp hr => Or.elim (Classical.byContradiction h) hp hr
theorem draftB (P R : Prop) : Draft P R :=
  fun h hp hr => h (fun e => Or.elim e hp hr)
theorem sameProof {P : Prop} (u v : P) : u = v := rfl
theorem extractOr (P R : Prop) (h : ¬¬(P ∨ R)) : P ∨ R := Classical.byContradiction h

end Q
