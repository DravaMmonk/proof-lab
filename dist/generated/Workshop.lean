import Std

/- The workshop uses only Lean's standard library. The adapter
   declarations below state the same interfaces checked for the recursion
   and addition workshops in References.lean. All equations and all other
   external constants are checked here without any imported assumptions. -/
set_option autoImplicit false
set_option linter.unusedVariables false
-- Automated case simplification uses one set of rules across all truth tables.
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
set_option pp.universes false

def q_07_rec_iterate_0_0 (A : Type) (a : A) (f : A → A) : Nat → A :=
  Nat.rec (motive := fun _ => A) a (fun _ x => f x)

theorem q_s2_2_count_1_0_0_law2 (a : Nat) : a + 0 = a := Nat.add_zero a
theorem q_s2_2_count_1_0_0_law3 (a n : Nat) : a + Nat.succ n = Nat.succ (a + n) :=
  Nat.add_succ a n

theorem q_s2_2_addEq_1_0_0 (A : Type) [Add A] (a b c d : A) (h : a = b) (k : c = d) :
    a + c = b + d := by rw [h, k]
theorem q_s2_2_mulEq_1_0_0 (A : Type) [Mul A] (a b c d : A) (h : a = b) (k : c = d) :
    a * c = b * d := by rw [h, k]

theorem q_s2_1_pred_1_0_0_law2 : ∀ n : Nat, Nat.pred (Nat.succ n) = n := fun _ => rfl
theorem q_07_select_1_0_0_law1 : Bool.not true = false := rfl
theorem q_07_select_1_0_0_law2 : Bool.not false = true := rfl

namespace Q

theorem byBool (P : Bool → Prop) (a : P false) (b : P true) : ∀ x : Bool, P x :=
  Bool.rec (motive := P) a b

section Order
variable (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A]
open Std
theorem toMin (u v : A) (h : u ≤ v) : min u v = u :=
  le_antisymm min_le_left (le_min_iff.mpr ⟨le_refl u, h⟩)
theorem fromMin (u v : A) (h : min u v = u) : u ≤ v := by
  have le : min u v ≤ v := min_le_right
  rwa [h] at le
theorem minComm (u v : A) : min u v = min v u :=
  le_antisymm (le_min_iff.mpr ⟨min_le_right, min_le_left⟩)
              (le_min_iff.mpr ⟨min_le_right, min_le_left⟩)
theorem minAssoc (u v w : A) : min (min u v) w = min u (min v w) :=
  Std.Associative.assoc u v w
end Order

def earlier (z : Nat) (step : Nat → (Nat → Nat) → Nat) (n : Nat) : Nat :=
  if n = 0 then z else step n fun j => if _h : j < n then earlier z step j else 0
termination_by n

def mod2 (n : Nat) := n % 2
theorem halfLt (n : Nat) (h : 0 < n) : n / 2 < n := Nat.div_lt_self h (by decide)
theorem squareRem (x : Nat) : mod2 (x * x) = x % 2 := by
  unfold mod2
  rw [Nat.mul_mod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  cases h with
  | inl h => rw [h]
  | inr h => rw [h]

theorem doubleRem (n : Nat) : mod2 (2 * n) = 0 := by unfold mod2; omega
theorem divTwo (n : Nat) : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
theorem scale (n : Nat) : 2 * n * (2 * n) = 2 * (2 * (n * n)) := by grind
theorem cancel (m n : Nat) (h : 2 * m = 2 * n) : m = n := by omega

def Root (n : Nat) := ∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n)
theorem openRoot (n : Nat) (h : Root n) : ∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n) := h
theorem packRoot (n a : Nat) (p : 0 < n) (h : a * a = 2 * (n * n)) : Root n :=
  ⟨a, p, h⟩
theorem squarePos (u : Nat) (h : 0 < u) : 0 < u * u := Nat.mul_pos h h
theorem factorPos (u : Nat) (h : 0 < 2 * u) : 0 < u := by omega
theorem rootPos (u : Nat) (h : 0 < u * u) : 0 < u := Nat.pos_of_mul_pos_left h
theorem ltDouble (u : Nat) (h : 0 < u) : u < 2 * u := by omega
theorem squareLt (u v : Nat) (h : u * u < v * v) : u < v := by
  by_cases h' : v ≤ u
  · exact False.elim (Nat.not_le_of_lt h (Nat.mul_le_mul h' h'))
  · omega

abbrev frac (n d : Int) := Rat.divInt n d
abbrev den (a : Rat) := (a.den : Int)
theorem expand (x : Rat) : x = frac x.num (den x) := (Rat.num_divInt_den x).symm
theorem numNz (x : Rat) (h : x ≠ 0) : x.num ≠ 0 := fun he => h (Rat.num_eq_zero.mp he)
theorem denNz (x : Rat) : den x ≠ 0 := by unfold den; have := x.den_pos; omega
theorem toOne (a b : Int) (h : a = b) (p : b ≠ 0) : frac a b = 1 := h.symm ▸ Rat.divInt_self' p

def cast (k : Nat) : Rat := (k : Rat)
theorem two : 2 = cast 2 := rfl
theorem clear (x y : Rat) (k : Nat) (h : x * y = cast k) :
    Int.natAbs x.num * Int.natAbs y.num = k * (x.den * y.den) := by
  have hq : Rat.divInt x.num x.den * Rat.divInt y.num y.den = Rat.divInt k 1 := by
    rw [Rat.num_divInt_den, Rat.num_divInt_den, h, Rat.divInt_eq_div]
    rw [Rat.intCast_natCast, Rat.intCast_one, Rat.div_def, Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one]
    rfl
  rw [Rat.divInt_mul_divInt] at hq
  have hx : (x.den : Int) ≠ 0 := by have := x.den_pos; omega
  have hy : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  have hz := (Rat.divInt_eq_divInt_iff (Int.mul_ne_zero hx hy) (by decide)).mp hq
  have hn := congrArg Int.natAbs hz
  simpa [Int.natAbs_mul] using hn

end Q


-- lab-ledger / 1
noncomputable abbrev q_lab_ledger_1_0_s0 : Nat := 5
noncomputable abbrev q_lab_ledger_1_0_s1 : Nat := 2
noncomputable abbrev q_lab_ledger_1_0_s2 : Int := 2
noncomputable abbrev q_lab_ledger_1_0_s3 : Int := -2
noncomputable abbrev q_lab_ledger_1_0_s4 : Bool := true
noncomputable abbrev q_lab_ledger_1_0_s5 : Bool := false
noncomputable def q_lab_ledger_1_0_0 : Nat := 2
noncomputable def q_lab_ledger_1_0_1 : Int := -2
noncomputable def q_lab_ledger_1_0_2 : Bool := false
theorem q_lab_ledger_1_0_0_contract : ((q_lab_ledger_1_0_0) = 2) ∧ ((q_lab_ledger_1_0_1) = -2) ∧ ((q_lab_ledger_1_0_2) = false) := by
  unfold q_lab_ledger_1_0_0 q_lab_ledger_1_0_1 q_lab_ledger_1_0_2
  decide +kernel

-- lab-watch / 1
noncomputable def q_lab_watch_1_0_0 (x : Bool) (f : Bool → Bool) : Bool := f (f x)
theorem q_lab_watch_1_0_0_contract (x : Bool) (f : Bool → Bool) : ((q_lab_watch_1_0_0 x f) = (f (f x))) := by
  unfold q_lab_watch_1_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-callbacks / 1
noncomputable def q_lab_callbacks_1_0_0 (f : Bool → Bool) (g : Bool → Bool) : Bool → Bool := Function.comp f (Function.comp g f)
theorem q_lab_callbacks_1_0_0_contract (f : Bool → Bool) (g : Bool → Bool) (x : Bool) : (((q_lab_callbacks_1_0_0 f g) x) = (f (g (f x)))) := by
  unfold q_lab_callbacks_1_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_callbacks_1_0_alt_0 (f : Bool → Bool) (g : Bool → Bool) : Bool → Bool := fun (x : Bool) => f (g (f x))
theorem q_lab_callbacks_1_0_alt_0_contract (f : Bool → Bool) (g : Bool → Bool) (x : Bool) : (((q_lab_callbacks_1_0_alt_0 f g) x) = (f (g (f x)))) := by
  unfold q_lab_callbacks_1_0_alt_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-callbacks / 2
noncomputable def q_lab_callbacks_2_0_0 : (Bool → Bool) → Bool → Bool := fun (x : Bool → Bool) => fun _ => x true
theorem q_lab_callbacks_2_0_0_contract (h : Bool → Bool) (x : Bool) : (((q_lab_callbacks_2_0_0) h x) = (h true)) := by
  unfold q_lab_callbacks_2_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-again-twice / 1
noncomputable def q_lab_again_twice_1_0_0 (x : Bool) (f : Bool → Bool) : Bool := Function.comp f f x
theorem q_lab_again_twice_1_0_0_contract (x : Bool) (f : Bool → Bool) : ((q_lab_again_twice_1_0_0 x f) = (f (f x))) := by
  unfold q_lab_again_twice_1_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-claims / 1
noncomputable def q_lab_claims_1_0_0 (a : Prop) (b : Prop) : Prop := (a → b)
theorem q_lab_claims_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_claims_1_0_0 a b) ↔ (a → b)) := by
  unfold q_lab_claims_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-fixed-truth / 1
noncomputable def q_lab_fixed_truth_1_0_0 (b : Prop) : Prop := (b → b)
noncomputable def q_lab_fixed_truth_1_0_1 (b : Prop) : Prop := False
theorem q_lab_fixed_truth_1_0_0_contract (b : Prop) : ((q_lab_fixed_truth_1_0_0 b) ↔ (b → b)) ∧ (¬ (q_lab_fixed_truth_1_0_1 b)) := by
  unfold q_lab_fixed_truth_1_0_0 q_lab_fixed_truth_1_0_1
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_fixed_truth_1_0_alt_0 (b : Prop) : Prop := (False → b)
noncomputable def q_lab_fixed_truth_1_0_alt_1 (b : Prop) : Prop := False
theorem q_lab_fixed_truth_1_0_alt_0_contract (b : Prop) : ((q_lab_fixed_truth_1_0_alt_0 b) ↔ (b → b)) ∧ (¬ (q_lab_fixed_truth_1_0_alt_1 b)) := by
  unfold q_lab_fixed_truth_1_0_alt_0 q_lab_fixed_truth_1_0_alt_1
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-fixed-truth / 2
noncomputable def q_lab_fixed_truth_2_0_0 : Prop := (False → False)
theorem q_lab_fixed_truth_2_0_0_contract : ((q_lab_fixed_truth_2_0_0) ↔ true) := by
  unfold q_lab_fixed_truth_2_0_0
  decide +kernel

-- lab-denial / 1
noncomputable def q_lab_denial_1_0_0 (a : Prop) : Prop := (a → False)
theorem q_lab_denial_1_0_0_contract (a : Prop) : ((q_lab_denial_1_0_0 a) ↔ (¬ a)) := by
  unfold q_lab_denial_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-apply-evidence / 1
theorem q_lab_apply_evidence_1_0_0 (P Q R : Prop) (h : P) (f : P → Q) (g : Q → R) : Q := f h
theorem q_lab_apply_evidence_1_0_1 (P Q R : Prop) (h : P) (f : P → Q) (g : Q → R) : R := g (f h)

-- lab-assume / 1
theorem q_lab_assume_1_0_0 (P Q R : Prop) (h : P) (f : Q → P → R) : Q → R := fun (h₂ : Q) => f h₂ h

-- lab-deny-proof / 1
theorem q_lab_deny_proof_1_0_0 (P Q : Prop) (nq : Q → False) (f : P → Q) : P → False := Function.comp nq f
theorem q_lab_deny_proof_1_0_alt_0 (P Q : Prop) (nq : Q → False) (f : P → Q) : P → False := fun (h : P) => nq (f h)

-- lab-deny-proof / 2
theorem q_lab_deny_proof_2_0_0 (P Q : Prop) : (P → Q) → (Q → False) → P → False := fun (h : P → Q) => fun (h₂ : Q → False) => Function.comp h₂ h

-- lab-broken-promise / 1
noncomputable def q_lab_broken_promise_1_0_0 (a : Prop) (b : Prop) : Prop := (¬ ((a → b)))
theorem q_lab_broken_promise_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_broken_promise_1_0_0 a b) ↔ (¬ (a → b))) := by
  unfold q_lab_broken_promise_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-broken-promise / 2
theorem q_lab_broken_promise_2_0_0 (P Q : Prop) (bad : (P → Q) → False) : Q → False := fun (h : Q) => bad (fun _ => h)

-- lab-both / 1
noncomputable def q_lab_both_1_0_0 (a : Prop) (b : Prop) : Prop := (a ∧ b)
theorem q_lab_both_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_both_1_0_0 a b) ↔ (a ∧ b)) := by
  unfold q_lab_both_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-either / 1
noncomputable def q_lab_either_1_0_0 (a : Prop) (b : Prop) : Prop := (a ∨ b)
noncomputable def q_lab_either_1_0_1 (a : Prop) (b : Prop) : Prop := (a ∧ b)
theorem q_lab_either_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_either_1_0_0 a b) ↔ (a ∨ b)) ∧ ((q_lab_either_1_0_1 a b) ↔ (a ∧ b)) := by
  unfold q_lab_either_1_0_0 q_lab_either_1_0_1
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-access / 1
noncomputable def q_lab_access_1_0_0 (a : Prop) (b : Prop) (c : Prop) : Prop := (((a ∨ b)) ∧ c)
theorem q_lab_access_1_0_0_contract (a : Prop) (b : Prop) (c : Prop) : ((q_lab_access_1_0_0 a b c) ↔ ((a ∨ b) ∧ c)) := by
  unfold q_lab_access_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-access / 2
noncomputable def q_lab_access_2_0_0 (a : Prop) (b : Prop) (c : Prop) : Prop := (a ∨ ((b ∧ c)))
theorem q_lab_access_2_0_0_contract (a : Prop) (b : Prop) (c : Prop) : ((q_lab_access_2_0_0 a b c) ↔ (a ∨ (b ∧ c))) := by
  unfold q_lab_access_2_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-negative-chain / 1
theorem q_lab_negative_chain_1_0_0 (P Q R : Prop) (f : P → Q) (g : Q → R) (nr : R → False) : P → False := q_lab_deny_proof_2_0_0 _ _ (Function.comp g f) (nr)
theorem q_lab_negative_chain_1_0_alt_0 (P Q R : Prop) (f : P → Q) (g : Q → R) (nr : R → False) : P → False := q_lab_deny_proof_2_0_0 _ _ (f) (q_lab_deny_proof_2_0_0 _ _ (g) (nr))

-- lab-negative-chain / 2
theorem q_lab_negative_chain_2_0_0 (P Q R : Prop) (f : P → Q) (g : P → R) (h : R ∧ Q → False) : P → False := q_lab_deny_proof_2_0_0 _ _ (fun (h₂ : P) => And.intro (g h₂) (f h₂)) (h)
theorem q_lab_negative_chain_2_0_alt_0 (P Q R : Prop) (f : P → Q) (g : P → R) (h : R ∧ Q → False) : P → False := fun (h₂ : P) => h (And.intro (g h₂) (f h₂))

-- lab-again-promise / 1
noncomputable def q_lab_again_promise_1_0_0 (a : Prop) (b : Prop) : Prop := (((¬ a)) ∨ b)
theorem q_lab_again_promise_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_again_promise_1_0_0 a b) ↔ (a → b)) := by
  unfold q_lab_again_promise_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-iff-directions / 1
theorem q_lab_iff_directions_1_0_0 (P Q : Prop) (h : (P → Q) ∧ (Q → P)) (q : Q) : P := And.right h q

-- lab-iff-directions / 2
theorem q_lab_iff_directions_2_0_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) (k : (Q → R) ∧ (R → Q)) : (P → R) ∧ (R → P) := And.intro (Function.comp (And.left k) (And.left h)) (Function.comp (And.right h) (And.right k))
theorem q_lab_iff_directions_2_0_alt_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) (k : (Q → R) ∧ (R → Q)) : (P → R) ∧ (R → P) := And.intro (fun (h₂ : P) => And.left k (And.left h h₂)) (fun (h₃ : R) => And.right h (And.right k h₃))

-- lab-fault / 1
noncomputable def q_lab_fault_1_0_0 : Prop := False
noncomputable def q_lab_fault_1_0_1 : Prop := True
theorem q_lab_fault_1_0_0_contract : ((q_lab_fault_1_0_0) → (q_lab_fault_1_0_1)) ∧ (¬ ((q_lab_fault_1_0_1) → (q_lab_fault_1_0_0))) := by
  unfold q_lab_fault_1_0_0 q_lab_fault_1_0_1
  decide +kernel
noncomputable def q_lab_fault_1_0_alt_0 : Prop := False
noncomputable def q_lab_fault_1_0_alt_1 : Prop := (¬ False)
theorem q_lab_fault_1_0_alt_0_contract : ((q_lab_fault_1_0_alt_0) → (q_lab_fault_1_0_alt_1)) ∧ (¬ ((q_lab_fault_1_0_alt_1) → (q_lab_fault_1_0_alt_0))) := by
  unfold q_lab_fault_1_0_alt_0 q_lab_fault_1_0_alt_1
  decide +kernel

-- lab-fault / 2
theorem q_lab_fault_2_0_0 (P Q R : Prop) (h : P ∨ Q) (u : P → R → False) (v : Q → R → False) : R → False := (fun z₀ => Or.elim z₀ u v) h

-- lab-fault / 3
noncomputable def q_lab_fault_3_0_0 (a : Prop) (b : Prop) : Prop := (((a → False)) → b)
theorem q_lab_fault_3_0_0_contract (a : Prop) (b : Prop) : ((q_lab_fault_3_0_0 a b) ↔ (a ∨ b)) := by
  unfold q_lab_fault_3_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_fault_3_0_alt_0 (a : Prop) (b : Prop) : Prop := (((a → b)) → b)
theorem q_lab_fault_3_0_alt_0_contract (a : Prop) (b : Prop) : ((q_lab_fault_3_0_alt_0 a b) ↔ (a ∨ b)) := by
  unfold q_lab_fault_3_0_alt_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-fault / 4
theorem q_lab_fault_4_0_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) (k : (R → Q) ∧ (Q → R)) : (P → R) ∧ (R → P) := q_lab_iff_directions_2_0_0 _ _ _ h (And.intro (And.right k) (And.left k))

-- lab-equiv / 1
noncomputable def q_lab_equiv_1_0_0 (a : Prop) (b : Prop) : Prop := (((a → b)) ∧ ((b → a)))
theorem q_lab_equiv_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_equiv_1_0_0 a b) ↔ (a ↔ b)) := by
  unfold q_lab_equiv_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_equiv_1_0_alt_0 (a : Prop) (b : Prop) : Prop := (((a ∧ b)) ∨ ((((¬ a)) ∧ ((¬ b)))))
theorem q_lab_equiv_1_0_alt_0_contract (a : Prop) (b : Prop) : ((q_lab_equiv_1_0_alt_0 a b) ↔ (a ↔ b)) := by
  unfold q_lab_equiv_1_0_alt_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-ranges / 1
noncomputable def q_lab_ranges_1_0_0 (s : Bool → Prop) : Prop := (((∃ b₀ : Bool, (s) b₀)) ∧ ((¬ ((∀ b₀ : Bool, (s) b₀)))))
theorem q_lab_ranges_1_0_0_contract (s : Bool → Prop) : ((q_lab_ranges_1_0_0 s) ↔ (¬ ((s false) ↔ (s true)))) := by
  unfold q_lab_ranges_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-depend / 1
noncomputable def q_lab_depend_1_0_0 : Bool → Bool → Prop := fun (x : Bool) => fun (x₂ : Bool) => (x = x₂)
theorem q_lab_depend_1_0_0_contract : (((q_lab_depend_1_0_0) false false) ∨ ((q_lab_depend_1_0_0) false true)) ∧ (¬ (((q_lab_depend_1_0_0) false false) ∧ ((q_lab_depend_1_0_0) true false))) ∧ (((q_lab_depend_1_0_0) true false) ∨ ((q_lab_depend_1_0_0) true true)) ∧ (¬ (((q_lab_depend_1_0_0) false true) ∧ ((q_lab_depend_1_0_0) true true))) := by
  unfold q_lab_depend_1_0_0
  decide +kernel

-- lab-depend / 2
theorem q_lab_depend_2_0_0 (A B : Type) (R : A → B → Prop) (h : ∃ y : B, ∀ x : A, R x y) : ∀ x : A, ∃ y : B, R x y := fun (x : A) => Exists.elim h (fun (x₂ : B) => fun (h₂ : ∀ x : A, R x x₂) => Exists.intro x₂ (h₂ x))

-- lab-collapse / 1
noncomputable def q_lab_collapse_1_0_0 : Bool → Bool := fun _ => false
noncomputable def q_lab_collapse_1_0_1 : Bool := false
noncomputable def q_lab_collapse_1_0_2 : Bool := true
theorem q_lab_collapse_1_0_0_contract : ((q_lab_collapse_1_0_1) ≠ (q_lab_collapse_1_0_2)) ∧ (((q_lab_collapse_1_0_0) (q_lab_collapse_1_0_2)) = ((q_lab_collapse_1_0_0) (q_lab_collapse_1_0_1))) := by
  unfold q_lab_collapse_1_0_0 q_lab_collapse_1_0_1 q_lab_collapse_1_0_2
  decide +kernel

-- lab-retract / 1
theorem q_lab_retract_1_0_0 (A B : Type) (f : A → B) (g : B → A) (x : A) (y : A) (r : ∀ z : A, g (f z) = z) (h : f x = f y) : x = y := Eq.trans (Eq.symm (r x)) (Eq.trans (congrArg g h) (r y))

-- lab-retract / 2
theorem q_lab_retract_2_0_0 (A : Type) (f : A → A) (g : A → A) (ff : ∀ x : A, f (f x) = x) (gg : ∀ x : A, g (g x) = x) (swap : ∀ x : A, f (g x) = g (f x)) : ∀ y : A, f (g (f (g y))) = y := fun (x : A) => Eq.trans (congrArg f (Eq.symm (swap (g x)))) (Eq.trans (ff (g (g x))) (gg x))
theorem q_lab_retract_2_0_alt_0 (A : Type) (f : A → A) (g : A → A) (ff : ∀ x : A, f (f x) = x) (gg : ∀ x : A, g (g x) = x) (swap : ∀ x : A, f (g x) = g (f x)) : ∀ y : A, f (g (f (g y))) = y := fun (x : A) => Eq.trans (congrArg f (congrArg g (swap x))) (Eq.trans (congrArg f (gg (f x))) (ff x))

-- lab-again-reading / 1
theorem q_lab_again_reading_1_0_0 (A B : Type) (a b c : A) (h : a = b) (k : c = b) (f : A → B) : f a = f c := congrArg f (Eq.trans h (Eq.symm k))
theorem q_lab_again_reading_1_0_alt_0 (A B : Type) (a b c : A) (h : a = b) (k : c = b) (f : A → B) : f a = f c := Eq.trans (congrArg f h) (Eq.symm (congrArg f k))

-- lab-logic-boundary / 1
noncomputable def q_lab_logic_boundary_1_0_0 (a : Prop) (b : Prop) : Prop := ((a → b) ∧ (b → a))
noncomputable def q_lab_logic_boundary_1_0_1 (a : Prop) (b : Prop) : Prop := (¬ (((a → b) ∧ (b → a))))
theorem q_lab_logic_boundary_1_0_0_contract (a : Prop) (b : Prop) : (¬ ((q_lab_logic_boundary_1_0_0 a b) ∧ (q_lab_logic_boundary_1_0_1 a b))) ∧ ((q_lab_logic_boundary_1_0_0 a b) ∨ (q_lab_logic_boundary_1_0_1 a b)) ∧ (a → ((q_lab_logic_boundary_1_0_0 a b) ↔ b)) ∧ ((¬ a) → ((q_lab_logic_boundary_1_0_1 a b) ↔ b)) := by
  unfold q_lab_logic_boundary_1_0_0 q_lab_logic_boundary_1_0_1
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-logic-boundary / 2
theorem q_lab_logic_boundary_2_0_0 (P Q : Prop) (k : (P → Q) → P) : P := Classical.byContradiction (fun (h : P → False) => h (k (fun (h₂ : P) => False.elim (h h₂))))

-- lab-outside / 1
noncomputable def q_lab_outside_1_0_0 (a : Bool → Prop) (b : Bool → Prop) : Bool → Prop := fun (x : Bool) => ((a x) ∧ ((¬ (b x))))
theorem q_lab_outside_1_0_0_contract (a : Bool → Prop) (b : Bool → Prop) (x : Bool) : (((q_lab_outside_1_0_0 a b) x) ↔ ((a x) ∧ (¬ (b x)))) := by
  unfold q_lab_outside_1_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-included / 1
noncomputable def q_lab_included_1_0_0 (a : Bool → Prop) (b : Bool → Prop) : Prop := (¬ ((∃ b₀ : Bool, (((fun b₀ => (a) b₀ ∧ ¬ (b) b₀))) b₀)))
theorem q_lab_included_1_0_0_contract (a : Bool → Prop) (b : Bool → Prop) : ((q_lab_included_1_0_0 a b) ↔ (((a false) → (b false)) ∧ ((a true) → (b true)))) := by
  unfold q_lab_included_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_included_1_0_alt_0 (a : Bool → Prop) (b : Bool → Prop) : Prop := (∀ b₀ : Bool, ((fun (x : Bool) => ((a x) → (b x)))) b₀)
theorem q_lab_included_1_0_alt_0_contract (a : Bool → Prop) (b : Bool → Prop) : ((q_lab_included_1_0_alt_0 a b) ↔ (((a false) → (b false)) ∧ ((a true) → (b true)))) := by
  unfold q_lab_included_1_0_alt_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-image / 1
noncomputable def q_lab_image_1_0_0 (a : Bool → Prop) (b : Bool → Prop) (f : Bool → Bool) : Prop := (∀ b₀ : Bool, (a) b₀ → ((Function.comp b f)) b₀)
theorem q_lab_image_1_0_0_contract (a : Bool → Prop) (b : Bool → Prop) (f : Bool → Bool) : ((q_lab_image_1_0_0 a b f) ↔ (((a false) → (b (f false))) ∧ ((a true) → (b (f true))))) := by
  unfold q_lab_image_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-image / 2
noncomputable def q_lab_image_2_0_0 (s : Bool → Prop) (f : Bool → Bool) : Bool → Prop := fun (x : Bool) => (∃ b₀ : Bool, ((fun (x₂ : Bool) => ((s x₂) ∧ (((f x₂) = x))))) b₀)
theorem q_lab_image_2_0_0_contract (s : Bool → Prop) (f : Bool → Bool) (y : Bool) : (((q_lab_image_2_0_0 s f) y) ↔ (((s false) ∧ ((f false) = y)) ∨ ((s true) ∧ ((f true) = y)))) := by
  unfold q_lab_image_2_0_0
  cases y <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-fibres / 3
noncomputable def q_lab_fibres_3_0_0 (f : Bool → Bool) (s : Bool → Prop) : Bool → Prop := fun (x : Bool) => (∀ b₀ : Bool, ((fun (x₂ : Bool) => ((f x₂) = x))) b₀ → (s) b₀)
theorem q_lab_fibres_3_0_0_contract (f : Bool → Bool) (s : Bool → Prop) (y : Bool) : (((q_lab_fibres_3_0_0 f s) y) ↔ ((((f false) = y) → (s false)) ∧ (((f true) = y) → (s true)))) := by
  unfold q_lab_fibres_3_0_0
  cases y <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_fibres_3_0_alt_0 (f : Bool → Bool) (s : Bool → Prop) : Bool → Prop := fun (x : Bool) => (¬ ((∃ b₀ : Bool, ((fun (x₂ : Bool) => ((((f x₂) = x)) ∧ ((¬ (s x₂)))))) b₀)))
theorem q_lab_fibres_3_0_alt_0_contract (f : Bool → Bool) (s : Bool → Prop) (y : Bool) : (((q_lab_fibres_3_0_alt_0 f s) y) ↔ ((((f false) = y) → (s false)) ∧ (((f true) = y) → (s true)))) := by
  unfold q_lab_fibres_3_0_alt_0
  cases y <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-fibres / 1
noncomputable def q_lab_fibres_1_0_0 (f : Bool → Bool) (s : Bool → Prop) (t : Bool → Prop) : Bool → Prop := Function.comp (fun (x : Bool) => (¬ ((((s x) → (t x)) ∧ ((t x) → (s x)))))) f
theorem q_lab_fibres_1_0_0_contract (f : Bool → Bool) (s : Bool → Prop) (t : Bool → Prop) (x : Bool) : (((q_lab_fibres_1_0_0 f s t) x) ↔ (¬ ((s (f x)) ↔ (t (f x))))) := by
  unfold q_lab_fibres_1_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_fibres_1_0_alt_0 (f : Bool → Bool) (s : Bool → Prop) (t : Bool → Prop) : Bool → Prop := fun (x : Bool) => (((fun b₀ => (s) b₀ ∧ ¬ (t) b₀) (f x)) ∨ ((fun b₀ => (t) b₀ ∧ ¬ (s) b₀) (f x)))
theorem q_lab_fibres_1_0_alt_0_contract (f : Bool → Bool) (s : Bool → Prop) (t : Bool → Prop) (x : Bool) : (((q_lab_fibres_1_0_alt_0 f s t) x) ↔ (¬ ((s (f x)) ↔ (t (f x))))) := by
  unfold q_lab_fibres_1_0_alt_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-fibres / 2
noncomputable def q_lab_fibres_2_0_0 (f : Bool → Bool) (s : Bool → Prop) : Prop := (∀ b₀ : Bool, ((fun (x : Bool) => (∀ b₀ : Bool, ((fun (x₂ : Bool) => ((((f x) = (f x₂))) → ((((s x) → (s x₂)) ∧ ((s x₂) → (s x))))))) b₀))) b₀)
theorem q_lab_fibres_2_0_0_contract (f : Bool → Bool) (s : Bool → Prop) : ((q_lab_fibres_2_0_0 f s) ↔ (((f false) = (f true)) → ((s false) ↔ (s true)))) := by
  unfold q_lab_fibres_2_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-different / 1
noncomputable def q_lab_different_1_0_0 (a : Bool) (b : Bool) : Bool := Bool.and (Bool.or a b) (Bool.not (Bool.and a b))
theorem q_lab_different_1_0_0_contract (a : Bool) (b : Bool) : ((q_lab_different_1_0_0 a b) ↔ (¬ (a ↔ b))) := by
  unfold q_lab_different_1_0_0
  cases a <;> cases b <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_different_1_0_alt_0 (a : Bool) (b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b (Bool.not b) a
theorem q_lab_different_1_0_alt_0_contract (a : Bool) (b : Bool) : ((q_lab_different_1_0_alt_0 a b) ↔ (¬ (a ↔ b))) := by
  unfold q_lab_different_1_0_alt_0
  cases a <;> cases b <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-switch-proof / 1
noncomputable def q_lab_switch_proof_1_0_0 (a : Bool) : Bool → Prop := fun (x : Bool) => (¬ ((x = a)))
theorem q_lab_switch_proof_1_0_0_contract (a : Bool) (b : Bool) : (((q_lab_switch_proof_1_0_0 a) b) ↔ (a ≠ b)) := by
  unfold q_lab_switch_proof_1_0_0
  cases a <;> cases b <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-switch-proof / 2
noncomputable abbrev q_lab_switch_proof_2_0_law_lab_switch_proof_2_s0 : ∀ P : Bool → Prop, P false → P true → ∀ b : Bool, P b := Q.byBool
theorem q_lab_switch_proof_2_0_0 : ∀ b : Bool, Bool.not (Bool.not b) = b := (show ∀ P : Bool → Prop, P false → P true → ∀ b : Bool, P b from Q.byBool) (fun (x : Bool) => ((Bool.not (Bool.not x)) = x)) (Eq.rec (motive := fun w _ => Bool.not w = false) q_07_select_1_0_0_law1 (Eq.symm q_07_select_1_0_0_law2)) (Eq.rec (motive := fun w _ => Bool.not w = true) q_07_select_1_0_0_law2 (Eq.symm q_07_select_1_0_0_law1))

-- lab-carry / 1
noncomputable def q_lab_carry_1_0_0 (a : Bool) (b : Bool) (c : Bool) : Bool := (Bool.xor ((Bool.xor a b)) c)
noncomputable def q_lab_carry_1_0_1 (a : Bool) (b : Bool) (c : Bool) : Bool := Bool.or (Bool.and a b) (Bool.and ((Bool.xor a b)) c)
theorem q_lab_carry_1_0_0_contract (a : Bool) (b : Bool) (c : Bool) : ((q_lab_carry_1_0_0 a b c) ↔ (¬ (a ↔ (¬ (b ↔ c))))) ∧ ((q_lab_carry_1_0_1 a b c) ↔ ((a ∧ b) ∨ (c ∧ (a ∨ b)))) := by
  unfold q_lab_carry_1_0_0 q_lab_carry_1_0_1
  cases a <;> cases b <;> cases c <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-memory / 1
noncomputable def q_lab_memory_1_0_0 : Nat → Bool := q_07_rec_iterate_0_0 _ true (fun (x : Bool) => Bool.not x)
theorem q_lab_memory_1_0_0_start : q_lab_memory_1_0_0 0 = true := rfl
theorem q_lab_memory_1_0_0_step (n : Nat) : q_lab_memory_1_0_0 (Nat.succ n) = (Bool.not (q_lab_memory_1_0_0 n)) := rfl
theorem q_lab_memory_1_0_0_contract (n : Nat) : q_lab_memory_1_0_0 n = (n % 2 == 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q_lab_memory_1_0_0_step, ih]
    apply Bool.eq_iff_iff.mpr; simp; omega
noncomputable def q_lab_memory_1_0_alt_0 : Nat → Bool := Nat.rec (motive := fun _ => Bool) true (fun (x : Nat) => fun (x₂ : Bool) => Bool.not x₂)
theorem q_lab_memory_1_0_alt_0_start : q_lab_memory_1_0_alt_0 0 = true := rfl
theorem q_lab_memory_1_0_alt_0_step (n : Nat) : q_lab_memory_1_0_alt_0 (Nat.succ n) = (Bool.not (q_lab_memory_1_0_alt_0 n)) := rfl
theorem q_lab_memory_1_0_alt_0_contract (n : Nat) : q_lab_memory_1_0_alt_0 n = (n % 2 == 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q_lab_memory_1_0_alt_0_step, ih]
    apply Bool.eq_iff_iff.mpr; simp; omega

-- lab-principle / 1
theorem q_lab_principle_1_0_0 : ∀ P : Nat → Prop, P 0 → (∀ n : Nat, P n → P (Nat.succ n)) → ∀ n : Nat, P n := fun (x : Nat → Prop) => fun (h : x 0) => fun (h₂ : ∀ n : Nat, x n → x (Nat.succ n)) => Nat.rec (motive := x) h h₂

-- lab-mutual / 1
theorem q_lab_mutual_1_0_0 (p : Nat → Prop) (q : Nat → Prop) (m : Nat) (n : Nat) (a : p 0) (b : q 0) (f : ∀ i : Nat, p i → q (Nat.succ i)) (g : ∀ i : Nat, q i → p (Nat.succ i)) : p m ∧ q n := And.intro (And.left (q_lab_principle_1_0_0 (fun (x : Nat) => ((p x) ∧ (q x))) (And.intro a b) (fun (x₂ : Nat) => fun (h : p x₂ ∧ q x₂) => And.intro (g x₂ (And.right h)) (f x₂ (And.left h))) m)) (And.right (q_lab_principle_1_0_0 (fun (x : Nat) => ((p x) ∧ (q x))) (And.intro a b) (fun (x₂ : Nat) => fun (h : p x₂ ∧ q x₂) => And.intro (g x₂ (And.right h)) (f x₂ (And.left h))) n))
theorem q_lab_mutual_1_0_alt_0 (p : Nat → Prop) (q : Nat → Prop) (m : Nat) (n : Nat) (a : p 0) (b : q 0) (f : ∀ i : Nat, p i → q (Nat.succ i)) (g : ∀ i : Nat, q i → p (Nat.succ i)) : p m ∧ q n := And.intro (And.left (Nat.rec (motive := (fun n : Nat => p n ∧ q n)) (And.intro a b) (fun (x : Nat) => fun (h : p x ∧ q x) => And.intro (g x (And.right h)) (f x (And.left h))) m)) (And.right (Nat.rec (motive := (fun n : Nat => p n ∧ q n)) (And.intro a b) (fun (x : Nat) => fun (h : p x ∧ q x) => And.intro (g x (And.right h)) (f x (And.left h))) n))

-- lab-edge / 2
noncomputable def q_lab_edge_2_0_0 : Nat := (0 : Nat)
theorem q_lab_edge_2_0_0_contract : ((Nat.succ ((q_lab_edge_2_0_0) - 1)) ≠ (q_lab_edge_2_0_0)) := by
  unfold q_lab_edge_2_0_0
  decide +kernel

-- lab-edge / 1
noncomputable def q_lab_edge_1_0_0 (n : Nat) : Nat := Nat.succ (Nat.pred n)
noncomputable def q_lab_edge_1_0_1 (n : Nat) : Nat := Nat.pred (Nat.succ n)
theorem q_lab_edge_1_0_0_contract (n : Nat) : ((q_lab_edge_1_0_0 n) = (max 1 n)) ∧ ((q_lab_edge_1_0_1 n) = n) := by
  unfold q_lab_edge_1_0_0 q_lab_edge_1_0_1
  cases n <;> simp <;> omega

-- lab-staircase / 1
noncomputable def q_lab_staircase_1_0_0 : Nat → Nat := q_07_rec_iterate_0_0 _ 1 (fun (x : Nat) => Nat.succ (Nat.succ x))
theorem q_lab_staircase_1_0_0_start : q_lab_staircase_1_0_0 0 = 1 := rfl
theorem q_lab_staircase_1_0_0_step (n : Nat) : q_lab_staircase_1_0_0 (Nat.succ n) = ((q_lab_staircase_1_0_0 n) + 2) := rfl
theorem q_lab_staircase_1_0_0_contract (n : Nat) : q_lab_staircase_1_0_0 n = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q_lab_staircase_1_0_0_step, ih]
    omega

-- lab-staircase / 2
noncomputable def q_lab_staircase_2_0_0 (n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.succ n) n ((n % 2 == 0))
theorem q_lab_staircase_2_0_0_contract (n : Nat) : (n ≤ (q_lab_staircase_2_0_0 n)) ∧ ((q_lab_staircase_2_0_0 n) ≤ (1 + n)) ∧ ((q_lab_staircase_2_0_0 n) % 2 == 0) := by
  unfold q_lab_staircase_2_0_0
  cases h : (n % 2 == 0) <;> simp at h ⊢ <;> omega

-- lab-successor / 1
noncomputable abbrev q_lab_successor_1_0_s0 : Nat → Nat := Nat.pred
theorem q_lab_successor_1_0_0 : ∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n := fun (x : Nat) => fun (x₂ : Nat) => fun (h : Nat.succ x = Nat.succ x₂) => Eq.trans (Eq.trans (Eq.symm (q_s2_1_pred_1_0_0_law2 x)) (congrArg Nat.pred h)) (q_s2_1_pred_1_0_0_law2 x₂)

-- lab-successor / 2
noncomputable abbrev q_lab_successor_2_0_law_lab_successor_2_s0 : ∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n := q_lab_successor_1_0_0
noncomputable abbrev q_lab_successor_2_0_law_lab_successor_2_s1 : ∀ n : Nat, Nat.succ n = 0 → False := Nat.succ_ne_zero
theorem q_lab_successor_2_0_0 : ∀ n : Nat, Nat.succ 0 = Nat.succ (Nat.succ n) → False := fun (x : Nat) => fun (h : Nat.succ 0 = Nat.succ (Nat.succ x)) => (show ∀ n : Nat, Nat.succ n = 0 → False from Nat.succ_ne_zero) x (Eq.symm ((show ∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n from q_lab_successor_1_0_0) ((0 : Nat)) (Nat.succ x) h))

-- lab-join / 1
noncomputable def q_lab_join_1_0_0 (a : Nat) : Nat := (a + a)
theorem q_lab_join_1_0_0_contract (a : Nat) : ((q_lab_join_1_0_0 a) = (a + a)) := by
  unfold q_lab_join_1_0_0
  grind

-- lab-left-zero / 1
noncomputable abbrev q_lab_left_zero_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_left_zero_1_0_0 : ∀ n : Nat, 0 + n = n := Nat.rec (motive := (fun n : Nat => 0 + n = n)) (q_s2_2_count_1_0_0_law2 ((0 : Nat))) (fun (x : Nat) => fun (h : 0 + x = x) => Eq.trans (q_s2_2_count_1_0_0_law3 ((0 : Nat)) x) (congrArg Nat.succ h))

-- lab-shift / 1
noncomputable abbrev q_lab_shift_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_shift_1_0_0 : ∀ m : Nat, ∀ n : Nat, Nat.succ m + n = Nat.succ (m + n) := fun (x : Nat) => Nat.rec (motive := (fun n : Nat => Nat.succ x + n = Nat.succ (x + n))) (Eq.trans (q_s2_2_count_1_0_0_law2 (Nat.succ x)) (Eq.symm (congrArg Nat.succ (q_s2_2_count_1_0_0_law2 x)))) (fun (x₂ : Nat) => fun (h : Nat.succ x + x₂ = Nat.succ (x + x₂)) => Eq.trans (Eq.trans (q_s2_2_count_1_0_0_law3 (Nat.succ x) x₂) (congrArg Nat.succ h)) (Eq.symm (congrArg Nat.succ (q_s2_2_count_1_0_0_law3 x x₂))))

-- lab-swap / 1
noncomputable abbrev q_lab_swap_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_swap_1_0_0 : ∀ a : Nat, ∀ b : Nat, a + b = b + a := fun (x : Nat) => Nat.rec (motive := (fun b : Nat => x + b = b + x)) (Eq.trans (q_s2_2_count_1_0_0_law2 x) (Eq.symm (q_lab_left_zero_1_0_0 x))) (fun (x₂ : Nat) => fun (h : x + x₂ = x₂ + x) => Eq.trans (Eq.trans (q_s2_2_count_1_0_0_law3 x x₂) (congrArg Nat.succ h)) (Eq.symm (q_lab_shift_1_0_0 x₂ x)))

-- lab-cancel / 1
theorem q_lab_cancel_1_0_0 : ∀ b : Nat, ∀ c : Nat, ∀ a : Nat, a + b = a + c → b = c := fun (x : Nat) => fun (x₂ : Nat) => Nat.rec (motive := (fun a : Nat => a + x = a + x₂ → x = x₂)) (fun (h : 0 + x = 0 + x₂) => Eq.trans (Eq.trans (Eq.symm (q_lab_left_zero_1_0_0 x)) h) (q_lab_left_zero_1_0_0 x₂)) (fun (x₄ : Nat) => fun (h₂ : x₄ + x = x₄ + x₂ → x = x₂) => fun (h₃ : Nat.succ x₄ + x = Nat.succ x₄ + x₂) => h₂ (q_lab_successor_1_0_0 ((x₄ + x)) ((x₄ + x₂)) (Eq.trans (Eq.trans (Eq.symm (q_lab_shift_1_0_0 x₄ x)) h₃) (q_lab_shift_1_0_0 x₄ x₂))))

-- lab-nest / 1
noncomputable abbrev q_lab_nest_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_nest_1_0_0 : ∀ a : Nat, ∀ b : Nat, ∀ c : Nat, a + b + c = a + (b + c) := fun (x : Nat) => fun (x₂ : Nat) => Nat.rec (motive := (fun c : Nat => x + x₂ + c = x + (x₂ + c))) (Eq.trans (q_s2_2_count_1_0_0_law2 ((x + x₂))) (Eq.symm (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl x) (q_s2_2_count_1_0_0_law2 x₂)))) (fun (x₃ : Nat) => fun (h : x + x₂ + x₃ = x + (x₂ + x₃)) => Eq.trans (Eq.trans (Eq.trans (q_s2_2_count_1_0_0_law3 ((x + x₂)) x₃) (congrArg Nat.succ h)) (Eq.symm (q_s2_2_count_1_0_0_law3 x ((x₂ + x₃))))) (Eq.symm (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl x) (q_s2_2_count_1_0_0_law3 x₂ x₃))))

-- lab-rewire / 1
theorem q_lab_rewire_1_0_0 (a : Nat) (b : Nat) (c : Nat) : a + b + c = a + c + b := Eq.trans (Eq.trans (q_lab_nest_1_0_0 a b c) (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl a) (q_lab_swap_1_0_0 (b) (c)))) (Eq.symm (q_lab_nest_1_0_0 a c b))

-- lab-repairs / 1
theorem q_lab_repairs_1_0_0 (a : Nat) (b : Nat) (c : Nat) (u : Nat) (v : Nat) (h : a + u = b + u) (k : b + v = c + v) : a = c := Eq.trans (q_lab_cancel_1_0_0 a b u (Eq.trans (Eq.trans (q_lab_swap_1_0_0 (u) (a)) h) (q_lab_swap_1_0_0 (b) (u)))) (q_lab_cancel_1_0_0 b c v (Eq.trans (Eq.trans (q_lab_swap_1_0_0 (v) (b)) k) (q_lab_swap_1_0_0 (c) (v))))

-- lab-cut / 1
noncomputable def q_lab_cut_1_0_0 (a : Nat) : Nat → Nat := q_07_rec_iterate_0_0 _ a (fun (x : Nat) => Nat.pred x)
theorem q_lab_cut_1_0_0_start (a : Nat) : q_lab_cut_1_0_0 a 0 = a := rfl
theorem q_lab_cut_1_0_0_step (a : Nat) (n : Nat) : q_lab_cut_1_0_0 a (Nat.succ n) = ((q_lab_cut_1_0_0 a n) - 1) := rfl
theorem q_lab_cut_1_0_0_contract (a : Nat) (n : Nat) : q_lab_cut_1_0_0 a n = a - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q_lab_cut_1_0_0_step, ih]
    omega
noncomputable def q_lab_cut_1_0_alt_0 (a : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat) a (fun (x : Nat) => fun (x₂ : Nat) => Nat.pred x₂)
theorem q_lab_cut_1_0_alt_0_start (a : Nat) : q_lab_cut_1_0_alt_0 a 0 = a := rfl
theorem q_lab_cut_1_0_alt_0_step (a : Nat) (n : Nat) : q_lab_cut_1_0_alt_0 a (Nat.succ n) = ((q_lab_cut_1_0_alt_0 a n) - 1) := rfl
theorem q_lab_cut_1_0_alt_0_contract (a : Nat) (n : Nat) : q_lab_cut_1_0_alt_0 a n = a - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q_lab_cut_1_0_alt_0_step, ih]
    omega

-- lab-loss / 1
noncomputable def q_lab_loss_1_0_0 : Nat := 1
noncomputable def q_lab_loss_1_0_1 : Nat := (1 + 1)
theorem q_lab_loss_1_0_0_contract : ((((q_lab_loss_1_0_0) - (q_lab_loss_1_0_1)) + (q_lab_loss_1_0_1)) ≠ (q_lab_loss_1_0_0)) := by
  unfold q_lab_loss_1_0_0 q_lab_loss_1_0_1
  decide +kernel

-- lab-loss / 2
noncomputable def q_lab_loss_2_0_0 : Nat := 1
noncomputable def q_lab_loss_2_0_1 : Nat := (1 + 1)
noncomputable def q_lab_loss_2_0_2 : Nat := (0 : Nat)
theorem q_lab_loss_2_0_0_contract : ((q_lab_loss_2_0_0) ≠ (q_lab_loss_2_0_1)) ∧ (((q_lab_loss_2_0_0) * (q_lab_loss_2_0_2)) = ((q_lab_loss_2_0_1) * (q_lab_loss_2_0_2))) := by
  unfold q_lab_loss_2_0_0 q_lab_loss_2_0_1 q_lab_loss_2_0_2
  decide +kernel

-- lab-border / 1
noncomputable def q_lab_border_1_0_0 (n : Nat) : Nat := Nat.succ ((n + n))
theorem q_lab_border_1_0_0_contract (n : Nat) : (((n * n) + (q_lab_border_1_0_0 n)) = ((1 + n) * (1 + n))) := by
  unfold q_lab_border_1_0_0
  grind

-- lab-border / 2
noncomputable def q_lab_border_2_0_0 (n : Nat) (k : Nat) : Nat := (k * ((((n + n)) + k)))
theorem q_lab_border_2_0_0_contract (n : Nat) (k : Nat) : (((n * n) + (q_lab_border_2_0_0 n k)) = ((n + k) * (n + k))) := by
  unfold q_lab_border_2_0_0
  grind
noncomputable def q_lab_border_2_0_alt_0 (n : Nat) (k : Nat) : Nat := (((((n * k)) + ((n * k)))) + ((k * k)))
theorem q_lab_border_2_0_alt_0_contract (n : Nat) (k : Nat) : (((n * n) + (q_lab_border_2_0_alt_0 n k)) = ((n + k) * (n + k))) := by
  unfold q_lab_border_2_0_alt_0
  grind

-- lab-power-tiles / 1
noncomputable def q_lab_power_tiles_1_0_0 (n : Nat) : Nat := ((Nat.succ ((1 + 1))) * ((n ^ ((1 + 1)))))
noncomputable def q_lab_power_tiles_1_0_1 (n : Nat) : Nat := ((Nat.succ ((1 + 1))) * n)
noncomputable def q_lab_power_tiles_1_0_2 (n : Nat) : Nat := 1
theorem q_lab_power_tiles_1_0_0_contract (n : Nat) : ((q_lab_power_tiles_1_0_0 n) = (3 * (n * n))) ∧ ((q_lab_power_tiles_1_0_1 n) = (3 * n)) ∧ ((q_lab_power_tiles_1_0_2 n) = 1) ∧ (((n ^ 3) + ((q_lab_power_tiles_1_0_0 n) + ((q_lab_power_tiles_1_0_1 n) + (q_lab_power_tiles_1_0_2 n)))) = ((Nat.succ n) ^ 3)) := by
  unfold q_lab_power_tiles_1_0_0 q_lab_power_tiles_1_0_1 q_lab_power_tiles_1_0_2
  grind

-- lab-again-double / 1
noncomputable def q_lab_again_double_1_0_0 (a : Nat) : Nat := ((Nat.succ 1) * a)
theorem q_lab_again_double_1_0_0_contract (a : Nat) : ((q_lab_again_double_1_0_0 a) = (a + a)) := by
  unfold q_lab_again_double_1_0_0
  grind
noncomputable def q_lab_again_double_1_0_alt_0 (a : Nat) : Nat := (a * (Nat.succ 1))
theorem q_lab_again_double_1_0_alt_0_contract (a : Nat) : ((q_lab_again_double_1_0_alt_0 a) = (a + a)) := by
  unfold q_lab_again_double_1_0_alt_0
  grind

-- lab-order / 1
noncomputable def q_lab_order_1_0_0 (a : Nat) (b : Nat) : Prop := (((a - b)) = ((0 : Nat)))
theorem q_lab_order_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_order_1_0_0 a b) ↔ (a ≤ b)) := by
  unfold q_lab_order_1_0_0
  first | omega | grind
noncomputable def q_lab_order_1_0_alt_0 (a : Nat) (b : Nat) : Prop := (((a < b)) ∨ ((a = b)))
theorem q_lab_order_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_order_1_0_alt_0 a b) ↔ (a ≤ b)) := by
  unfold q_lab_order_1_0_alt_0
  first | omega | grind

-- lab-pay / 1
noncomputable def q_lab_pay_1_0_0 (a : Nat) (b : Nat) : Nat := (b - a)
theorem q_lab_pay_1_0_0_contract (a : Nat) (b : Nat) : ((a + (q_lab_pay_1_0_0 a b)) = (max a b)) := by
  unfold q_lab_pay_1_0_0
  first | omega | grind

-- lab-strict / 1
noncomputable def q_lab_strict_1_0_0 (a : Nat) (b : Nat) : Prop := (((a ≤ b)) ∧ ((¬ ((a = b)))))
theorem q_lab_strict_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_strict_1_0_0 a b) ↔ (a < b)) := by
  unfold q_lab_strict_1_0_0
  grind
noncomputable def q_lab_strict_1_0_alt_0 (a : Nat) (b : Nat) : Prop := (¬ ((b ≤ a)))
theorem q_lab_strict_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_strict_1_0_alt_0 a b) ↔ (a < b)) := by
  unfold q_lab_strict_1_0_alt_0
  grind

-- lab-lower / 1
noncomputable def q_lab_lower_1_0_0 (a : Nat) (b : Nat) : Nat := (a - ((a - b)))
theorem q_lab_lower_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_lower_1_0_0 a b) = (min a b)) := by
  unfold q_lab_lower_1_0_0
  first | omega | grind
noncomputable def q_lab_lower_1_0_alt_0 (a : Nat) (b : Nat) : Nat := (b - ((b - a)))
theorem q_lab_lower_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_lower_1_0_alt_0 a b) = (min a b)) := by
  unfold q_lab_lower_1_0_alt_0
  first | omega | grind

-- lab-upper / 1
noncomputable def q_lab_upper_1_0_0 (a : Nat) (b : Nat) : Nat := (((a + b)) - ((min a b)))
theorem q_lab_upper_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_upper_1_0_0 a b) = (max a b)) := by
  unfold q_lab_upper_1_0_0
  first | omega | grind
noncomputable def q_lab_upper_1_0_alt_0 (a : Nat) (b : Nat) : Nat := (a + ((b - a)))
theorem q_lab_upper_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_upper_1_0_alt_0 a b) = (max a b)) := by
  unfold q_lab_upper_1_0_alt_0
  first | omega | grind

-- lab-clamp / 1
noncomputable def q_lab_clamp_1_0_0 (lo : Nat) (hi : Nat) (x : Nat) : Nat := (min hi ((max lo x)))
theorem q_lab_clamp_1_0_0_contract (lo : Nat) (hi : Nat) (x : Nat) (required : lo ≤ hi) : ((q_lab_clamp_1_0_0 lo hi x) = (min hi (max lo x))) := by
  unfold q_lab_clamp_1_0_0
  first | omega | grind
noncomputable def q_lab_clamp_1_0_alt_0 (lo : Nat) (hi : Nat) (x : Nat) : Nat := (max lo ((min hi x)))
theorem q_lab_clamp_1_0_alt_0_contract (lo : Nat) (hi : Nat) (x : Nat) (required : lo ≤ hi) : ((q_lab_clamp_1_0_alt_0 lo hi x) = (min hi (max lo x))) := by
  unfold q_lab_clamp_1_0_alt_0
  first | omega | grind

-- lab-clamp / 2
noncomputable def q_lab_clamp_2_0_0 (a : Nat) (b : Nat) (x : Nat) : Prop := (((((min a b)) ≤ x)) ∧ ((x ≤ ((max a b)))))
theorem q_lab_clamp_2_0_0_contract (a : Nat) (b : Nat) (x : Nat) : ((q_lab_clamp_2_0_0 a b x) ↔ (((a ≤ x) ∧ (x ≤ b)) ∨ ((b ≤ x) ∧ (x ≤ a)))) := by
  unfold q_lab_clamp_2_0_0
  first | omega | grind

-- lab-clamp / 3
noncomputable def q_lab_clamp_3_0_0 (a : Nat) (b : Nat) (x : Nat) : Nat := (min ((max a b)) ((max x ((min a b)))))
theorem q_lab_clamp_3_0_0_contract (a : Nat) (b : Nat) (x : Nat) : ((q_lab_clamp_3_0_0 a b x) = (max (min a b) (max (min a x) (min b x)))) := by
  unfold q_lab_clamp_3_0_0
  first | omega | grind
noncomputable def q_lab_clamp_3_0_alt_0 (a : Nat) (b : Nat) (x : Nat) : Nat := (((((a + b)) + x)) - ((((min ((min a b)) x)) + ((max ((max a b)) x)))))
theorem q_lab_clamp_3_0_alt_0_contract (a : Nat) (b : Nat) (x : Nat) : ((q_lab_clamp_3_0_alt_0 a b x) = (max (min a b) (max (min a x) (min b x)))) := by
  unfold q_lab_clamp_3_0_alt_0
  first | omega | grind

-- lab-meet-order / 1
noncomputable def q_lab_meet_order_1_0_0 (a : Nat) (b : Nat) : Prop := (((min a b)) = a)
theorem q_lab_meet_order_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_meet_order_1_0_0 a b) ↔ (a ≤ b)) := by
  unfold q_lab_meet_order_1_0_0
  grind
noncomputable def q_lab_meet_order_1_0_alt_0 (a : Nat) (b : Nat) : Prop := (((max a b)) = b)
theorem q_lab_meet_order_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_meet_order_1_0_alt_0 a b) ↔ (a ≤ b)) := by
  unfold q_lab_meet_order_1_0_alt_0
  grind

-- lab-meet-order / 2
noncomputable abbrev q_lab_meet_order_2_0_law_lab_meet_order_2_s0 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ u : A, ∀ v : A, u ≤ v → min u v = u := Q.toMin A
noncomputable abbrev q_lab_meet_order_2_0_law_lab_meet_order_2_s1 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ u : A, ∀ v : A, min u v = min v u := Q.minComm A
theorem q_lab_meet_order_2_0_0 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ a : A, ∀ b : A, a ≤ b → b ≤ a → a = b := fun (x : A) => fun (x₂ : A) => fun (h : x ≤ x₂) => fun (h₂ : x₂ ≤ x) => Eq.trans (Eq.trans (Eq.symm ((show ∀ u : A, ∀ v : A, u ≤ v → min u v = u from Q.toMin A) x x₂ h)) ((show ∀ u : A, ∀ v : A, min u v = min v u from Q.minComm A) x x₂)) ((show ∀ u : A, ∀ v : A, u ≤ v → min u v = u from Q.toMin A) x₂ x h₂)

-- lab-meet-order / 3
noncomputable abbrev q_lab_meet_order_3_0_law_lab_meet_order_3_s0 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ u : A, ∀ v : A, u ≤ v → min u v = u := Q.toMin A
noncomputable abbrev q_lab_meet_order_3_0_law_lab_meet_order_3_s1 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ u : A, ∀ v : A, min u v = u → u ≤ v := Q.fromMin A
noncomputable abbrev q_lab_meet_order_3_0_law_lab_meet_order_3_s2 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ u : A, ∀ v : A, ∀ w : A, min (min u v) w = min u (min v w) := Q.minAssoc A
theorem q_lab_meet_order_3_0_0 (A : Type) [LE A] [Min A] [Std.IsLinearOrder A] [Std.LawfulOrderMin A] : ∀ a : A, ∀ b : A, ∀ c : A, a ≤ b → b ≤ c → a ≤ c := fun (x : A) => fun (x₂ : A) => fun (x₃ : A) => fun (h : x ≤ x₂) => fun (h₂ : x₂ ≤ x₃) => (show ∀ u : A, ∀ v : A, min u v = u → u ≤ v from Q.fromMin A) x x₃ (Eq.trans (Eq.rec (motive := fun w _ => min x x₃ = min x w) (Eq.rec (motive := fun w _ => min w x₃ = min x (min x₂ x₃)) ((show ∀ u : A, ∀ v : A, ∀ w : A, min (min u v) w = min u (min v w) from Q.minAssoc A) x x₂ x₃) ((show ∀ u : A, ∀ v : A, u ≤ v → min u v = u from Q.toMin A) x x₂ h)) ((show ∀ u : A, ∀ v : A, u ≤ v → min u v = u from Q.toMin A) x₂ x₃ h₂)) ((show ∀ u : A, ∀ v : A, u ≤ v → min u v = u from Q.toMin A) x x₂ h))

-- lab-bounds / 1
theorem q_lab_bounds_1_0_0 (a : Nat) (b : Nat) (c : Nat) (d : Nat) (h : a ≤ b) (k : b ≤ c) (r : c ≤ d) (s : d ≤ a) : a = c ∧ b = d := And.intro (Nat.le_antisymm (Nat.le_trans (h) (k)) (Nat.le_trans (r) (s))) (Nat.le_antisymm (Nat.le_trans (k) (r)) (Nat.le_trans (s) (h)))

-- lab-strict-chain / 1
theorem q_lab_strict_chain_1_0_0 (a : Nat) (b : Nat) (c : Nat) (h : a ≤ b ∧ (a = b → False)) (k : b ≤ c) : a ≤ c ∧ (a = c → False) := And.intro (Nat.le_trans (And.left h) (k)) (fun (h₂ : a = c) => And.right h (Nat.le_antisymm (And.left h) (Eq.rec (motive := fun w _ => b ≤ w) k (Eq.symm h₂))))

-- lab-overdraft / 2
noncomputable def q_lab_overdraft_2_0_0 (a : Int) : Nat := (Int.toNat a)
noncomputable def q_lab_overdraft_2_0_1 (a : Int) : Nat := (Int.toNat (-a))
theorem q_lab_overdraft_2_0_0_contract (a : Int) : (((Int.ofNat (q_lab_overdraft_2_0_0 a)) - (Int.ofNat (q_lab_overdraft_2_0_1 a))) = a) ∧ (((q_lab_overdraft_2_0_0 a) * (q_lab_overdraft_2_0_1 a)) = 0) := by
  unfold q_lab_overdraft_2_0_0 q_lab_overdraft_2_0_1
  grind

-- lab-overdraft / 1
noncomputable def q_lab_overdraft_1_0_0 : Nat := (0 : Nat)
noncomputable def q_lab_overdraft_1_0_1 : Nat := (1 + 1)
noncomputable def q_lab_overdraft_1_0_2 : Nat := 1
noncomputable def q_lab_overdraft_1_0_3 : Nat := Nat.succ ((1 + 1))
theorem q_lab_overdraft_1_0_0_contract : (((Int.ofNat (q_lab_overdraft_1_0_0)) - (Int.ofNat (q_lab_overdraft_1_0_1))) = -2) ∧ (((Int.ofNat (q_lab_overdraft_1_0_2)) - (Int.ofNat (q_lab_overdraft_1_0_3))) = -2) ∧ ((q_lab_overdraft_1_0_0) ≠ (q_lab_overdraft_1_0_2)) := by
  unfold q_lab_overdraft_1_0_0 q_lab_overdraft_1_0_1 q_lab_overdraft_1_0_2 q_lab_overdraft_1_0_3
  decide +kernel

-- lab-mirror / 1
noncomputable def q_lab_mirror_1_0_0 (a : Int) : Int := ((↑((Int.toNat (-a))) : Int) - ↑((Int.toNat a)))
theorem q_lab_mirror_1_0_0_contract (a : Int) : ((q_lab_mirror_1_0_0 a) = (-a)) := by
  unfold q_lab_mirror_1_0_0
  grind

-- lab-distance / 1
noncomputable def q_lab_distance_1_0_0 (a : Int) : Nat := (((Int.toNat a)) + ((Int.toNat (-a))))
theorem q_lab_distance_1_0_0_contract (a : Int) : ((q_lab_distance_1_0_0 a) = (Int.natAbs a)) := by
  unfold q_lab_distance_1_0_0
  grind
noncomputable def q_lab_distance_1_0_alt_0 (a : Int) : Nat := (max ((Int.toNat a)) ((Int.toNat (-a))))
theorem q_lab_distance_1_0_alt_0_contract (a : Int) : ((q_lab_distance_1_0_alt_0 a) = (Int.natAbs a)) := by
  unfold q_lab_distance_1_0_alt_0
  grind

-- lab-merge / 1
noncomputable def q_lab_merge_1_0_0 (a : Int) (b : Int) : Int := ((↑((((Int.toNat a)) + ((Int.toNat b)))) : Int) - ↑((((Int.toNat (-a))) + ((Int.toNat (-b))))))
theorem q_lab_merge_1_0_0_contract (a : Int) (b : Int) : ((q_lab_merge_1_0_0 a b) = (a + b)) := by
  unfold q_lab_merge_1_0_0
  grind

-- lab-cross / 1
noncomputable def q_lab_cross_1_0_0 (a : Int) (b : Int) : Int := ((↑((((((Int.toNat a)) * ((Int.toNat b)))) + ((((Int.toNat (-a))) * ((Int.toNat (-b))))))) : Int) - ↑((((((Int.toNat a)) * ((Int.toNat (-b))))) + ((((Int.toNat (-a))) * ((Int.toNat b)))))))
theorem q_lab_cross_1_0_0_contract (a : Int) (b : Int) : ((q_lab_cross_1_0_0 a b) = (a * b)) := by
  unfold q_lab_cross_1_0_0
  simp only [Int.ofNat_sub, Int.natCast_add, Int.natCast_mul]
  have ha : (a.toNat : Int) - (-a).toNat = a := by omega
  have hb : (b.toNat : Int) - (-b).toNat = b := by omega
  grind
theorem q_lab_cross_1_0_0_law1 (x y : Int) : x * y = y * x := by
  rw [← q_lab_cross_1_0_0_contract x y, ← q_lab_cross_1_0_0_contract y x]
  unfold q_lab_cross_1_0_0
  grind

-- lab-separation / 1
noncomputable def q_lab_separation_1_0_0 (a : Int) (b : Int) : Nat := (Int.natAbs ((a + (-b))))
theorem q_lab_separation_1_0_0_contract (a : Int) (b : Int) : ((q_lab_separation_1_0_0 a b) = (Int.natAbs (a - b))) := by
  unfold q_lab_separation_1_0_0
  grind
noncomputable def q_lab_separation_1_0_alt_0 (a : Int) (b : Int) : Nat := (Int.natAbs ((b + (-a))))
theorem q_lab_separation_1_0_alt_0_contract (a : Int) (b : Int) : ((q_lab_separation_1_0_alt_0 a b) = (Int.natAbs (a - b))) := by
  unfold q_lab_separation_1_0_alt_0
  grind

-- lab-symmetry / 1
noncomputable def q_lab_symmetry_1_0_0 (x : Int) (c : Int) : Int := (((c + c)) + (-x))
noncomputable def q_lab_symmetry_1_0_1 (x : Int) (c : Int) : Nat := (Int.natAbs (x - ((((c + c)) + (-x)))))
theorem q_lab_symmetry_1_0_0_contract (x : Int) (c : Int) : ((x + (q_lab_symmetry_1_0_0 x c)) = (c + c)) ∧ ((q_lab_symmetry_1_0_1 x c) = (Int.natAbs ((q_lab_symmetry_1_0_0 x c) - x))) := by
  unfold q_lab_symmetry_1_0_0 q_lab_symmetry_1_0_1
  grind

-- lab-symmetry / 2
noncomputable def q_lab_symmetry_2_0_0 : Int := ((↑1 : Int) - ↑((0 : Nat)))
noncomputable def q_lab_symmetry_2_0_1 : Int := (-(((↑1 : Int) - ↑((0 : Nat)))))
noncomputable def q_lab_symmetry_2_0_2 : Nat := (Int.natAbs ((((↑1 : Int) - ↑((0 : Nat)))) - ((-(((↑1 : Int) - ↑((0 : Nat))))))))
theorem q_lab_symmetry_2_0_0_contract : ((q_lab_symmetry_2_0_0) ≠ (q_lab_symmetry_2_0_1)) ∧ ((q_lab_symmetry_2_0_0) ≠ 0) ∧ (((q_lab_symmetry_2_0_0) * (q_lab_symmetry_2_0_0)) = ((q_lab_symmetry_2_0_1) * (q_lab_symmetry_2_0_1))) ∧ ((q_lab_symmetry_2_0_2) = (Int.natAbs ((q_lab_symmetry_2_0_1) - (q_lab_symmetry_2_0_0)))) := by
  unfold q_lab_symmetry_2_0_0 q_lab_symmetry_2_0_1 q_lab_symmetry_2_0_2
  decide +kernel

-- lab-fraction / 2
noncomputable def q_lab_fraction_2_0_0 : Rat := ((↑(((↑1 : Int) - ↑((0 : Nat)))) : Rat) / ↑(((↑((1 + 1)) : Int) - ↑((0 : Nat)))))
theorem q_lab_fraction_2_0_0_contract : (0 < (q_lab_fraction_2_0_0)) ∧ ((q_lab_fraction_2_0_0) < 1) := by
  unfold q_lab_fraction_2_0_0
  decide +kernel

-- lab-fraction / 1
noncomputable def q_lab_fraction_1_0_0 : Int := ((↑((1 + 1)) : Int) - ↑((0 : Nat)))
noncomputable def q_lab_fraction_1_0_1 : Int := ((↑((((1 + 1)) + ((1 + 1)))) : Int) - ↑((0 : Nat)))
noncomputable def q_lab_fraction_1_0_2 : Int := ((↑((1 + 1)) : Int) - ↑((0 : Nat)))
theorem q_lab_fraction_1_0_0_contract : (1 < (q_lab_fraction_1_0_0)) ∧ (0 < (q_lab_fraction_1_0_1)) ∧ ((q_lab_fraction_1_0_0) ≠ (q_lab_fraction_1_0_1)) ∧ (((1 : Rat) / (↑(q_lab_fraction_1_0_0) : Rat)) = (((↑(q_lab_fraction_1_0_2) : Rat) : Rat) / (↑(q_lab_fraction_1_0_1) : Rat))) := by
  unfold q_lab_fraction_1_0_0 q_lab_fraction_1_0_1 q_lab_fraction_1_0_2
  decide +kernel

-- lab-reciprocal / 1
noncomputable def q_lab_reciprocal_1_0_0 (a : Rat) : Rat := ((↑((↑(Rat.den a) : Int)) : Rat) / ↑((Rat.num a)))
theorem q_lab_reciprocal_1_0_0_contract (a : Rat) : ((q_lab_reciprocal_1_0_0 a) = (((1 : Rat) : Rat) / a)) := by
  unfold q_lab_reciprocal_1_0_0
  rw [← Rat.divInt_eq_div, Rat.div_def, Rat.one_mul, Rat.inv_def]
theorem q_lab_reciprocal_1_0_0_law1 (x : Rat) : Rat.inv x = Q.frac (Q.den x) (Rat.num x) := by
  change x⁻¹ = _
  rw [← Rat.one_mul x⁻¹, ← Rat.div_def, ← q_lab_reciprocal_1_0_0_contract]
  unfold q_lab_reciprocal_1_0_0
  rw [← Rat.divInt_eq_div]

-- lab-opposite / 1
noncomputable def q_lab_opposite_1_0_0 (a : Rat) : Rat := ((↑((-((Rat.num a)))) : Rat) / ↑((↑(Rat.den a) : Int)))
theorem q_lab_opposite_1_0_0_contract (a : Rat) : ((q_lab_opposite_1_0_0 a) = (-a)) := by
  unfold q_lab_opposite_1_0_0
  rw [← Rat.divInt_eq_div, ← Rat.neg_divInt, Rat.num_divInt_den]

-- lab-unit / 1
noncomputable def q_lab_unit_1_0_0 : Rat := ((↑(((↑1 : Int) - ↑((0 : Nat)))) : Rat) / ↑(((↑1 : Int) - ↑((0 : Nat)))))
theorem q_lab_unit_1_0_0_contract : ((q_lab_unit_1_0_0) = (1 : Rat)) := by
  unfold q_lab_unit_1_0_0
  decide +kernel
theorem q_lab_unit_1_0_0_law1 (x : Rat) : x * 1 = x := by grind

-- lab-product / 1
noncomputable def q_lab_product_1_0_0 (a : Rat) (b : Rat) : Rat := ((↑((((Rat.num a)) * ((Rat.num b)))) : Rat) / ↑((((↑(Rat.den a) : Int)) * ((↑(Rat.den b) : Int)))))
theorem q_lab_product_1_0_0_contract (a : Rat) (b : Rat) : ((q_lab_product_1_0_0 a b) = (a * b)) := by
  unfold q_lab_product_1_0_0
  rw [← Rat.divInt_eq_div, ← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
theorem q_lab_product_1_0_0_law1 (x y : Rat) : x * y = y * x := Rat.mul_comm x y
theorem q_lab_product_1_0_0_law2 (x y z : Rat) : x * y * z = x * (y * z) := Rat.mul_assoc x y z
theorem q_lab_product_1_0_0_law3 (a b c d : Int) : Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d) := Rat.divInt_mul_divInt a c

-- lab-unit-sides / 1
theorem q_lab_unit_sides_1_0_0 : ∀ x : Rat, x * 1 = x ∧ 1 * x = x := fun (x : Rat) => And.intro (q_lab_unit_1_0_0_law1 x) (Eq.trans (q_lab_product_1_0_0_law1 ((1 : Rat)) x) (q_lab_unit_1_0_0_law1 x))

-- lab-cancel-fraction / 1
noncomputable abbrev q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s1 : ∀ a : Int, ∀ b : Int, a = b → b ≠ 0 → Q.frac a b = 1 := Q.toOne
noncomputable abbrev q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s3 : ∀ a : Int, ∀ b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := @Int.mul_ne_zero
theorem q_lab_cancel_fraction_1_0_0 : ∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1 := fun (x : Int) => fun (x₂ : Int) => fun (h : x ≠ 0) => fun (h₂ : x₂ ≠ 0) => Eq.trans (q_lab_product_1_0_0_law3 x₂ x x x₂) ((show ∀ a : Int, ∀ b : Int, a = b → b ≠ 0 → Q.frac a b = 1 from Q.toOne) ((x₂ * x)) ((x * x₂)) (q_lab_cross_1_0_0_law1 x₂ x) ((show ∀ a : Int, ∀ b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0 from @Int.mul_ne_zero) x x₂ h h₂))

-- lab-left-inverse / 1
noncomputable abbrev q_lab_left_inverse_1_0_law_lab_left_inverse_1_s0 : ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) := Q.expand
noncomputable abbrev q_lab_left_inverse_1_0_law_lab_left_inverse_1_s2 : ∀ x : Rat, x ≠ 0 → Rat.num x ≠ 0 := Q.numNz
noncomputable abbrev q_lab_left_inverse_1_0_law_lab_left_inverse_1_s3 : ∀ x : Rat, Q.den x ≠ 0 := Q.denNz
theorem q_lab_left_inverse_1_0_0 : ∀ x : Rat, x ≠ 0 → Rat.inv x * x = 1 := fun (x : Rat) => fun (h : x ≠ 0) => Eq.trans (q_s2_2_mulEq_1_0_0 _ _ _ _ _ (q_lab_reciprocal_1_0_0_law1 x) ((show ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) from Q.expand) x)) (q_lab_cancel_fraction_1_0_0 ((Rat.num x)) ((↑(Rat.den x) : Int)) ((show ∀ x : Rat, x ≠ 0 → Rat.num x ≠ 0 from Q.numNz) x h) ((show ∀ x : Rat, Q.den x ≠ 0 from Q.denNz) x))

-- lab-unique / 1
theorem q_lab_unique_1_0_0 : ∀ a : Rat, ∀ b : Rat, ∀ c : Rat, b * a = 1 → a * c = 1 → b = c := fun (x : Rat) => fun (x₂ : Rat) => fun (x₃ : Rat) => fun (h : x₂ * x = 1) => fun (h₂ : x * x₃ = 1) => Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm (And.left (q_lab_unit_sides_1_0_0 x₂))) (q_s2_2_mulEq_1_0_0 _ _ _ _ _ (Eq.refl x₂) (Eq.symm h₂))) (Eq.symm (q_lab_product_1_0_0_law2 x₂ x x₃))) (q_s2_2_mulEq_1_0_0 _ _ _ _ _ h (Eq.refl x₃))) (And.right (q_lab_unit_sides_1_0_0 x₃))

-- lab-identify / 1
theorem q_lab_identify_1_0_0 (a : Rat) (c : Rat) (h : a ≠ 0) (k : a * c = 1) : c = Rat.inv a := Eq.symm (q_lab_unique_1_0_0 a (a)⁻¹ c (q_lab_left_inverse_1_0_0 a h) k)

-- lab-common / 1
noncomputable def q_lab_common_1_0_0 (a : Rat) (b : Rat) : Rat := ((↑((((((Rat.num a)) * ((↑(Rat.den b) : Int)))) + ((((Rat.num b)) * ((↑(Rat.den a) : Int)))))) : Rat) / ↑((((↑(Rat.den a) : Int)) * ((↑(Rat.den b) : Int)))))
theorem q_lab_common_1_0_0_contract (a : Rat) (b : Rat) : ((q_lab_common_1_0_0 a b) = (a + b)) := by
  unfold q_lab_common_1_0_0
  have ha : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  rw [← Rat.divInt_eq_div, ← Rat.divInt_add_divInt _ _ ha hb, Rat.num_divInt_den, Rat.num_divInt_den]

-- lab-divide / 1
noncomputable def q_lab_divide_1_0_0 (a : Rat) (b : Rat) : Rat := (a * (b)⁻¹)
theorem q_lab_divide_1_0_0_contract (a : Rat) (b : Rat) : ((q_lab_divide_1_0_0 a b) = ((a : Rat) / b)) := by
  unfold q_lab_divide_1_0_0
  exact (Rat.div_def a b).symm

-- lab-inside / 1
noncomputable def q_lab_inside_1_0_0 (a : Rat) (b : Rat) : Rat := (((a + b)) / ((((1 : Rat)) + ((1 : Rat)))))
theorem q_lab_inside_1_0_0_contract (a : Rat) (b : Rat) (required : a < b) : (a < (q_lab_inside_1_0_0 a b)) ∧ ((q_lab_inside_1_0_0 a b) < b) := by
  unfold q_lab_inside_1_0_0
  grind
noncomputable def q_lab_inside_1_0_alt_0 (a : Rat) (b : Rat) : Rat := (((((a + a)) + b)) / ((((((1 : Rat)) + ((1 : Rat)))) + ((1 : Rat)))))
theorem q_lab_inside_1_0_alt_0_contract (a : Rat) (b : Rat) (required : a < b) : (a < (q_lab_inside_1_0_alt_0 a b)) ∧ ((q_lab_inside_1_0_alt_0 a b) < b) := by
  unfold q_lab_inside_1_0_alt_0
  grind

-- lab-affine / 1
noncomputable def q_lab_affine_1_0_0 (a : Rat) (b : Rat) (y : Rat) : Rat := (((y + (-b))) / a)
theorem q_lab_affine_1_0_0_contract (a : Rat) (b : Rat) (y : Rat) (required : a ≠ 0) : (((a * (q_lab_affine_1_0_0 a b y)) + b) = y) := by
  unfold q_lab_affine_1_0_0
  grind

-- lab-affine / 2
noncomputable def q_lab_affine_2_0_0 : Rat := (((1 : Rat)) + ((-((1 : Rat)))))
noncomputable def q_lab_affine_2_0_1 : Rat := (1 : Rat)
noncomputable def q_lab_affine_2_0_2 : Rat := (1 : Rat)
noncomputable def q_lab_affine_2_0_3 : Rat := (1 : Rat)
noncomputable def q_lab_affine_2_0_4 : Rat := (-((1 : Rat)))
theorem q_lab_affine_2_0_0_contract : ((q_lab_affine_2_0_1) ≠ 0) ∧ ((q_lab_affine_2_0_3) ≠ (q_lab_affine_2_0_4)) ∧ ((((q_lab_affine_2_0_0) * (q_lab_affine_2_0_3)) + (q_lab_affine_2_0_1)) = (q_lab_affine_2_0_2)) ∧ ((((q_lab_affine_2_0_0) * (q_lab_affine_2_0_4)) + (q_lab_affine_2_0_1)) = (q_lab_affine_2_0_2)) := by
  unfold q_lab_affine_2_0_0 q_lab_affine_2_0_1 q_lab_affine_2_0_2 q_lab_affine_2_0_3 q_lab_affine_2_0_4
  decide +kernel

-- lab-affine / 3
noncomputable def q_lab_affine_3_0_0 (a : Rat) (b : Rat) (y : Rat) : Rat := (((((y + (-b))) / a)) + (-b))
theorem q_lab_affine_3_0_0_contract (a : Rat) (b : Rat) (y : Rat) (required : a ≠ 0) : (((a * ((q_lab_affine_3_0_0 a b y) + b)) + b) = y) := by
  unfold q_lab_affine_3_0_0
  grind

-- lab-hole / 1
noncomputable def q_lab_hole_1_0_0 : Rat := (((1 : Rat)) + ((-((1 : Rat)))))
noncomputable def q_lab_hole_1_0_1 : Rat := (((((1 : Rat)) + ((-((1 : Rat)))))) * ((((((1 : Rat)) + ((-((1 : Rat)))))))⁻¹))
theorem q_lab_hole_1_0_0_contract : ((q_lab_hole_1_0_1) ≠ 1) ∧ ((q_lab_hole_1_0_1) = ((q_lab_hole_1_0_0) * ((1 : Rat) / (q_lab_hole_1_0_0)))) := by
  unfold q_lab_hole_1_0_0 q_lab_hole_1_0_1
  decide +kernel

-- lab-refine / 1
noncomputable def q_lab_refine_1_0_0 (a : Rat) (b : Rat) : Rat := q_lab_inside_1_0_0 (a) (b)
noncomputable def q_lab_refine_1_0_1 (a : Rat) (b : Rat) : Rat := q_lab_inside_1_0_0 (q_lab_inside_1_0_0 (a) (b)) (b)
theorem q_lab_refine_1_0_0_contract (a : Rat) (b : Rat) (required : a < b) : (a < (q_lab_refine_1_0_0 a b)) ∧ ((q_lab_refine_1_0_0 a b) < (q_lab_refine_1_0_1 a b)) ∧ ((q_lab_refine_1_0_1 a b) < b) := by
  unfold q_lab_refine_1_0_0 q_lab_refine_1_0_1
  have p := q_lab_inside_1_0_0_contract a b required
  exact ⟨p.1, q_lab_inside_1_0_0_contract _ _ p.2⟩

-- lab-refine / 2
noncomputable def q_lab_refine_2_0_0 (a : Rat) (b : Rat) : Rat := (((a + ((b + b)))) / ((((1 : Rat)) + ((((1 : Rat)) + ((1 : Rat)))))))
theorem q_lab_refine_2_0_0_contract (a : Rat) (b : Rat) (required : a < b) : (a < (q_lab_refine_2_0_0 a b)) ∧ ((q_lab_refine_2_0_0 a b) < b) ∧ (((q_lab_refine_2_0_0 a b) - a) = (2 * (b - (q_lab_refine_2_0_0 a b)))) := by
  unfold q_lab_refine_2_0_0
  grind

-- lab-lists / 1
noncomputable def q_lab_lists_1_0_0 : List Nat := (((1 + 1)) :: (((Nat.succ ((1 + 1))) :: (([] : List Nat)))))
theorem q_lab_lists_1_0_0_contract : ((List.length (q_lab_lists_1_0_0)) = 2) ∧ ((List.sum (q_lab_lists_1_0_0)) = 5) := by
  unfold q_lab_lists_1_0_0
  decide +kernel
noncomputable def q_lab_lists_1_0_alt_0 : List Nat := (1 :: ((((((1 + 1)) + ((1 + 1)))) :: (([] : List Nat)))))
theorem q_lab_lists_1_0_alt_0_contract : ((List.length (q_lab_lists_1_0_alt_0)) = 2) ∧ ((List.sum (q_lab_lists_1_0_alt_0)) = 5) := by
  unfold q_lab_lists_1_0_alt_0
  decide +kernel

-- lab-lists / 2
noncomputable def q_lab_lists_2_0_0 : List Nat → Nat := (List.foldr (fun _ => fun (x : Nat) => Nat.succ x) ((0 : Nat)))
theorem q_lab_lists_2_0_0_start : q_lab_lists_2_0_0 [] = 0 := rfl
theorem q_lab_lists_2_0_0_step (n : Nat) (xs : List Nat) : q_lab_lists_2_0_0 (n :: xs) = (Nat.succ (q_lab_lists_2_0_0 xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_lists_2_0_0_contract (xs : List Nat) : q_lab_lists_2_0_0 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_lists_2_0_0_step, ih]
    simp [Nat.add_comm]

-- lab-total / 1
noncomputable def q_lab_total_1_0_0 : List Nat → Nat := (List.foldr (fun (x : Nat) => fun (x₂ : Nat) => (x + x₂)) ((0 : Nat)))
theorem q_lab_total_1_0_0_start : q_lab_total_1_0_0 [] = 0 := rfl
theorem q_lab_total_1_0_0_step (n : Nat) (xs : List Nat) : q_lab_total_1_0_0 (n :: xs) = (n + (q_lab_total_1_0_0 xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_total_1_0_0_contract (xs : List Nat) : q_lab_total_1_0_0 xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_total_1_0_0_step, ih]
    simp [Nat.add_comm]
noncomputable def q_lab_total_1_0_alt_0 : List Nat → Nat := (List.foldr (fun (x : Nat) => fun (x₂ : Nat) => (x₂ + x)) ((0 : Nat)))
theorem q_lab_total_1_0_alt_0_start : q_lab_total_1_0_alt_0 [] = 0 := rfl
theorem q_lab_total_1_0_alt_0_step (n : Nat) (xs : List Nat) : q_lab_total_1_0_alt_0 (n :: xs) = (n + (q_lab_total_1_0_alt_0 xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_total_1_0_alt_0_contract (xs : List Nat) : q_lab_total_1_0_alt_0 xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_total_1_0_alt_0_step, ih]
    simp [Nat.add_comm]

-- lab-inventory / 2
noncomputable def q_lab_inventory_2_0_0 (xs : List Nat) : List Nat := (((List.sum xs)) :: xs)
theorem q_lab_inventory_2_0_0_contract (xs : List Nat) : ((List.length (q_lab_inventory_2_0_0 xs)) = (Nat.succ (List.length xs))) ∧ ((List.sum (q_lab_inventory_2_0_0 xs)) = (2 * (List.sum xs))) := by
  unfold q_lab_inventory_2_0_0
  simp [Nat.add_comm, Nat.two_mul]

-- lab-inventory / 1
noncomputable def q_lab_inventory_1_0_0 (xs : List Nat) (d : Nat) : Nat := (((List.sum xs)) + ((d * ((List.length xs)))))
theorem q_lab_inventory_1_0_0_contract (xs : List Nat) (d : Nat) : ((q_lab_inventory_1_0_0 xs d) = ((List.sum xs) + (d * (List.length xs)))) := by
  unfold q_lab_inventory_1_0_0
  rfl

-- lab-halves / 1
noncomputable def q_lab_halves_1_0_0 : Nat → Nat := Nat.rec (motive := fun _ => Nat) ((0 : Nat)) (fun (x : Nat) => fun (x₂ : Nat) => Bool.rec (motive := fun _ => Nat) (Nat.succ x₂) x₂ ((x % 2 == 0)))
theorem q_lab_halves_1_0_0_start : q_lab_halves_1_0_0 0 = 0 := rfl
theorem q_lab_halves_1_0_0_step (n : Nat) : q_lab_halves_1_0_0 (Nat.succ n) = (Bool.rec (motive := fun _ => Nat) (Nat.succ (q_lab_halves_1_0_0 n)) (q_lab_halves_1_0_0 n) (n % 2 == 0)) := rfl
theorem q_lab_halves_1_0_0_contract (n : Nat) : q_lab_halves_1_0_0 n = n / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q_lab_halves_1_0_0_step, ih]
    cases h : (n % 2 == 0) <;> simp at h ⊢ <;> omega

-- lab-reduce / 1
noncomputable def q_lab_reduce_1_0_0 (n : Nat) : Nat := (n / 2)
noncomputable def q_lab_reduce_1_0_1 (n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 1 ((0 : Nat)) ((n % 2 == 0))
theorem q_lab_reduce_1_0_0_contract (n : Nat) (required : 0 < n) : (((2 * (q_lab_reduce_1_0_0 n)) + (q_lab_reduce_1_0_1 n)) = n) ∧ ((q_lab_reduce_1_0_1 n) < 2) ∧ ((q_lab_reduce_1_0_0 n) < n) := by
  unfold q_lab_reduce_1_0_0 q_lab_reduce_1_0_1
  cases h : (n % 2 == 0) <;> simp at h ⊢ <;> omega
theorem q_lab_reduce_1_0_0_law1 (n : Nat) (p : 0 < n) : n / 2 < n := (q_lab_reduce_1_0_0_contract n p).2.2
theorem q_lab_reduce_1_0_0_law2 (n : Nat) : 2 * (n / 2) + n % 2 = n := Q.divTwo n

-- lab-descent / 1
theorem q_lab_descent_1_0_0 : ∀ P : Nat → Prop, (∀ n : Nat, P n → (∃ m : Nat, m < n ∧ P m)) → ∀ n : Nat, P n → False := fun (x : Nat → Prop) => fun (h : ∀ n : Nat, x n → (∃ m : Nat, m < n ∧ x m)) => (fun n₀ => Nat.strongRecOn n₀ (fun (x₃ : Nat) => fun (h₂ : ∀ m : Nat, m < x₃ → x m → False) => fun (h₃ : x x₃) => Exists.elim (h x₃ h₃) (fun (x₆ : Nat) => fun (h₄ : x₆ < x₃ ∧ x x₆) => h₂ x₆ (And.left h₄) (And.right h₄))))

-- lab-least / 1
theorem q_lab_least_1_0_0 (p : Nat → Prop) (h : ∃ n : Nat, p n) : ∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False) := Classical.byContradiction (fun (h₂ : (∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False) => Exists.elim h (fun (x₂ : Nat) => fun (h₃ : p x₂) => q_lab_descent_1_0_0 p (fun (x₄ : Nat) => fun (h₄ : p x₄) => Classical.byContradiction (fun (h₅ : (∃ m : Nat, m < x₄ ∧ p m) → False) => h₂ (Exists.intro x₄ (And.intro h₄ (fun (x₇ : Nat) => fun (h₆ : x₇ < x₄) => fun (h₇ : p x₇) => h₅ (Exists.intro x₇ (And.intro h₆ h₇))))))) x₂ h₃))

-- lab-digits / 1
noncomputable def q_lab_digits_1_0_0 : Nat → Nat := (Q.earlier ((0 : Nat)) (fun (x : Nat) => fun (x₂ : Nat → Nat) => Nat.succ (x₂ ((x / 2)))))
theorem q_lab_digits_1_0_0_start : q_lab_digits_1_0_0 0 = 0 := by unfold q_lab_digits_1_0_0; rw [Q.earlier]; simp
theorem q_lab_digits_1_0_0_step (n : Nat) (p : 0 < n) : q_lab_digits_1_0_0 n = (Nat.succ (q_lab_digits_1_0_0 (n / 2))) := by
  unfold q_lab_digits_1_0_0
  rw [Q.earlier]
  simp [Nat.ne_of_gt p, q_lab_reduce_1_0_0_law1 n p]
theorem q_lab_digits_1_0_0_contract (n : Nat) : q_lab_digits_1_0_0 n = if n = 0 then 0 else n.log2 + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Nat.eq_zero_or_pos n with
    | inl h => rw [h, q_lab_digits_1_0_0_start]; rfl
    | inr h =>
      rw [q_lab_digits_1_0_0_step n h, ih _ (q_lab_reduce_1_0_0_law1 n h), Nat.log2_def n]
      simp only [if_neg (Nat.ne_of_gt h)]
      split <;> split <;> omega

-- lab-square-sign / 2
noncomputable def q_lab_square_sign_2_0_0 (a : Nat) : Bool := (a % 2 == 0)
theorem q_lab_square_sign_2_0_0_contract (a : Nat) : ((q_lab_square_sign_2_0_0 a) = ((a * a) % 2 == 0)) := by
  unfold q_lab_square_sign_2_0_0
  simp only [show a * a % 2 = a % 2 from Q.squareRem a]
theorem q_lab_square_sign_2_0_0_law1 (n : Nat) : Q.mod2 (n * n) = n % 2 := Q.squareRem n

-- lab-square-sign / 1
noncomputable def q_lab_square_sign_1_0_0 (k : Nat) : Nat := (((k * (Nat.succ k))) + ((k * (Nat.succ k))))
noncomputable def q_lab_square_sign_1_0_1 (k : Nat) : Nat := 1
theorem q_lab_square_sign_1_0_0_contract (k : Nat) : (((2 * (q_lab_square_sign_1_0_0 k)) + (q_lab_square_sign_1_0_1 k)) = (((2 * k) + 1) * ((2 * k) + 1))) ∧ ((q_lab_square_sign_1_0_1 k) < 2) := by
  unfold q_lab_square_sign_1_0_0 q_lab_square_sign_1_0_1
  grind

-- lab-overflow / 1
noncomputable def q_lab_overflow_1_0_0 : Nat := Nat.pred ((((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1)))))))
noncomputable def q_lab_overflow_1_0_1 : Nat := (((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1))))))
noncomputable def q_lab_overflow_1_0_2 : Nat := (q_lab_digits_1_0_0 (Nat.pred ((((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1)))))))))
noncomputable def q_lab_overflow_1_0_3 : Nat := (q_lab_digits_1_0_0 ((((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1))))))))
theorem q_lab_overflow_1_0_0_contract : ((q_lab_overflow_1_0_1) = (Nat.succ (q_lab_overflow_1_0_0))) ∧ ((q_lab_digits_1_0_0 (q_lab_overflow_1_0_0)) = 5) ∧ ((q_lab_digits_1_0_0 (q_lab_overflow_1_0_1)) = 6) ∧ ((q_lab_overflow_1_0_2) = (q_lab_digits_1_0_0 (q_lab_overflow_1_0_0))) ∧ ((q_lab_overflow_1_0_3) = (q_lab_digits_1_0_0 (q_lab_overflow_1_0_1))) := by
  unfold q_lab_overflow_1_0_0 q_lab_overflow_1_0_1 q_lab_overflow_1_0_2 q_lab_overflow_1_0_3
  simp [q_lab_digits_1_0_0, Q.earlier, Nat.pow_succ]

-- lab-bit-depth / 1
noncomputable abbrev q_lab_bit_depth_1_0_law_lab_bit_depth_1_s2 (P : Nat → Prop) (base : P 0) (step : ∀ n : Nat, 0 < n → P (n / 2) → P n) : ∀ n : Nat, n = 0 ∨ 0 < n := Nat.eq_zero_or_pos
theorem q_lab_bit_depth_1_0_0 (P : Nat → Prop) (base : P 0) (step : ∀ n : Nat, 0 < n → P (n / 2) → P n) : ∀ n : Nat, P n := (fun n₀ => Nat.strongRecOn n₀ (fun (x : Nat) => fun (h : ∀ m : Nat, m < x → P m) => (fun z₀ => Or.elim z₀ (fun (h₂ : x = 0) => Eq.rec (motive := fun w _ => P w) base (Eq.symm h₂)) (fun (h₃ : 0 < x) => step x h₃ (h ((x / 2)) (q_lab_reduce_1_0_0_law1 x h₃)))) ((show ∀ n : Nat, n = 0 ∨ 0 < n from Nat.eq_zero_or_pos) x)))

-- lab-square-even / 1
noncomputable abbrev q_lab_square_even_1_0_s0 : Nat → Nat := Q.mod2
noncomputable abbrev q_lab_square_even_1_0_law_lab_square_even_1_s2 : ∀ x : Nat, Q.mod2 (2 * x) = 0 := Q.doubleRem
theorem q_lab_square_even_1_0_0 : ∀ a : Nat, ∀ b : Nat, a * a = 2 * (b * b) → a % 2 = 0 := fun (x : Nat) => fun (x₂ : Nat) => fun (h : x * x = 2 * (x₂ * x₂)) => Eq.trans (Eq.trans (Eq.symm (q_lab_square_sign_2_0_0_law1 x)) (congrArg Q.mod2 h)) ((show ∀ x : Nat, Q.mod2 (2 * x) = 0 from Q.doubleRem) ((x₂ * x₂)))

-- lab-split-even / 1
theorem q_lab_split_even_1_0_0 : ∀ n : Nat, n % 2 = 0 → n = 2 * (n / 2) := fun (x : Nat) => fun (h : x % 2 = 0) => Eq.trans (Eq.symm (Eq.rec (motive := fun w _ => 2 * (x / 2) + w = x) (q_lab_reduce_1_0_0_law2 x) h)) (q_s2_2_count_1_0_0_law2 ((((1 + 1)) * ((x / 2)))))

-- lab-smaller / 1
noncomputable abbrev q_lab_smaller_1_0_law_lab_smaller_1_s0 : ∀ u : Nat, 0 < u → 0 < u * u := Q.squarePos
noncomputable abbrev q_lab_smaller_1_0_law_lab_smaller_1_s1 : ∀ u : Nat, 0 < 2 * u → 0 < u := Q.factorPos
noncomputable abbrev q_lab_smaller_1_0_law_lab_smaller_1_s2 : ∀ u : Nat, 0 < u * u → 0 < u := Q.rootPos
noncomputable abbrev q_lab_smaller_1_0_law_lab_smaller_1_s3 : ∀ u : Nat, 0 < u → u < 2 * u := Q.ltDouble
noncomputable abbrev q_lab_smaller_1_0_law_lab_smaller_1_s4 : ∀ u : Nat, ∀ v : Nat, u * u < v * v → u < v := Q.squareLt
theorem q_lab_smaller_1_0_0 : ∀ x : Nat, ∀ y : Nat, 0 < x → x * x = 2 * (y * y) → 0 < y ∧ y < x := fun (x : Nat) => fun (x₂ : Nat) => fun (h : 0 < x) => fun (h₂ : x * x = 2 * (x₂ * x₂)) => And.intro ((show ∀ u : Nat, 0 < u * u → 0 < u from Q.rootPos) x₂ ((show ∀ u : Nat, 0 < 2 * u → 0 < u from Q.factorPos) ((x₂ * x₂)) (Eq.rec (motive := fun w _ => 0 < w) ((show ∀ u : Nat, 0 < u → 0 < u * u from Q.squarePos) x h) h₂))) ((show ∀ u : Nat, ∀ v : Nat, u * u < v * v → u < v from Q.squareLt) x₂ x (Eq.rec (motive := fun w _ => x₂ * x₂ < w) ((show ∀ u : Nat, 0 < u → u < 2 * u from Q.ltDouble) ((x₂ * x₂)) ((show ∀ u : Nat, 0 < 2 * u → 0 < u from Q.factorPos) ((x₂ * x₂)) (Eq.rec (motive := fun w _ => 0 < w) ((show ∀ u : Nat, 0 < u → 0 < u * u from Q.squarePos) x h) h₂))) (Eq.symm h₂)))

-- lab-scale-down / 1
noncomputable abbrev q_lab_scale_down_1_0_law_lab_scale_down_1_s0 : ∀ x : Nat, 2 * x * (2 * x) = 2 * (2 * (x * x)) := Q.scale
noncomputable abbrev q_lab_scale_down_1_0_law_lab_scale_down_1_s1 : ∀ x : Nat, ∀ y : Nat, 2 * x = 2 * y → x = y := Q.cancel
theorem q_lab_scale_down_1_0_0 : ∀ a : Nat, ∀ b : Nat, ∀ k : Nat, a = 2 * k → a * a = 2 * (b * b) → b * b = 2 * (k * k) := fun (x : Nat) => fun (x₂ : Nat) => fun (x₃ : Nat) => fun (h : x = 2 * x₃) => fun (h₂ : x * x = 2 * (x₂ * x₂)) => (show ∀ x : Nat, ∀ y : Nat, 2 * x = 2 * y → x = y from Q.cancel) ((x₂ * x₂)) ((((1 + 1)) * ((x₃ * x₃)))) (Eq.trans (Eq.trans (Eq.symm h₂) (q_s2_2_mulEq_1_0_0 _ _ _ _ _ h h)) ((show ∀ x : Nat, 2 * x * (2 * x) = 2 * (2 * (x * x)) from Q.scale) x₃))

-- lab-drop / 1
noncomputable abbrev q_lab_drop_1_0_law_lab_drop_1_s0 : ∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n)) := Q.openRoot
noncomputable abbrev q_lab_drop_1_0_law_lab_drop_1_s1 : ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n := Q.packRoot
theorem q_lab_drop_1_0_0 : ∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m) := fun (x : Nat) => fun (h : Q.Root x) => Exists.elim ((show ∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n)) from Q.openRoot) x h) (fun (x₃ : Nat) => fun (h₂ : 0 < x ∧ x₃ * x₃ = 2 * (x * x)) => Exists.intro ((x₃ / 2)) (And.intro (And.right (q_lab_smaller_1_0_0 x ((x₃ / 2)) (And.left h₂) (q_lab_scale_down_1_0_0 x₃ x ((x₃ / 2)) (q_lab_split_even_1_0_0 x₃ (q_lab_square_even_1_0_0 x₃ x (And.right h₂))) (And.right h₂)))) ((show ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n from Q.packRoot) ((x₃ / 2)) x (And.left (q_lab_smaller_1_0_0 x ((x₃ / 2)) (And.left h₂) (q_lab_scale_down_1_0_0 x₃ x ((x₃ / 2)) (q_lab_split_even_1_0_0 x₃ (q_lab_square_even_1_0_0 x₃ x (And.right h₂))) (And.right h₂)))) (q_lab_scale_down_1_0_0 x₃ x ((x₃ / 2)) (q_lab_split_even_1_0_0 x₃ (q_lab_square_even_1_0_0 x₃ x (And.right h₂))) (And.right h₂)))))

-- s2-6-sqrt / 1
noncomputable abbrev q_s2_6_sqrt_1_0_s0 : Nat → Prop := Q.Root
theorem q_s2_6_sqrt_1_0_0 : ∀ n : Nat, Q.Root n → False := q_lab_descent_1_0_0 Q.Root q_lab_drop_1_0_0

-- s2-6-sqrt / 2
noncomputable abbrev q_s2_6_sqrt_2_0_s1 (q : Rat) : Rat → Nat := Rat.den
noncomputable abbrev q_s2_6_sqrt_2_0_s2 (q : Rat) : Rat → Int := Rat.num
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s3 (q : Rat) : ∀ x : Rat, 0 < Rat.den x := Rat.den_pos
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s4 (q : Rat) : ∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y) := Q.clear
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s5 (q : Rat) : 2 = Q.cast 2 := Q.two
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s6 (q : Rat) : ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n := Q.packRoot
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s7 (q : Rat) : ∀ n : Nat, Q.Root n → False := q_s2_6_sqrt_1_0_0
theorem q_s2_6_sqrt_2_0_0 (q : Rat) : q * q = 2 → False := fun (h : q * q = 2) => (show ∀ n : Nat, Q.Root n → False from q_s2_6_sqrt_1_0_0) (Rat.den q) ((show ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n from Q.packRoot) (Rat.den q) ((Int.natAbs (Rat.num q))) ((show ∀ x : Rat, 0 < Rat.den x from Rat.den_pos) q) ((show ∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y) from Q.clear) q q ((1 + 1)) (Eq.trans h ((show 2 = Q.cast 2 from Q.two)))))

-- Check transitive axiom dependencies for every declaration.
#print axioms q_lab_ledger_1_0_s0
#print axioms q_lab_ledger_1_0_s1
#print axioms q_lab_ledger_1_0_s2
#print axioms q_lab_ledger_1_0_s3
#print axioms q_lab_ledger_1_0_s4
#print axioms q_lab_ledger_1_0_s5
#print axioms q_lab_ledger_1_0_0
#print axioms q_lab_ledger_1_0_1
#print axioms q_lab_ledger_1_0_2
#print axioms q_lab_ledger_1_0_0_contract
#print axioms q_lab_watch_1_0_0
#print axioms q_lab_watch_1_0_0_contract
#print axioms q_lab_callbacks_1_0_0
#print axioms q_lab_callbacks_1_0_0_contract
#print axioms q_lab_callbacks_1_0_alt_0
#print axioms q_lab_callbacks_1_0_alt_0_contract
#print axioms q_lab_callbacks_2_0_0
#print axioms q_lab_callbacks_2_0_0_contract
#print axioms q_lab_again_twice_1_0_0
#print axioms q_lab_again_twice_1_0_0_contract
#print axioms q_lab_claims_1_0_0
#print axioms q_lab_claims_1_0_0_contract
#print axioms q_lab_fixed_truth_1_0_0
#print axioms q_lab_fixed_truth_1_0_1
#print axioms q_lab_fixed_truth_1_0_0_contract
#print axioms q_lab_fixed_truth_1_0_alt_0
#print axioms q_lab_fixed_truth_1_0_alt_1
#print axioms q_lab_fixed_truth_1_0_alt_0_contract
#print axioms q_lab_fixed_truth_2_0_0
#print axioms q_lab_fixed_truth_2_0_0_contract
#print axioms q_lab_denial_1_0_0
#print axioms q_lab_denial_1_0_0_contract
#print axioms q_lab_apply_evidence_1_0_0
#print axioms q_lab_apply_evidence_1_0_1
#print axioms q_lab_assume_1_0_0
#print axioms q_lab_deny_proof_1_0_0
#print axioms q_lab_deny_proof_1_0_alt_0
#print axioms q_lab_deny_proof_2_0_0
#print axioms q_lab_broken_promise_1_0_0
#print axioms q_lab_broken_promise_1_0_0_contract
#print axioms q_lab_broken_promise_2_0_0
#print axioms q_lab_both_1_0_0
#print axioms q_lab_both_1_0_0_contract
#print axioms q_lab_either_1_0_0
#print axioms q_lab_either_1_0_1
#print axioms q_lab_either_1_0_0_contract
#print axioms q_lab_access_1_0_0
#print axioms q_lab_access_1_0_0_contract
#print axioms q_lab_access_2_0_0
#print axioms q_lab_access_2_0_0_contract
#print axioms q_lab_negative_chain_1_0_0
#print axioms q_lab_negative_chain_1_0_alt_0
#print axioms q_lab_negative_chain_2_0_0
#print axioms q_lab_negative_chain_2_0_alt_0
#print axioms q_lab_again_promise_1_0_0
#print axioms q_lab_again_promise_1_0_0_contract
#print axioms q_lab_iff_directions_1_0_0
#print axioms q_lab_iff_directions_2_0_0
#print axioms q_lab_iff_directions_2_0_alt_0
#print axioms q_lab_fault_1_0_0
#print axioms q_lab_fault_1_0_1
#print axioms q_lab_fault_1_0_0_contract
#print axioms q_lab_fault_1_0_alt_0
#print axioms q_lab_fault_1_0_alt_1
#print axioms q_lab_fault_1_0_alt_0_contract
#print axioms q_lab_fault_2_0_0
#print axioms q_lab_fault_3_0_0
#print axioms q_lab_fault_3_0_0_contract
#print axioms q_lab_fault_3_0_alt_0
#print axioms q_lab_fault_3_0_alt_0_contract
#print axioms q_lab_fault_4_0_0
#print axioms q_lab_equiv_1_0_0
#print axioms q_lab_equiv_1_0_0_contract
#print axioms q_lab_equiv_1_0_alt_0
#print axioms q_lab_equiv_1_0_alt_0_contract
#print axioms q_lab_ranges_1_0_0
#print axioms q_lab_ranges_1_0_0_contract
#print axioms q_lab_depend_1_0_0
#print axioms q_lab_depend_1_0_0_contract
#print axioms q_lab_depend_2_0_0
#print axioms q_lab_collapse_1_0_0
#print axioms q_lab_collapse_1_0_1
#print axioms q_lab_collapse_1_0_2
#print axioms q_lab_collapse_1_0_0_contract
#print axioms q_lab_retract_1_0_0
#print axioms q_lab_retract_2_0_0
#print axioms q_lab_retract_2_0_alt_0
#print axioms q_lab_again_reading_1_0_0
#print axioms q_lab_again_reading_1_0_alt_0
#print axioms q_lab_logic_boundary_1_0_0
#print axioms q_lab_logic_boundary_1_0_1
#print axioms q_lab_logic_boundary_1_0_0_contract
#print axioms q_lab_logic_boundary_2_0_0
#print axioms q_lab_outside_1_0_0
#print axioms q_lab_outside_1_0_0_contract
#print axioms q_lab_included_1_0_0
#print axioms q_lab_included_1_0_0_contract
#print axioms q_lab_included_1_0_alt_0
#print axioms q_lab_included_1_0_alt_0_contract
#print axioms q_lab_image_1_0_0
#print axioms q_lab_image_1_0_0_contract
#print axioms q_lab_image_2_0_0
#print axioms q_lab_image_2_0_0_contract
#print axioms q_lab_fibres_3_0_0
#print axioms q_lab_fibres_3_0_0_contract
#print axioms q_lab_fibres_3_0_alt_0
#print axioms q_lab_fibres_3_0_alt_0_contract
#print axioms q_lab_fibres_1_0_0
#print axioms q_lab_fibres_1_0_0_contract
#print axioms q_lab_fibres_1_0_alt_0
#print axioms q_lab_fibres_1_0_alt_0_contract
#print axioms q_lab_fibres_2_0_0
#print axioms q_lab_fibres_2_0_0_contract
#print axioms q_lab_different_1_0_0
#print axioms q_lab_different_1_0_0_contract
#print axioms q_lab_different_1_0_alt_0
#print axioms q_lab_different_1_0_alt_0_contract
#print axioms q_lab_switch_proof_1_0_0
#print axioms q_lab_switch_proof_1_0_0_contract
#print axioms q_lab_switch_proof_2_0_law_lab_switch_proof_2_s0
#print axioms q_lab_switch_proof_2_0_0
#print axioms q_lab_carry_1_0_0
#print axioms q_lab_carry_1_0_1
#print axioms q_lab_carry_1_0_0_contract
#print axioms q_lab_memory_1_0_0
#print axioms q_lab_memory_1_0_0_start
#print axioms q_lab_memory_1_0_0_step
#print axioms q_lab_memory_1_0_0_contract
#print axioms q_lab_memory_1_0_alt_0
#print axioms q_lab_memory_1_0_alt_0_start
#print axioms q_lab_memory_1_0_alt_0_step
#print axioms q_lab_memory_1_0_alt_0_contract
#print axioms q_lab_principle_1_0_0
#print axioms q_lab_mutual_1_0_0
#print axioms q_lab_mutual_1_0_alt_0
#print axioms q_lab_edge_2_0_0
#print axioms q_lab_edge_2_0_0_contract
#print axioms q_lab_edge_1_0_0
#print axioms q_lab_edge_1_0_1
#print axioms q_lab_edge_1_0_0_contract
#print axioms q_lab_staircase_1_0_0
#print axioms q_lab_staircase_1_0_0_start
#print axioms q_lab_staircase_1_0_0_step
#print axioms q_lab_staircase_1_0_0_contract
#print axioms q_lab_staircase_2_0_0
#print axioms q_lab_staircase_2_0_0_contract
#print axioms q_lab_successor_1_0_s0
#print axioms q_lab_successor_1_0_0
#print axioms q_lab_successor_2_0_law_lab_successor_2_s0
#print axioms q_lab_successor_2_0_law_lab_successor_2_s1
#print axioms q_lab_successor_2_0_0
#print axioms q_lab_join_1_0_0
#print axioms q_lab_join_1_0_0_contract
#print axioms q_lab_left_zero_1_0_s0
#print axioms q_lab_left_zero_1_0_0
#print axioms q_lab_shift_1_0_s0
#print axioms q_lab_shift_1_0_0
#print axioms q_lab_swap_1_0_s0
#print axioms q_lab_swap_1_0_0
#print axioms q_lab_cancel_1_0_0
#print axioms q_lab_nest_1_0_s0
#print axioms q_lab_nest_1_0_0
#print axioms q_lab_rewire_1_0_0
#print axioms q_lab_repairs_1_0_0
#print axioms q_lab_cut_1_0_0
#print axioms q_lab_cut_1_0_0_start
#print axioms q_lab_cut_1_0_0_step
#print axioms q_lab_cut_1_0_0_contract
#print axioms q_lab_cut_1_0_alt_0
#print axioms q_lab_cut_1_0_alt_0_start
#print axioms q_lab_cut_1_0_alt_0_step
#print axioms q_lab_cut_1_0_alt_0_contract
#print axioms q_lab_loss_1_0_0
#print axioms q_lab_loss_1_0_1
#print axioms q_lab_loss_1_0_0_contract
#print axioms q_lab_loss_2_0_0
#print axioms q_lab_loss_2_0_1
#print axioms q_lab_loss_2_0_2
#print axioms q_lab_loss_2_0_0_contract
#print axioms q_lab_border_1_0_0
#print axioms q_lab_border_1_0_0_contract
#print axioms q_lab_border_2_0_0
#print axioms q_lab_border_2_0_0_contract
#print axioms q_lab_border_2_0_alt_0
#print axioms q_lab_border_2_0_alt_0_contract
#print axioms q_lab_power_tiles_1_0_0
#print axioms q_lab_power_tiles_1_0_1
#print axioms q_lab_power_tiles_1_0_2
#print axioms q_lab_power_tiles_1_0_0_contract
#print axioms q_lab_again_double_1_0_0
#print axioms q_lab_again_double_1_0_0_contract
#print axioms q_lab_again_double_1_0_alt_0
#print axioms q_lab_again_double_1_0_alt_0_contract
#print axioms q_lab_order_1_0_0
#print axioms q_lab_order_1_0_0_contract
#print axioms q_lab_order_1_0_alt_0
#print axioms q_lab_order_1_0_alt_0_contract
#print axioms q_lab_pay_1_0_0
#print axioms q_lab_pay_1_0_0_contract
#print axioms q_lab_strict_1_0_0
#print axioms q_lab_strict_1_0_0_contract
#print axioms q_lab_strict_1_0_alt_0
#print axioms q_lab_strict_1_0_alt_0_contract
#print axioms q_lab_lower_1_0_0
#print axioms q_lab_lower_1_0_0_contract
#print axioms q_lab_lower_1_0_alt_0
#print axioms q_lab_lower_1_0_alt_0_contract
#print axioms q_lab_upper_1_0_0
#print axioms q_lab_upper_1_0_0_contract
#print axioms q_lab_upper_1_0_alt_0
#print axioms q_lab_upper_1_0_alt_0_contract
#print axioms q_lab_clamp_1_0_0
#print axioms q_lab_clamp_1_0_0_contract
#print axioms q_lab_clamp_1_0_alt_0
#print axioms q_lab_clamp_1_0_alt_0_contract
#print axioms q_lab_clamp_2_0_0
#print axioms q_lab_clamp_2_0_0_contract
#print axioms q_lab_clamp_3_0_0
#print axioms q_lab_clamp_3_0_0_contract
#print axioms q_lab_clamp_3_0_alt_0
#print axioms q_lab_clamp_3_0_alt_0_contract
#print axioms q_lab_meet_order_1_0_0
#print axioms q_lab_meet_order_1_0_0_contract
#print axioms q_lab_meet_order_1_0_alt_0
#print axioms q_lab_meet_order_1_0_alt_0_contract
#print axioms q_lab_meet_order_2_0_law_lab_meet_order_2_s0
#print axioms q_lab_meet_order_2_0_law_lab_meet_order_2_s1
#print axioms q_lab_meet_order_2_0_0
#print axioms q_lab_meet_order_3_0_law_lab_meet_order_3_s0
#print axioms q_lab_meet_order_3_0_law_lab_meet_order_3_s1
#print axioms q_lab_meet_order_3_0_law_lab_meet_order_3_s2
#print axioms q_lab_meet_order_3_0_0
#print axioms q_lab_bounds_1_0_0
#print axioms q_lab_strict_chain_1_0_0
#print axioms q_lab_overdraft_2_0_0
#print axioms q_lab_overdraft_2_0_1
#print axioms q_lab_overdraft_2_0_0_contract
#print axioms q_lab_overdraft_1_0_0
#print axioms q_lab_overdraft_1_0_1
#print axioms q_lab_overdraft_1_0_2
#print axioms q_lab_overdraft_1_0_3
#print axioms q_lab_overdraft_1_0_0_contract
#print axioms q_lab_mirror_1_0_0
#print axioms q_lab_mirror_1_0_0_contract
#print axioms q_lab_distance_1_0_0
#print axioms q_lab_distance_1_0_0_contract
#print axioms q_lab_distance_1_0_alt_0
#print axioms q_lab_distance_1_0_alt_0_contract
#print axioms q_lab_merge_1_0_0
#print axioms q_lab_merge_1_0_0_contract
#print axioms q_lab_cross_1_0_0
#print axioms q_lab_cross_1_0_0_contract
#print axioms q_lab_cross_1_0_0_law1
#print axioms q_lab_separation_1_0_0
#print axioms q_lab_separation_1_0_0_contract
#print axioms q_lab_separation_1_0_alt_0
#print axioms q_lab_separation_1_0_alt_0_contract
#print axioms q_lab_symmetry_1_0_0
#print axioms q_lab_symmetry_1_0_1
#print axioms q_lab_symmetry_1_0_0_contract
#print axioms q_lab_symmetry_2_0_0
#print axioms q_lab_symmetry_2_0_1
#print axioms q_lab_symmetry_2_0_2
#print axioms q_lab_symmetry_2_0_0_contract
#print axioms q_lab_fraction_2_0_0
#print axioms q_lab_fraction_2_0_0_contract
#print axioms q_lab_fraction_1_0_0
#print axioms q_lab_fraction_1_0_1
#print axioms q_lab_fraction_1_0_2
#print axioms q_lab_fraction_1_0_0_contract
#print axioms q_lab_reciprocal_1_0_0
#print axioms q_lab_reciprocal_1_0_0_contract
#print axioms q_lab_reciprocal_1_0_0_law1
#print axioms q_lab_opposite_1_0_0
#print axioms q_lab_opposite_1_0_0_contract
#print axioms q_lab_unit_1_0_0
#print axioms q_lab_unit_1_0_0_contract
#print axioms q_lab_unit_1_0_0_law1
#print axioms q_lab_product_1_0_0
#print axioms q_lab_product_1_0_0_contract
#print axioms q_lab_product_1_0_0_law1
#print axioms q_lab_product_1_0_0_law2
#print axioms q_lab_product_1_0_0_law3
#print axioms q_lab_unit_sides_1_0_0
#print axioms q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s1
#print axioms q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s3
#print axioms q_lab_cancel_fraction_1_0_0
#print axioms q_lab_left_inverse_1_0_law_lab_left_inverse_1_s0
#print axioms q_lab_left_inverse_1_0_law_lab_left_inverse_1_s2
#print axioms q_lab_left_inverse_1_0_law_lab_left_inverse_1_s3
#print axioms q_lab_left_inverse_1_0_0
#print axioms q_lab_unique_1_0_0
#print axioms q_lab_identify_1_0_0
#print axioms q_lab_common_1_0_0
#print axioms q_lab_common_1_0_0_contract
#print axioms q_lab_divide_1_0_0
#print axioms q_lab_divide_1_0_0_contract
#print axioms q_lab_inside_1_0_0
#print axioms q_lab_inside_1_0_0_contract
#print axioms q_lab_inside_1_0_alt_0
#print axioms q_lab_inside_1_0_alt_0_contract
#print axioms q_lab_affine_1_0_0
#print axioms q_lab_affine_1_0_0_contract
#print axioms q_lab_affine_2_0_0
#print axioms q_lab_affine_2_0_1
#print axioms q_lab_affine_2_0_2
#print axioms q_lab_affine_2_0_3
#print axioms q_lab_affine_2_0_4
#print axioms q_lab_affine_2_0_0_contract
#print axioms q_lab_affine_3_0_0
#print axioms q_lab_affine_3_0_0_contract
#print axioms q_lab_hole_1_0_0
#print axioms q_lab_hole_1_0_1
#print axioms q_lab_hole_1_0_0_contract
#print axioms q_lab_refine_1_0_0
#print axioms q_lab_refine_1_0_1
#print axioms q_lab_refine_1_0_0_contract
#print axioms q_lab_refine_2_0_0
#print axioms q_lab_refine_2_0_0_contract
#print axioms q_lab_lists_1_0_0
#print axioms q_lab_lists_1_0_0_contract
#print axioms q_lab_lists_1_0_alt_0
#print axioms q_lab_lists_1_0_alt_0_contract
#print axioms q_lab_lists_2_0_0
#print axioms q_lab_lists_2_0_0_start
#print axioms q_lab_lists_2_0_0_step
#print axioms q_lab_lists_2_0_0_contract
#print axioms q_lab_total_1_0_0
#print axioms q_lab_total_1_0_0_start
#print axioms q_lab_total_1_0_0_step
#print axioms q_lab_total_1_0_0_contract
#print axioms q_lab_total_1_0_alt_0
#print axioms q_lab_total_1_0_alt_0_start
#print axioms q_lab_total_1_0_alt_0_step
#print axioms q_lab_total_1_0_alt_0_contract
#print axioms q_lab_inventory_2_0_0
#print axioms q_lab_inventory_2_0_0_contract
#print axioms q_lab_inventory_1_0_0
#print axioms q_lab_inventory_1_0_0_contract
#print axioms q_lab_halves_1_0_0
#print axioms q_lab_halves_1_0_0_start
#print axioms q_lab_halves_1_0_0_step
#print axioms q_lab_halves_1_0_0_contract
#print axioms q_lab_reduce_1_0_0
#print axioms q_lab_reduce_1_0_1
#print axioms q_lab_reduce_1_0_0_contract
#print axioms q_lab_reduce_1_0_0_law1
#print axioms q_lab_reduce_1_0_0_law2
#print axioms q_lab_descent_1_0_0
#print axioms q_lab_least_1_0_0
#print axioms q_lab_digits_1_0_0
#print axioms q_lab_digits_1_0_0_start
#print axioms q_lab_digits_1_0_0_step
#print axioms q_lab_digits_1_0_0_contract
#print axioms q_lab_square_sign_2_0_0
#print axioms q_lab_square_sign_2_0_0_contract
#print axioms q_lab_square_sign_2_0_0_law1
#print axioms q_lab_square_sign_1_0_0
#print axioms q_lab_square_sign_1_0_1
#print axioms q_lab_square_sign_1_0_0_contract
#print axioms q_lab_overflow_1_0_0
#print axioms q_lab_overflow_1_0_1
#print axioms q_lab_overflow_1_0_2
#print axioms q_lab_overflow_1_0_3
#print axioms q_lab_overflow_1_0_0_contract
#print axioms q_lab_bit_depth_1_0_law_lab_bit_depth_1_s2
#print axioms q_lab_bit_depth_1_0_0
#print axioms q_lab_square_even_1_0_s0
#print axioms q_lab_square_even_1_0_law_lab_square_even_1_s2
#print axioms q_lab_square_even_1_0_0
#print axioms q_lab_split_even_1_0_0
#print axioms q_lab_smaller_1_0_law_lab_smaller_1_s0
#print axioms q_lab_smaller_1_0_law_lab_smaller_1_s1
#print axioms q_lab_smaller_1_0_law_lab_smaller_1_s2
#print axioms q_lab_smaller_1_0_law_lab_smaller_1_s3
#print axioms q_lab_smaller_1_0_law_lab_smaller_1_s4
#print axioms q_lab_smaller_1_0_0
#print axioms q_lab_scale_down_1_0_law_lab_scale_down_1_s0
#print axioms q_lab_scale_down_1_0_law_lab_scale_down_1_s1
#print axioms q_lab_scale_down_1_0_0
#print axioms q_lab_drop_1_0_law_lab_drop_1_s0
#print axioms q_lab_drop_1_0_law_lab_drop_1_s1
#print axioms q_lab_drop_1_0_0
#print axioms q_s2_6_sqrt_1_0_s0
#print axioms q_s2_6_sqrt_1_0_0
#print axioms q_s2_6_sqrt_2_0_s1
#print axioms q_s2_6_sqrt_2_0_s2
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s3
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s4
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s5
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s6
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s7
#print axioms q_s2_6_sqrt_2_0_0
