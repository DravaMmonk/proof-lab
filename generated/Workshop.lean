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
theorem factorRem (x : Nat) : mod2 (x*x) = mod2 (x%2 * (x%2)) := Nat.mul_mod x x 2
theorem parity (x : Nat) : x % 2 = 0 ∨ x % 2 = 1 := by omega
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

-- Integer induction with a reversible successor step. The two directions
-- are separate premises: forward induction alone cannot reach -1.
theorem walkZ (P : Int → Prop) (base : P 0)
    (up : ∀ b, P b → P (b + 1)) (down : ∀ b, P (b + 1) → P b) (z : Int) : P z := by
  cases z with
  | ofNat n =>
    induction n with
    | zero => exact base
    | succ n ih => exact up n ih
  | negSucc n =>
    induction n with
    | zero => exact down (-1) (by simpa using base)
    | succ n ih =>
      apply down
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      exact ih

theorem mulStep (a b : Int) : a * (b+1) = a*b+a := by rw [Int.mul_add, Int.mul_one]
theorem stepMul (b a : Int) : (b+1) * a = b*a+a := by rw [Int.add_mul, Int.one_mul]
theorem eraseLast (a b c : Int) (e : a+c = b+c) : a=b := by omega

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


-- lab-boarding / 1
theorem q_lab_boarding_1_0_0 (n : Nat) (price : Nat) (count : n = 3) (ticket : price = 3) : n = 3 := count

-- lab-boarding / 2
theorem q_lab_boarding_2_0_0 (n : Nat) (price : Nat) (count : n = 3) (ticket : price = 3) : n = 3 := count
theorem q_lab_boarding_2_0_1 (n : Nat) (price : Nat) (count : n = 3) (ticket : price = 3) : price = 3 := ticket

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

-- lab-again-twice / 1
noncomputable def q_lab_again_twice_1_0_0 (x : Bool) (f : Bool → Bool) : Bool := Function.comp f f x
theorem q_lab_again_twice_1_0_0_contract (x : Bool) (f : Bool → Bool) : ((q_lab_again_twice_1_0_0 x f) = (f (f x))) := by
  unfold q_lab_again_twice_1_0_0
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-round-trip / 1
noncomputable def q_lab_round_trip_1_0_0 (f : Bool → Bool) (g : Bool → Bool) : Bool → Bool := Function.comp g f
noncomputable def q_lab_round_trip_1_0_1 (f : Bool → Bool) (g : Bool → Bool) : Bool → Bool := Function.comp f g
theorem q_lab_round_trip_1_0_0_contract (f : Bool → Bool) (g : Bool → Bool) (x : Bool) : (((q_lab_round_trip_1_0_0 f g) x) = (g (f x))) ∧ (((q_lab_round_trip_1_0_1 f g) x) = (f (g x))) := by
  unfold q_lab_round_trip_1_0_0 q_lab_round_trip_1_0_1
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-round-trip / 2
noncomputable def q_lab_round_trip_2_0_0 : Bool → Bool := fun _ => true
noncomputable def q_lab_round_trip_2_0_1 : Bool → Bool := fun _ => false
theorem q_lab_round_trip_2_0_0_contract (x : Bool) : (((q_lab_round_trip_2_0_1) ((q_lab_round_trip_2_0_0) x)) ≠ ((q_lab_round_trip_2_0_0) ((q_lab_round_trip_2_0_1) x))) := by
  unfold q_lab_round_trip_2_0_0 q_lab_round_trip_2_0_1
  cases x <;> (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_round_trip_2_0_alt_0 : Bool → Bool := fun _ => false
noncomputable def q_lab_round_trip_2_0_alt_1 : Bool → Bool := fun _ => true
theorem q_lab_round_trip_2_0_alt_0_contract (x : Bool) : (((q_lab_round_trip_2_0_alt_1) ((q_lab_round_trip_2_0_alt_0) x)) ≠ ((q_lab_round_trip_2_0_alt_0) ((q_lab_round_trip_2_0_alt_1) x))) := by
  unfold q_lab_round_trip_2_0_alt_0 q_lab_round_trip_2_0_alt_1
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

-- lab-absurd / 1
theorem q_lab_absurd_1_0_0 (P : Prop) : False → P := fun (h : False) => False.elim h

-- lab-absurd / 2
theorem q_lab_absurd_2_0_0 (P Q : Prop) (paid : P) (unpaid : P → False) : Q := False.elim (unpaid paid)

-- lab-deny-proof / 1
theorem q_lab_deny_proof_1_0_0 (P Q : Prop) (nq : Q → False) (f : P → Q) : P → False := Function.comp nq f
theorem q_lab_deny_proof_1_0_alt_0 (P Q : Prop) (nq : Q → False) (f : P → Q) : P → False := fun (h : P) => nq (f h)

-- lab-deny-proof / 2
theorem q_lab_deny_proof_2_0_0 (P Q : Prop) : (P → Q) → (Q → False) → P → False := fun (h : P → Q) => fun (h₂ : Q → False) => Function.comp h₂ h

-- lab-reverse-promise / 1
noncomputable def q_lab_reverse_promise_1_0_0 : Prop := False
noncomputable def q_lab_reverse_promise_1_0_1 : Prop := True
theorem q_lab_reverse_promise_1_0_0_contract : ((q_lab_reverse_promise_1_0_0) → (q_lab_reverse_promise_1_0_1)) ∧ (¬ ((q_lab_reverse_promise_1_0_1) → (q_lab_reverse_promise_1_0_0))) := by
  unfold q_lab_reverse_promise_1_0_0 q_lab_reverse_promise_1_0_1
  decide +kernel
noncomputable def q_lab_reverse_promise_1_0_alt_0 : Prop := False
noncomputable def q_lab_reverse_promise_1_0_alt_1 : Prop := (¬ False)
theorem q_lab_reverse_promise_1_0_alt_0_contract : ((q_lab_reverse_promise_1_0_alt_0) → (q_lab_reverse_promise_1_0_alt_1)) ∧ (¬ ((q_lab_reverse_promise_1_0_alt_1) → (q_lab_reverse_promise_1_0_alt_0))) := by
  unfold q_lab_reverse_promise_1_0_alt_0 q_lab_reverse_promise_1_0_alt_1
  decide +kernel

-- lab-apply-evidence / 1
theorem q_lab_apply_evidence_1_0_0 (P Q R : Prop) (h : P) (f : P → Q) (g : Q → R) : Q := f h
theorem q_lab_apply_evidence_1_0_1 (P Q R : Prop) (h : P) (f : P → Q) (g : Q → R) : R := g (f h)

-- lab-assume / 1
theorem q_lab_assume_1_0_0 (P Q R : Prop) (h : P) (f : Q → P → R) : Q → R := fun (h₂ : Q) => f h₂ h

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

-- lab-both / 2
theorem q_lab_both_2_0_0 (P Q : Prop) (hq : Q) (hp : P) : P ∧ Q := And.intro hp hq

-- lab-both / 3
theorem q_lab_both_3_0_0 (P : Prop) (h : P) : P ∧ True := And.intro h True.intro

-- lab-fan / 1
theorem q_lab_fan_1_0_0 (P Q R : Prop) (ticket : P → Q) (seat : P → R) : P → Q ∧ R := fun (h : P) => And.intro (ticket h) (seat h)

-- lab-fan / 2
theorem q_lab_fan_2_0_0 (P Q R S : Prop) (f : P → R) (g : Q → S) : P ∧ Q → R ∧ S := fun (h : P ∧ Q) => And.intro (f (And.left h)) (g (And.right h))

-- lab-dispatch / 1
theorem q_lab_dispatch_1_0_0 (P Q R S : Prop) (ticket : P ∧ Q) (f : P → R) (g : Q → S) : S ∧ R := And.intro (And.right (q_lab_fan_2_0_0 _ _ _ _ f g ticket)) (And.left (q_lab_fan_2_0_0 _ _ _ _ f g ticket))
theorem q_lab_dispatch_1_0_alt_0 (P Q R S : Prop) (ticket : P ∧ Q) (f : P → R) (g : Q → S) : S ∧ R := And.intro (g (And.right ticket)) (f (And.left ticket))

-- lab-dispatch / 2
theorem q_lab_dispatch_2_0_0 (P Q R S : Prop) (f : P ∧ Q → R) (g : P ∧ Q → S) : Q ∧ P → S ∧ R := fun (h : Q ∧ P) => q_lab_fan_1_0_0 _ _ _ g f (And.intro (And.right h) (And.left h))

-- lab-negative-chain / 1
theorem q_lab_negative_chain_1_0_0 (P Q R : Prop) (f : P → Q) (g : Q → R) (nr : R → False) : P → False := q_lab_deny_proof_2_0_0 _ _ (Function.comp g f) (nr)
theorem q_lab_negative_chain_1_0_alt_0 (P Q R : Prop) (f : P → Q) (g : Q → R) (nr : R → False) : P → False := q_lab_deny_proof_2_0_0 _ _ (f) (q_lab_deny_proof_2_0_0 _ _ (g) (nr))

-- lab-negative-chain / 2
theorem q_lab_negative_chain_2_0_0 (P Q R : Prop) (f : P → Q) (g : P → R) (h : R ∧ Q → False) : P → False := q_lab_deny_proof_2_0_0 _ _ (q_lab_fan_1_0_0 _ _ _ g f) (h)
theorem q_lab_negative_chain_2_0_alt_0 (P Q R : Prop) (f : P → Q) (g : P → R) (h : R ∧ Q → False) : P → False := fun (h₂ : P) => h (And.intro (g h₂) (f h₂))

-- lab-negative-chain / 3
theorem q_lab_negative_chain_3_0_0 (P Q R S : Prop) (f : P → R) (g : Q → S) (blocked : S ∧ R → False) : P ∧ Q → False := q_lab_deny_proof_2_0_0 _ _ (q_lab_fan_2_0_0 _ _ _ _ f g) (fun (h : R ∧ S) => blocked (And.intro (And.right h) (And.left h)))

-- lab-either / 1
noncomputable def q_lab_either_1_0_0 (a : Prop) (b : Prop) : Prop := (a ∨ b)
noncomputable def q_lab_either_1_0_1 (a : Prop) (b : Prop) : Prop := (a ∧ b)
theorem q_lab_either_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_either_1_0_0 a b) ↔ (a ∨ b)) ∧ ((q_lab_either_1_0_1 a b) ↔ (a ∧ b)) := by
  unfold q_lab_either_1_0_0 q_lab_either_1_0_1
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-again-promise / 1
noncomputable def q_lab_again_promise_1_0_0 (a : Prop) (b : Prop) : Prop := (((¬ a)) ∨ b)
theorem q_lab_again_promise_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_again_promise_1_0_0 a b) ↔ (a → b)) := by
  unfold q_lab_again_promise_1_0_0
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

-- lab-encode-or / 1
noncomputable def q_lab_encode_or_1_0_0 (a : Prop) (b : Prop) : Prop := (((a → False)) → b)
theorem q_lab_encode_or_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_encode_or_1_0_0 a b) ↔ (a ∨ b)) := by
  unfold q_lab_encode_or_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_encode_or_1_0_alt_0 (a : Prop) (b : Prop) : Prop := (((a → b)) → b)
theorem q_lab_encode_or_1_0_alt_0_contract (a : Prop) (b : Prop) : ((q_lab_encode_or_1_0_alt_0 a b) ↔ (a ∨ b)) := by
  unfold q_lab_encode_or_1_0_alt_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-two-doors / 1
theorem q_lab_two_doors_1_0_0 (P Q R : Prop) (h : P ∨ Q) (u : P → R → False) (v : Q → R → False) : R → False := (fun z₀ => Or.elim z₀ u v) h

-- lab-two-doors / 2
theorem q_lab_two_doors_2_0_0 (P Q R S : Prop) (h : P ∨ Q) (f : P → S) (g : Q → S) (bad : R → S → False) : R → False := fun (h₂ : R) => bad h₂ ((fun z₀ => Or.elim z₀ f g) h)

-- lab-equiv / 1
noncomputable def q_lab_equiv_1_0_0 (a : Prop) (b : Prop) : Prop := (((a → b)) ∧ ((b → a)))
theorem q_lab_equiv_1_0_0_contract (a : Prop) (b : Prop) : ((q_lab_equiv_1_0_0 a b) ↔ (a ↔ b)) := by
  unfold q_lab_equiv_1_0_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind
noncomputable def q_lab_equiv_1_0_alt_0 (a : Prop) (b : Prop) : Prop := (((a ∧ b)) ∨ ((((¬ a)) ∧ ((¬ b)))))
theorem q_lab_equiv_1_0_alt_0_contract (a : Prop) (b : Prop) : ((q_lab_equiv_1_0_alt_0 a b) ↔ (a ↔ b)) := by
  unfold q_lab_equiv_1_0_alt_0
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-iff-directions / 1
theorem q_lab_iff_directions_1_0_0 (P Q : Prop) (h : (P → Q) ∧ (Q → P)) (q : Q) : P := And.right h q

-- lab-iff-directions / 2
theorem q_lab_iff_directions_2_0_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) (k : (Q → R) ∧ (R → Q)) : (P → R) ∧ (R → P) := And.intro (Function.comp (And.left k) (And.left h)) (Function.comp (And.right h) (And.right k))
theorem q_lab_iff_directions_2_0_alt_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) (k : (Q → R) ∧ (R → Q)) : (P → R) ∧ (R → P) := And.intro (fun (h₂ : P) => And.left k (And.left h h₂)) (fun (h₃ : R) => And.right h (And.right k h₃))

-- lab-bridge / 1
theorem q_lab_bridge_1_0_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) (k : (R → Q) ∧ (Q → R)) : (P → R) ∧ (R → P) := q_lab_iff_directions_2_0_0 _ _ _ h (And.intro (And.right k) (And.left k))

-- lab-bridge / 2
theorem q_lab_bridge_2_0_0 (P Q R S : Prop) (h : (P → Q) ∧ (Q → P)) (k : (R → Q) ∧ (Q → R)) (s : (S → R) ∧ (R → S)) : (S → P) ∧ (P → S) := q_lab_iff_directions_2_0_0 _ _ _ s (q_lab_iff_directions_2_0_0 _ _ _ k (And.intro (And.right h) (And.left h)))

-- lab-twin / 1
theorem q_lab_twin_1_0_0 (P Q : Prop) : ((P ∧ Q) → (Q ∧ P)) ∧ ((Q ∧ P) → (P ∧ Q)) := And.intro (fun (h : P ∧ Q) => And.intro (And.right h) (And.left h)) (fun (h₂ : Q ∧ P) => And.intro (And.right h₂) (And.left h₂))

-- lab-twin / 2
theorem q_lab_twin_2_0_0 (P Q R : Prop) (h : (P → Q) ∧ (Q → P)) : ((P ∧ R) → (Q ∧ R)) ∧ ((Q ∧ R) → (P ∧ R)) := And.intro (q_lab_fan_2_0_0 _ _ _ _ (And.left h) id) (q_lab_fan_2_0_0 _ _ _ _ (And.right h) id)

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

-- lab-again-reading / 1
theorem q_lab_again_reading_1_0_0 (A B : Type) (a b c : A) (h : a = b) (k : c = b) (f : A → B) : f a = f c := congrArg f (Eq.trans h (Eq.symm k))
theorem q_lab_again_reading_1_0_alt_0 (A B : Type) (a b c : A) (h : a = b) (k : c = b) (f : A → B) : f a = f c := Eq.trans (congrArg f h) (Eq.symm (congrArg f k))

-- lab-retract / 1
theorem q_lab_retract_1_0_0 (A B : Type) (f : A → B) (g : B → A) (x : A) (y : A) (r : ∀ z : A, g (f z) = z) (h : f x = f y) : x = y := Eq.trans (Eq.symm (r x)) (Eq.trans (congrArg g h) (r y))

-- lab-retract / 2
theorem q_lab_retract_2_0_0 (A : Type) (f : A → A) (g : A → A) (ff : ∀ x : A, f (f x) = x) (gg : ∀ x : A, g (g x) = x) (swap : ∀ x : A, f (g x) = g (f x)) : ∀ y : A, f (g (f (g y))) = y := fun (x : A) => Eq.trans (congrArg f (Eq.symm (swap (g x)))) (Eq.trans (ff (g (g x))) (gg x))
theorem q_lab_retract_2_0_alt_0 (A : Type) (f : A → A) (g : A → A) (ff : ∀ x : A, f (f x) = x) (gg : ∀ x : A, g (g x) = x) (swap : ∀ x : A, f (g x) = g (f x)) : ∀ y : A, f (g (f (g y))) = y := fun (x : A) => Eq.trans (congrArg f (congrArg g (swap x))) (Eq.trans (congrArg f (gg (f x))) (ff x))

-- lab-logic-boundary / 1
noncomputable def q_lab_logic_boundary_1_0_0 (a : Prop) (b : Prop) : Prop := ((a → b) ∧ (b → a))
noncomputable def q_lab_logic_boundary_1_0_1 (a : Prop) (b : Prop) : Prop := (¬ (((a → b) ∧ (b → a))))
theorem q_lab_logic_boundary_1_0_0_contract (a : Prop) (b : Prop) : (¬ ((q_lab_logic_boundary_1_0_0 a b) ∧ (q_lab_logic_boundary_1_0_1 a b))) ∧ ((q_lab_logic_boundary_1_0_0 a b) ∨ (q_lab_logic_boundary_1_0_1 a b)) ∧ (a → ((q_lab_logic_boundary_1_0_0 a b) ↔ b)) ∧ ((¬ a) → ((q_lab_logic_boundary_1_0_1 a b) ↔ b)) := by
  unfold q_lab_logic_boundary_1_0_0 q_lab_logic_boundary_1_0_1
  (try simp [Bool.forall_bool, Bool.exists_bool, Function.comp]) <;> grind

-- lab-logic-boundary / 2
theorem q_lab_logic_boundary_2_0_0 (P Q : Prop) (k : (P → Q) → P) : P := Classical.byContradiction (fun (h : P → False) => h (k (fun (h₂ : P) => False.elim (h h₂))))

-- lab-pivot / 1
theorem q_lab_pivot_1_0_0 (P Q R S : Prop) (h : P ∨ Q) (f : P → (R → False) → False) (g : Q → (S → False) → False) : R ∨ S := (fun z₀ => Or.elim z₀ (fun (h₂ : P) => Or.inl (Classical.byContradiction (f h₂))) (fun (h₃ : Q) => Or.inr (Classical.byContradiction (g h₃)))) h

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

-- lab-lockstep / 1
theorem q_lab_lockstep_1_0_0 (p : Nat → Prop) (q : Nat → Prop) (a : p 0) (b : q 0) (f : ∀ i : Nat, p i → q (Nat.succ i)) (g : ∀ i : Nat, q i → p (Nat.succ i)) : ∀ i : Nat, p i ∧ q i := q_lab_principle_1_0_0 (fun (x : Nat) => ((p x) ∧ (q x))) (And.intro a b) (fun (x₂ : Nat) => fun (h : p x₂ ∧ q x₂) => And.intro (g x₂ (And.right h)) (f x₂ (And.left h)))

-- lab-mutual / 1
noncomputable abbrev q_lab_mutual_1_0_law_lab_mutual_1_s8 (p : Nat → Prop) (q : Nat → Prop) (m : Nat) (n : Nat) (a : p 0) (b : q 0) (f : ∀ i : Nat, p i → q (Nat.succ i)) (g : ∀ i : Nat, q i → p (Nat.succ i)) : p 0 → q 0 → (∀ i : Nat, p i → q (Nat.succ i)) → (∀ i : Nat, q i → p (Nat.succ i)) → ∀ i : Nat, p i ∧ q i := q_lab_lockstep_1_0_0 p q
theorem q_lab_mutual_1_0_0 (p : Nat → Prop) (q : Nat → Prop) (m : Nat) (n : Nat) (a : p 0) (b : q 0) (f : ∀ i : Nat, p i → q (Nat.succ i)) (g : ∀ i : Nat, q i → p (Nat.succ i)) : p m ∧ q n := And.intro (And.left ((show p 0 → q 0 → (∀ i : Nat, p i → q (Nat.succ i)) → (∀ i : Nat, q i → p (Nat.succ i)) → ∀ i : Nat, p i ∧ q i from q_lab_lockstep_1_0_0 p q) a b f g m)) (And.right ((show p 0 → q 0 → (∀ i : Nat, p i → q (Nat.succ i)) → (∀ i : Nat, q i → p (Nat.succ i)) → ∀ i : Nat, p i ∧ q i from q_lab_lockstep_1_0_0 p q) a b f g n))
theorem q_lab_mutual_1_0_alt_0 (p : Nat → Prop) (q : Nat → Prop) (m : Nat) (n : Nat) (a : p 0) (b : q 0) (f : ∀ i : Nat, p i → q (Nat.succ i)) (g : ∀ i : Nat, q i → p (Nat.succ i)) : p m ∧ q n := And.intro (And.left (q_lab_principle_1_0_0 (fun (x : Nat) => ((p x) ∧ (q x))) (And.intro a b) (fun (x₂ : Nat) => fun (h : p x₂ ∧ q x₂) => And.intro (g x₂ (And.right h)) (f x₂ (And.left h))) m)) (And.right (q_lab_principle_1_0_0 (fun (x : Nat) => ((p x) ∧ (q x))) (And.intro a b) (fun (x₂ : Nat) => fun (h : p x₂ ∧ q x₂) => And.intro (g x₂ (And.right h)) (f x₂ (And.left h))) n))

-- lab-is-zero / 1
noncomputable def q_lab_is_zero_1_0_0 : Nat → Bool := Nat.rec (motive := fun _ => Bool) true (fun (x : Nat) => fun (x₂ : Bool) => false)
theorem q_lab_is_zero_1_0_0_start : q_lab_is_zero_1_0_0 0 = true := rfl
theorem q_lab_is_zero_1_0_0_step (n : Nat) : q_lab_is_zero_1_0_0 (Nat.succ n) = false := rfl
theorem q_lab_is_zero_1_0_0_contract (n : Nat) : q_lab_is_zero_1_0_0 n = (n == 0) := by cases n <;> rfl
noncomputable def q_lab_is_zero_1_0_alt_0 : Nat → Bool := Nat.rec (motive := fun _ => Bool) true (fun _ => fun _ => false)
theorem q_lab_is_zero_1_0_alt_0_start : q_lab_is_zero_1_0_alt_0 0 = true := rfl
theorem q_lab_is_zero_1_0_alt_0_step (n : Nat) : q_lab_is_zero_1_0_alt_0 (Nat.succ n) = false := rfl
theorem q_lab_is_zero_1_0_alt_0_contract (n : Nat) : q_lab_is_zero_1_0_alt_0 n = (n == 0) := by cases n <;> rfl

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

-- lab-timer / 1
noncomputable def q_lab_timer_1_0_0 (a : Nat) (n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.pred n) a ((n == 0))
theorem q_lab_timer_1_0_0_contract (a : Nat) (n : Nat) : ((q_lab_timer_1_0_0 a n) = (Bool.rec (motive := fun _ => Nat) (n - 1) a (n == 0))) := by
  unfold q_lab_timer_1_0_0
  cases n <;> rfl

-- lab-timer / 2
noncomputable def q_lab_timer_2_0_0 (a : Nat) : Nat → Nat := q_07_rec_iterate_0_0 _ a (fun (x : Nat) => Bool.rec (motive := fun _ => Nat) (Nat.pred x) a ((x == 0)))
theorem q_lab_timer_2_0_0_start (a : Nat) : q_lab_timer_2_0_0 a 0 = a := rfl
theorem q_lab_timer_2_0_0_step (a : Nat) (n : Nat) : q_lab_timer_2_0_0 a (Nat.succ n) = (Bool.rec (motive := fun _ => Nat) ((q_lab_timer_2_0_0 a n) - 1) a ((q_lab_timer_2_0_0 a n) == 0)) := rfl
theorem q_lab_timer_2_0_0_contract (a : Nat) (n : Nat) : q_lab_timer_2_0_0 a (a + 1 + n) = q_lab_timer_2_0_0 a n := by
  have down : ∀ i, i ≤ a → q_lab_timer_2_0_0 a i = a - i := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ k ih =>
      intro h
      rw [q_lab_timer_2_0_0_step, ih (by omega)]
      have pos : (a - k == 0) = false := by simp; omega
      rw [pos]
      change a - k - 1 = a - (k + 1)
      omega
  induction n with
  | zero =>
    change q_lab_timer_2_0_0 a (Nat.succ a) = _
    rw [q_lab_timer_2_0_0_step, down a (Nat.le_refl _), Nat.sub_self]
    rfl
  | succ n ih =>
    rw [Nat.add_succ, q_lab_timer_2_0_0_step, q_lab_timer_2_0_0_step, ih]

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

-- lab-join / 1
noncomputable def q_lab_join_1_0_0 (a : Nat) : Nat := (a + a)
theorem q_lab_join_1_0_0_contract (a : Nat) : ((q_lab_join_1_0_0 a) = (a + a)) := by
  unfold q_lab_join_1_0_0
  grind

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

-- lab-left-zero / 1
noncomputable abbrev q_lab_left_zero_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_left_zero_1_0_0 : ∀ n : Nat, 0 + n = n := Nat.rec (motive := (fun n : Nat => 0 + n = n)) (q_s2_2_count_1_0_0_law2 ((0 : Nat))) (fun (x : Nat) => fun (h : 0 + x = x) => Eq.trans (q_s2_2_count_1_0_0_law3 ((0 : Nat)) x) (congrArg Nat.succ h))

-- lab-shift / 1
noncomputable abbrev q_lab_shift_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_shift_1_0_0 : ∀ m : Nat, ∀ n : Nat, Nat.succ m + n = Nat.succ (m + n) := fun (x : Nat) => Nat.rec (motive := (fun n : Nat => Nat.succ x + n = Nat.succ (x + n))) (Eq.trans (q_s2_2_count_1_0_0_law2 (Nat.succ x)) (Eq.symm (congrArg Nat.succ (q_s2_2_count_1_0_0_law2 x)))) (fun (x₂ : Nat) => fun (h : Nat.succ x + x₂ = Nat.succ (x + x₂)) => Eq.trans (Eq.trans (q_s2_2_count_1_0_0_law3 (Nat.succ x) x₂) (congrArg Nat.succ h)) (Eq.symm (congrArg Nat.succ (q_s2_2_count_1_0_0_law3 x x₂))))

-- lab-swap / 1
noncomputable abbrev q_lab_swap_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_swap_1_0_0 : ∀ a : Nat, ∀ b : Nat, a + b = b + a := fun (x : Nat) => Nat.rec (motive := (fun b : Nat => x + b = b + x)) (Eq.trans (q_s2_2_count_1_0_0_law2 x) (Eq.symm (q_lab_left_zero_1_0_0 x))) (fun (x₂ : Nat) => fun (h : x + x₂ = x₂ + x) => Eq.trans (Eq.trans (q_s2_2_count_1_0_0_law3 x x₂) (congrArg Nat.succ h)) (Eq.symm (q_lab_shift_1_0_0 x₂ x)))

-- lab-through / 1
theorem q_lab_through_1_0_0 : ∀ a : Nat, ∀ b : Nat, ∀ c : Nat, a + (b + Nat.succ c) = Nat.succ (a + (b + c)) := fun (x : Nat) => fun (x₂ : Nat) => fun (x₃ : Nat) => Eq.trans (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl x) (q_s2_2_count_1_0_0_law3 x₂ x₃)) (q_s2_2_count_1_0_0_law3 x ((x₂ + x₃)))

-- lab-nest / 1
noncomputable abbrev q_lab_nest_1_0_s0 : Nat → Nat := Nat.succ
theorem q_lab_nest_1_0_0 : ∀ a : Nat, ∀ b : Nat, ∀ c : Nat, a + b + c = a + (b + c) := fun (x : Nat) => fun (x₂ : Nat) => Nat.rec (motive := (fun c : Nat => x + x₂ + c = x + (x₂ + c))) (Eq.trans (q_s2_2_count_1_0_0_law2 ((x + x₂))) (Eq.symm (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl x) (q_s2_2_count_1_0_0_law2 x₂)))) (fun (x₃ : Nat) => fun (h : x + x₂ + x₃ = x + (x₂ + x₃)) => Eq.trans (Eq.trans (q_s2_2_count_1_0_0_law3 ((x + x₂)) x₃) (congrArg Nat.succ h)) (Eq.symm (q_lab_through_1_0_0 x x₂ x₃)))

-- lab-rewire / 1
theorem q_lab_rewire_1_0_0 (a : Nat) (b : Nat) (c : Nat) : a + b + c = a + c + b := Eq.trans (Eq.trans (q_lab_nest_1_0_0 a b c) (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl a) (q_lab_swap_1_0_0 (b) (c)))) (Eq.symm (q_lab_nest_1_0_0 a c b))

-- lab-successor / 1
noncomputable abbrev q_lab_successor_1_0_s0 : Nat → Nat := Nat.pred
theorem q_lab_successor_1_0_0 : ∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n := fun (x : Nat) => fun (x₂ : Nat) => fun (h : Nat.succ x = Nat.succ x₂) => Eq.trans (Eq.trans (Eq.symm (q_s2_1_pred_1_0_0_law2 x)) (congrArg Nat.pred h)) (q_s2_1_pred_1_0_0_law2 x₂)

-- lab-successor / 2
noncomputable abbrev q_lab_successor_2_0_law_lab_successor_2_s0 : ∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n := q_lab_successor_1_0_0
noncomputable abbrev q_lab_successor_2_0_law_lab_successor_2_s1 : ∀ n : Nat, Nat.succ n = 0 → False := Nat.succ_ne_zero
theorem q_lab_successor_2_0_0 : ∀ n : Nat, Nat.succ 0 = Nat.succ (Nat.succ n) → False := fun (x : Nat) => fun (h : Nat.succ 0 = Nat.succ (Nat.succ x)) => (show ∀ n : Nat, Nat.succ n = 0 → False from Nat.succ_ne_zero) x (Eq.symm ((show ∀ m : Nat, ∀ n : Nat, Nat.succ m = Nat.succ n → m = n from q_lab_successor_1_0_0) ((0 : Nat)) (Nat.succ x) h))

-- lab-peel / 1
theorem q_lab_peel_1_0_0 : ∀ a : Nat, ∀ b : Nat, ∀ c : Nat, Nat.succ a + b = Nat.succ a + c → a + b = a + c := fun (x : Nat) => fun (x₂ : Nat) => fun (x₃ : Nat) => fun (h : Nat.succ x + x₂ = Nat.succ x + x₃) => q_lab_successor_1_0_0 ((x + x₂)) ((x + x₃)) (Eq.trans (Eq.trans (Eq.symm (q_lab_shift_1_0_0 x x₂)) h) (q_lab_shift_1_0_0 x x₃))

-- lab-cancel / 1
theorem q_lab_cancel_1_0_0 : ∀ b : Nat, ∀ c : Nat, ∀ a : Nat, a + b = a + c → b = c := fun (x : Nat) => fun (x₂ : Nat) => Nat.rec (motive := (fun a : Nat => a + x = a + x₂ → x = x₂)) (fun (h : 0 + x = 0 + x₂) => Eq.trans (Eq.trans (Eq.symm (q_lab_left_zero_1_0_0 x)) h) (q_lab_left_zero_1_0_0 x₂)) (fun (x₄ : Nat) => fun (h₂ : x₄ + x = x₄ + x₂ → x = x₂) => fun (h₃ : Nat.succ x₄ + x = Nat.succ x₄ + x₂) => h₂ (q_lab_peel_1_0_0 x₄ x x₂ h₃))

-- lab-suffix / 1
theorem q_lab_suffix_1_0_0 : ∀ a : Nat, ∀ b : Nat, ∀ u : Nat, a + u = b + u → a = b := fun (x : Nat) => fun (x₂ : Nat) => fun (x₃ : Nat) => fun (h : x + x₃ = x₂ + x₃) => q_lab_cancel_1_0_0 x x₂ x₃ (Eq.trans (Eq.trans (q_lab_swap_1_0_0 (x₃) (x)) h) (q_lab_swap_1_0_0 (x₂) (x₃)))

-- lab-repairs / 1
theorem q_lab_repairs_1_0_0 (a : Nat) (b : Nat) (c : Nat) (u : Nat) (v : Nat) (h : a + u = b + u) (k : b + v = c + v) : a = c := Eq.trans (q_lab_suffix_1_0_0 a b u h) (q_lab_suffix_1_0_0 b c v k)
theorem q_lab_repairs_1_0_alt_0 (a : Nat) (b : Nat) (c : Nat) (u : Nat) (v : Nat) (h : a + u = b + u) (k : b + v = c + v) : a = c := Eq.trans (q_lab_cancel_1_0_0 a b u (Eq.trans (Eq.trans (q_lab_swap_1_0_0 (u) (a)) h) (q_lab_swap_1_0_0 (b) (u)))) (q_lab_cancel_1_0_0 b c v (Eq.trans (Eq.trans (q_lab_swap_1_0_0 (v) (b)) k) (q_lab_swap_1_0_0 (c) (v))))

-- lab-repairs / cross
theorem q_lab_repairs_cross_0_0 (a : Nat) (b : Nat) (c : Nat) (d : Nat) (u : Nat) (v : Nat) (h : a + u = b + u) (k : v + c = v + b) (j : d + v = c + v) : d = a := Eq.trans (Eq.trans (q_lab_suffix_1_0_0 d c v j) (q_lab_cancel_1_0_0 c b v k)) (Eq.symm (q_lab_suffix_1_0_0 a b u h))

-- lab-again-double / 1
noncomputable def q_lab_again_double_1_0_0 (a : Nat) : Nat := ((Nat.succ 1) * a)
theorem q_lab_again_double_1_0_0_contract (a : Nat) : ((q_lab_again_double_1_0_0 a) = (a + a)) := by
  unfold q_lab_again_double_1_0_0
  grind
noncomputable def q_lab_again_double_1_0_alt_0 (a : Nat) : Nat := (a * (Nat.succ 1))
theorem q_lab_again_double_1_0_alt_0_contract (a : Nat) : ((q_lab_again_double_1_0_alt_0 a) = (a + a)) := by
  unfold q_lab_again_double_1_0_alt_0
  grind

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

-- lab-same / 1
noncomputable def q_lab_same_1_0_0 (a : Nat) (b : Nat) : Bool := (((((a - b)) + ((b - a)))) == 0)
theorem q_lab_same_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_same_1_0_0 a b) = (a == b)) := by
  unfold q_lab_same_1_0_0
  apply Bool.eq_iff_iff.mpr; simp; omega
noncomputable def q_lab_same_1_0_alt_0 (a : Nat) (b : Nat) : Bool := Bool.and ((((a - b)) == 0)) ((((b - a)) == 0))
theorem q_lab_same_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_same_1_0_alt_0 a b) = (a == b)) := by
  unfold q_lab_same_1_0_alt_0
  apply Bool.eq_iff_iff.mpr; simp; omega

-- lab-order / 1
noncomputable def q_lab_order_1_0_0 (a : Nat) (b : Nat) : Prop := (((a - b)) = ((0 : Nat)))
theorem q_lab_order_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_order_1_0_0 a b) ↔ (a ≤ b)) := by
  unfold q_lab_order_1_0_0
  first | omega | grind
noncomputable def q_lab_order_1_0_alt_0 (a : Nat) (b : Nat) : Prop := (((0 : Nat)) = ((a - b)))
theorem q_lab_order_1_0_alt_0_contract (a : Nat) (b : Nat) : ((q_lab_order_1_0_alt_0 a b) ↔ (a ≤ b)) := by
  unfold q_lab_order_1_0_alt_0
  first | omega | grind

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

-- lab-reconcile / 1
noncomputable def q_lab_reconcile_1_0_0 (a : Nat) (b : Nat) : Nat := (min a b)
noncomputable def q_lab_reconcile_1_0_1 (a : Nat) (b : Nat) : Nat := (b - a)
noncomputable def q_lab_reconcile_1_0_2 (a : Nat) (b : Nat) : Nat := (a - b)
theorem q_lab_reconcile_1_0_0_contract (a : Nat) (b : Nat) : (((q_lab_reconcile_1_0_0 a b) + (q_lab_reconcile_1_0_2 a b)) = a) ∧ (((q_lab_reconcile_1_0_0 a b) + (q_lab_reconcile_1_0_1 a b)) = b) ∧ ((min (q_lab_reconcile_1_0_1 a b) (q_lab_reconcile_1_0_2 a b)) = 0) := by
  unfold q_lab_reconcile_1_0_0 q_lab_reconcile_1_0_1 q_lab_reconcile_1_0_2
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
noncomputable def q_lab_clamp_2_0_0 (a : Nat) (b : Nat) (x : Nat) : Prop := (¬ ((((x < ((min a b)))) ∨ ((((max a b)) < x)))))
theorem q_lab_clamp_2_0_0_contract (a : Nat) (b : Nat) (x : Nat) : ((q_lab_clamp_2_0_0 a b x) ↔ (((a ≤ x) ∧ (x ≤ b)) ∨ ((b ≤ x) ∧ (x ≤ a)))) := by
  unfold q_lab_clamp_2_0_0
  first | omega | grind
noncomputable def q_lab_clamp_2_0_alt_0 (a : Nat) (b : Nat) (x : Nat) : Prop := (((((min a b)) ≤ x)) ∧ ((x ≤ ((max a b)))))
theorem q_lab_clamp_2_0_alt_0_contract (a : Nat) (b : Nat) (x : Nat) : ((q_lab_clamp_2_0_alt_0 a b x) ↔ (((a ≤ x) ∧ (x ≤ b)) ∨ ((b ≤ x) ∧ (x ≤ a)))) := by
  unfold q_lab_clamp_2_0_alt_0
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

-- lab-bounds / 1
theorem q_lab_bounds_1_0_0 (a : Nat) (b : Nat) (c : Nat) (d : Nat) (h : a ≤ b) (k : b ≤ c) (r : c ≤ d) (s : d ≤ a) : a = c ∧ b = d := And.intro (q_lab_meet_order_2_0_0 Nat _ _ (q_lab_meet_order_3_0_0 Nat _ _ _ (h) (k)) (q_lab_meet_order_3_0_0 Nat _ _ _ (r) (s))) (q_lab_meet_order_2_0_0 Nat _ _ (q_lab_meet_order_3_0_0 Nat _ _ _ (k) (r)) (q_lab_meet_order_3_0_0 Nat _ _ _ (s) (h)))

-- lab-strict-chain / 1
theorem q_lab_strict_chain_1_0_0 (a : Nat) (b : Nat) (c : Nat) (h : a ≤ b ∧ (a = b → False)) (k : b ≤ c) : a ≤ c ∧ (a = c → False) := And.intro (q_lab_meet_order_3_0_0 Nat _ _ _ (And.left h) (k)) (fun (h₂ : a = c) => And.right h (q_lab_meet_order_2_0_0 Nat _ _ (And.left h) (Eq.rec (motive := fun w _ => b ≤ w) k (Eq.symm h₂))))

-- lab-signed / 1
noncomputable def q_lab_signed_1_0_0 (n : Nat) : Int := (Int.ofNat n)
noncomputable def q_lab_signed_1_0_1 (n : Nat) : Int := (Int.negSucc n)
theorem q_lab_signed_1_0_0_contract (n : Nat) : ((q_lab_signed_1_0_0 n) = (Int.ofNat n)) ∧ ((q_lab_signed_1_0_1 n) = (-(Int.ofNat (Nat.succ n)))) := by
  unfold q_lab_signed_1_0_0 q_lab_signed_1_0_1
  exact ⟨rfl, rfl⟩

-- lab-signed / 2
noncomputable def q_lab_signed_2_0_0 (n : Nat) : Int := (Int.negSucc n)
noncomputable def q_lab_signed_2_0_1 (n : Nat) : Int := (Int.ofNat (Nat.succ n))
theorem q_lab_signed_2_0_0_contract (n : Nat) : ((q_lab_signed_2_0_0 n) = (-(Int.ofNat (Nat.succ n)))) ∧ ((q_lab_signed_2_0_1 n) = (Int.ofNat (Nat.succ n))) := by
  unfold q_lab_signed_2_0_0 q_lab_signed_2_0_1
  exact ⟨rfl, rfl⟩

-- lab-int-parts / 1
noncomputable def q_lab_int_parts_1_0_0 (a : Int) : Nat := (Int.rec (motive := fun _ => Nat) id (fun _ => (0 : Nat))) a
theorem q_lab_int_parts_1_0_0_contract (a : Int) : ((q_lab_int_parts_1_0_0 a) = (Int.toNat a)) := by
  unfold q_lab_int_parts_1_0_0
  cases a <;> rfl
noncomputable def q_lab_int_parts_1_0_alt_0 (a : Int) : Nat := (Int.rec (motive := fun _ => Nat) (fun (x : Nat) => x) (fun (x₂ : Nat) => (0 : Nat))) a
theorem q_lab_int_parts_1_0_alt_0_contract (a : Int) : ((q_lab_int_parts_1_0_alt_0 a) = (Int.toNat a)) := by
  unfold q_lab_int_parts_1_0_alt_0
  cases a <;> rfl

-- lab-int-parts / 2
noncomputable def q_lab_int_parts_2_0_0 (a : Int) : Nat := (Int.rec (motive := fun _ => Nat) (fun _ => (0 : Nat)) (fun (x : Nat) => Nat.succ x)) a
theorem q_lab_int_parts_2_0_0_contract (a : Int) : ((q_lab_int_parts_2_0_0 a) = (Int.toNat (-a))) := by
  unfold q_lab_int_parts_2_0_0
  cases a <;> simp <;> omega

-- lab-balance / 1
noncomputable def q_lab_balance_1_0_0 (a : Nat) (b : Nat) : Int := Bool.rec (motive := fun _ => Int) ((Int.negSucc (Nat.pred ((b - a))))) ((Int.ofNat ((a - b)))) ((((b - a)) == 0))
theorem q_lab_balance_1_0_0_contract (a : Nat) (b : Nat) : ((q_lab_balance_1_0_0 a b) = ((Int.ofNat a) - (Int.ofNat b))) := by
  unfold q_lab_balance_1_0_0
  cases h : (b - a == 0) <;> simp at h ⊢ <;> omega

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

-- lab-cross / 1
noncomputable def q_lab_cross_1_0_0 (a : Int) (b : Int) : Int := ((↑((((((Int.toNat a)) * ((Int.toNat b)))) + ((((Int.toNat (-a))) * ((Int.toNat (-b))))))) : Int) - ↑((((((Int.toNat a)) * ((Int.toNat (-b))))) + ((((Int.toNat (-a))) * ((Int.toNat b)))))))
theorem q_lab_cross_1_0_0_contract (a : Int) (b : Int) : ((q_lab_cross_1_0_0 a b) = (a * b)) := by
  unfold q_lab_cross_1_0_0
  simp only [Int.ofNat_sub, Int.natCast_add, Int.natCast_mul]
  have ha : (a.toNat : Int) - (-a).toNat = a := by omega
  have hb : (b.toNat : Int) - (-b).toNat = b := by omega
  grind

-- lab-factor-step / 1
noncomputable abbrev q_lab_factor_step_1_0_law_lab_factor_step_1_s0 : ∀ a : Int, ∀ b : Int, a * (b + 1) = a * b + a := Q.mulStep
noncomputable abbrev q_lab_factor_step_1_0_law_lab_factor_step_1_s1 : ∀ b : Int, ∀ a : Int, (b + 1) * a = b * a + a := Q.stepMul
theorem q_lab_factor_step_1_0_0 : ∀ a : Int, ∀ b : Int, a * b = b * a → a * (b + 1) = (b + 1) * a := fun (x : Int) => fun (x₂ : Int) => fun (h : x * x₂ = x₂ * x) => Eq.trans (Eq.trans ((show ∀ a : Int, ∀ b : Int, a * (b + 1) = a * b + a from Q.mulStep) x x₂) (q_s2_2_addEq_1_0_0 _ _ _ _ _ h (Eq.refl x))) (Eq.symm ((show ∀ b : Int, ∀ a : Int, (b + 1) * a = b * a + a from Q.stepMul) x₂ x))

-- lab-factor-step / 2
noncomputable abbrev q_lab_factor_step_2_0_law_lab_factor_step_2_s0 : ∀ a : Int, ∀ b : Int, a * (b + 1) = a * b + a := Q.mulStep
noncomputable abbrev q_lab_factor_step_2_0_law_lab_factor_step_2_s1 : ∀ b : Int, ∀ a : Int, (b + 1) * a = b * a + a := Q.stepMul
noncomputable abbrev q_lab_factor_step_2_0_law_lab_factor_step_2_s2 : ∀ u : Int, ∀ v : Int, ∀ c : Int, u + c = v + c → u = v := Q.eraseLast
theorem q_lab_factor_step_2_0_0 : ∀ a : Int, ∀ b : Int, a * (b + 1) = (b + 1) * a → a * b = b * a := fun (x : Int) => fun (x₂ : Int) => fun (h : x * (x₂ + 1) = (x₂ + 1) * x) => (show ∀ u : Int, ∀ v : Int, ∀ c : Int, u + c = v + c → u = v from Q.eraseLast) ((x * x₂)) ((x₂ * x)) x (Eq.trans (Eq.trans (Eq.symm ((show ∀ a : Int, ∀ b : Int, a * (b + 1) = a * b + a from Q.mulStep) x x₂)) h) ((show ∀ b : Int, ∀ a : Int, (b + 1) * a = b * a + a from Q.stepMul) x₂ x))

-- lab-turn / 1
noncomputable abbrev q_lab_turn_1_0_s0 : ∀ a : Int, ∀ b : Int, a * b = b * a → a * (b + 1) = (b + 1) * a := q_lab_factor_step_1_0_0
noncomputable abbrev q_lab_turn_1_0_s1 : ∀ a : Int, ∀ b : Int, a * (b + 1) = (b + 1) * a → a * b = b * a := q_lab_factor_step_2_0_0
noncomputable abbrev q_lab_turn_1_0_law_lab_turn_1_s0 : ∀ a : Int, a * 0 = 0 := Int.mul_zero
noncomputable abbrev q_lab_turn_1_0_law_lab_turn_1_s1 : ∀ a : Int, 0 * a = 0 := Int.zero_mul
noncomputable abbrev q_lab_turn_1_0_law_lab_turn_1_s4 : ∀ a : Int, a * 0 = 0 * a → (∀ b : Int, a * b = b * a → a * (b + 1) = (b + 1) * a) → (∀ b : Int, a * (b + 1) = (b + 1) * a → a * b = b * a) → ∀ b : Int, a * b = b * a := fun a => Q.walkZ (fun b => a * b = b * a)
theorem q_lab_turn_1_0_0 : ∀ a : Int, ∀ b : Int, a * b = b * a := fun (x : Int) => (show ∀ a : Int, a * 0 = 0 * a → (∀ b : Int, a * b = b * a → a * (b + 1) = (b + 1) * a) → (∀ b : Int, a * (b + 1) = (b + 1) * a → a * b = b * a) → ∀ b : Int, a * b = b * a from fun a => Q.walkZ (fun b => a * b = b * a)) x (Eq.trans ((show ∀ a : Int, a * 0 = 0 from Int.mul_zero) x) (Eq.symm ((show ∀ a : Int, 0 * a = 0 from Int.zero_mul) x))) (q_lab_factor_step_1_0_0 x) (q_lab_factor_step_2_0_0 x)

-- lab-fraction / 2
noncomputable def q_lab_fraction_2_0_0 : Rat := (Rat.divInt (((↑1 : Int) - ↑((0 : Nat)))) (((↑((1 + 1)) : Int) - ↑((0 : Nat)))))
theorem q_lab_fraction_2_0_0_contract : (0 < (q_lab_fraction_2_0_0)) ∧ ((q_lab_fraction_2_0_0) < 1) := by
  unfold q_lab_fraction_2_0_0
  decide +kernel

-- lab-fraction / 3
noncomputable def q_lab_fraction_3_0_0 (a : Rat) : Int := (Int.ofNat ((Rat.den a)))
theorem q_lab_fraction_3_0_0_contract (a : Rat) : ((q_lab_fraction_3_0_0 a) = (Int.ofNat (Rat.den a))) := by
  unfold q_lab_fraction_3_0_0
  rfl

-- lab-fraction / 1
noncomputable def q_lab_fraction_1_0_0 : Int := ((↑((1 + 1)) : Int) - ↑((0 : Nat)))
noncomputable def q_lab_fraction_1_0_1 : Int := ((↑((((1 + 1)) + ((1 + 1)))) : Int) - ↑((0 : Nat)))
noncomputable def q_lab_fraction_1_0_2 : Int := ((↑((1 + 1)) : Int) - ↑((0 : Nat)))
theorem q_lab_fraction_1_0_0_contract : (1 < (q_lab_fraction_1_0_0)) ∧ (0 < (q_lab_fraction_1_0_1)) ∧ ((q_lab_fraction_1_0_0) ≠ (q_lab_fraction_1_0_1)) ∧ (((1 : Rat) / (↑(q_lab_fraction_1_0_0) : Rat)) = (((↑(q_lab_fraction_1_0_2) : Rat) : Rat) / (↑(q_lab_fraction_1_0_1) : Rat))) := by
  unfold q_lab_fraction_1_0_0 q_lab_fraction_1_0_1 q_lab_fraction_1_0_2
  decide +kernel

-- lab-unit / 1
noncomputable def q_lab_unit_1_0_0 : Rat := (Rat.divInt (((↑1 : Int) - ↑((0 : Nat)))) (((↑1 : Int) - ↑((0 : Nat)))))
theorem q_lab_unit_1_0_0_contract : ((q_lab_unit_1_0_0) = (1 : Rat)) := by
  unfold q_lab_unit_1_0_0
  decide +kernel

-- lab-reciprocal / 1
noncomputable def q_lab_reciprocal_1_0_0 (a : Rat) : Rat := (Rat.divInt ((↑(Rat.den a) : Int)) ((Rat.num a)))
theorem q_lab_reciprocal_1_0_0_contract (a : Rat) : ((q_lab_reciprocal_1_0_0 a) = (((1 : Rat) : Rat) / a)) := by
  unfold q_lab_reciprocal_1_0_0
  rw [Rat.div_def, Rat.one_mul, Rat.inv_def]
theorem q_lab_reciprocal_1_0_0_law1 (x : Rat) : Rat.inv x = Q.frac (Q.den x) (Rat.num x) := by
  change x⁻¹ = _
  rw [← Rat.one_mul x⁻¹, ← Rat.div_def, ← q_lab_reciprocal_1_0_0_contract]
  rfl

-- lab-rescale / 1
noncomputable def q_lab_rescale_1_0_0 : Int := (Int.ofNat ((1 + 1)))
noncomputable def q_lab_rescale_1_0_1 : Int := (Int.ofNat ((((1 + 1)) + ((1 + 1)))))
noncomputable def q_lab_rescale_1_0_2 : Int := (Int.ofNat (Nat.succ ((1 + 1))))
noncomputable def q_lab_rescale_1_0_3 : Int := (Int.ofNat (((Nat.succ ((1 + 1))) + (Nat.succ ((1 + 1))))))
theorem q_lab_rescale_1_0_0_contract : (1 < (q_lab_rescale_1_0_0)) ∧ (1 < (q_lab_rescale_1_0_1)) ∧ (1 < (q_lab_rescale_1_0_2)) ∧ (1 < (q_lab_rescale_1_0_3)) ∧ ((2 * (q_lab_rescale_1_0_0)) = (q_lab_rescale_1_0_1)) ∧ ((2 * (q_lab_rescale_1_0_2)) = (q_lab_rescale_1_0_3)) ∧ ((q_lab_rescale_1_0_1) < (q_lab_rescale_1_0_3)) := by
  unfold q_lab_rescale_1_0_0 q_lab_rescale_1_0_1 q_lab_rescale_1_0_2 q_lab_rescale_1_0_3
  decide +kernel

-- lab-negative-price / 1
noncomputable def q_lab_negative_price_1_0_0 : Rat := (Rat.divInt ((Int.negSucc ((1 + 1)))) ((Int.ofNat ((1 + 1)))))
noncomputable def q_lab_negative_price_1_0_1 : Rat := (((Rat.divInt ((Int.negSucc ((1 + 1)))) ((Int.ofNat ((1 + 1)))))))⁻¹
noncomputable def q_lab_negative_price_1_0_2 : Nat := (Rat.den ((Rat.divInt ((Int.negSucc ((1 + 1)))) ((Int.ofNat ((1 + 1)))))))
theorem q_lab_negative_price_1_0_0_contract : ((q_lab_negative_price_1_0_0) < -1) ∧ (1 < (Rat.den (q_lab_negative_price_1_0_0))) ∧ (((q_lab_negative_price_1_0_0) * (q_lab_negative_price_1_0_1)) = 1) ∧ ((q_lab_negative_price_1_0_2) = (Rat.den (q_lab_negative_price_1_0_0))) := by
  unfold q_lab_negative_price_1_0_0 q_lab_negative_price_1_0_1 q_lab_negative_price_1_0_2
  decide +kernel

-- lab-price-pair / 1
noncomputable def q_lab_price_pair_1_0_0 : Rat := (Rat.divInt ((Int.ofNat 1)) ((Int.ofNat ((1 + 1)))))
noncomputable def q_lab_price_pair_1_0_1 : Rat := (((Rat.divInt ((Int.ofNat 1)) ((Int.ofNat ((1 + 1)))))))⁻¹
noncomputable def q_lab_price_pair_1_0_2 : Int := (Rat.num ((Rat.divInt ((Int.ofNat 1)) ((Int.ofNat ((1 + 1)))))))
noncomputable def q_lab_price_pair_1_0_3 : Int := (↑(Rat.den ((Rat.divInt ((Int.ofNat 1)) ((Int.ofNat ((1 + 1))))))) : Int)
theorem q_lab_price_pair_1_0_0_contract : (0 < (q_lab_price_pair_1_0_0)) ∧ ((q_lab_price_pair_1_0_0) < 1) ∧ (((q_lab_price_pair_1_0_0) * (q_lab_price_pair_1_0_1)) = 1) ∧ ((2 * ((q_lab_price_pair_1_0_0) + (q_lab_price_pair_1_0_1))) = 5) ∧ ((Int.toNat (q_lab_price_pair_1_0_3)) = (Rat.den (q_lab_price_pair_1_0_0))) ∧ (0 < (q_lab_price_pair_1_0_3)) ∧ ((((↑(q_lab_price_pair_1_0_2) : Rat) : Rat) / (↑(q_lab_price_pair_1_0_3) : Rat)) = (q_lab_price_pair_1_0_0)) := by
  unfold q_lab_price_pair_1_0_0 q_lab_price_pair_1_0_1 q_lab_price_pair_1_0_2 q_lab_price_pair_1_0_3
  decide +kernel

-- lab-product / 1
noncomputable def q_lab_product_1_0_0 (a : Rat) (b : Rat) : Rat := (Rat.divInt ((((Rat.num a)) * ((Rat.num b)))) ((((↑(Rat.den a) : Int)) * ((↑(Rat.den b) : Int)))))
theorem q_lab_product_1_0_0_contract (a : Rat) (b : Rat) : ((q_lab_product_1_0_0 a b) = (a * b)) := by
  unfold q_lab_product_1_0_0
  rw [← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
theorem q_lab_product_1_0_0_law3 (a b c d : Int) : Q.frac a b * Q.frac c d = Q.frac (a * c) (b * d) := by
  rw [← q_lab_product_1_0_0_contract]
  unfold q_lab_product_1_0_0
  rw [← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den, Rat.divInt_mul_divInt]

-- lab-normal / 1
noncomputable abbrev q_lab_normal_1_0_law_lab_normal_1_s0 : ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) := Q.expand
theorem q_lab_normal_1_0_0 : ∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y) := fun (x : Rat) => fun (x₂ : Rat) => Eq.trans (q_s2_2_mulEq_1_0_0 _ _ _ _ _ ((show ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) from Q.expand) x) ((show ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) from Q.expand) x₂)) (q_lab_product_1_0_0_law3 ((Rat.num x)) ((↑(Rat.den x) : Int)) ((Rat.num x₂)) ((↑(Rat.den x₂) : Int)))

-- lab-rat-turn / 1
noncomputable abbrev q_lab_rat_turn_1_0_law_lab_rat_turn_1_s0 : ∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y) := q_lab_normal_1_0_0
theorem q_lab_rat_turn_1_0_0 : ∀ x : Rat, ∀ y : Rat, x * y = y * x := fun (x : Rat) => fun (x₂ : Rat) => Eq.trans (Eq.rec (motive := fun w _ => x * x₂ = Q.frac (Rat.num x₂ * Rat.num x) w) (Eq.rec (motive := fun w _ => x * x₂ = Q.frac w (Q.den x * Q.den x₂)) ((show ∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y) from q_lab_normal_1_0_0) x x₂) (q_lab_turn_1_0_0 ((Rat.num x)) ((Rat.num x₂)))) (q_lab_turn_1_0_0 ((↑(Rat.den x) : Int)) ((↑(Rat.den x₂) : Int)))) (Eq.symm ((show ∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y) from q_lab_normal_1_0_0) x₂ x))

-- lab-rat-group / 1
noncomputable abbrev q_lab_rat_group_1_0_law_lab_rat_group_1_s0 : ∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = Q.frac (Rat.num x * Rat.num y * Rat.num z) (Q.den x * Q.den y * Q.den z) := by intro x y z; rw [q_lab_normal_1_0_0 x y, Q.expand z, q_lab_product_1_0_0_law3]; simp [Q.den, Q.frac, Rat.num_divInt_den]
noncomputable abbrev q_lab_rat_group_1_0_law_lab_rat_group_1_s1 : ∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * (y * z) = Q.frac (Rat.num x * (Rat.num y * Rat.num z)) (Q.den x * (Q.den y * Q.den z)) := by intro x y z; rw [q_lab_normal_1_0_0 y z, Q.expand x, q_lab_product_1_0_0_law3]; simp [Q.den, Q.frac, Rat.num_divInt_den]
noncomputable abbrev q_lab_rat_group_1_0_law_lab_rat_group_1_s2 : ∀ a : Int, ∀ b : Int, ∀ c : Int, a * b * c = a * (b * c) := Int.mul_assoc
theorem q_lab_rat_group_1_0_0 : ∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = x * (y * z) := fun (x : Rat) => fun (x₂ : Rat) => fun (x₃ : Rat) => Eq.trans (Eq.rec (motive := fun w _ => x * x₂ * x₃ = Q.frac (Rat.num x * (Rat.num x₂ * Rat.num x₃)) w) (Eq.rec (motive := fun w _ => x * x₂ * x₃ = Q.frac w (Q.den x * Q.den x₂ * Q.den x₃)) ((show ∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * y * z = Q.frac (Rat.num x * Rat.num y * Rat.num z) (Q.den x * Q.den y * Q.den z) from by intro x y z; rw [q_lab_normal_1_0_0 x y, Q.expand z, q_lab_product_1_0_0_law3]; simp [Q.den, Q.frac, Rat.num_divInt_den]) x x₂ x₃) ((show ∀ a : Int, ∀ b : Int, ∀ c : Int, a * b * c = a * (b * c) from Int.mul_assoc) ((Rat.num x)) ((Rat.num x₂)) ((Rat.num x₃)))) ((show ∀ a : Int, ∀ b : Int, ∀ c : Int, a * b * c = a * (b * c) from Int.mul_assoc) ((↑(Rat.den x) : Int)) ((↑(Rat.den x₂) : Int)) ((↑(Rat.den x₃) : Int)))) (Eq.symm ((show ∀ x : Rat, ∀ y : Rat, ∀ z : Rat, x * (y * z) = Q.frac (Rat.num x * (Rat.num y * Rat.num z)) (Q.den x * (Q.den y * Q.den z)) from by intro x y z; rw [q_lab_normal_1_0_0 y z, Q.expand x, q_lab_product_1_0_0_law3]; simp [Q.den, Q.frac, Rat.num_divInt_den]) x x₂ x₃))

-- lab-unit-sides / right
noncomputable abbrev q_lab_unit_sides_right_0_law_lab_unit_sides_right_s0 : ∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y) := q_lab_normal_1_0_0
noncomputable abbrev q_lab_unit_sides_right_0_law_lab_unit_sides_right_s1 : ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) := Q.expand
noncomputable abbrev q_lab_unit_sides_right_0_law_lab_unit_sides_right_s2 : ∀ a : Int, a * Rat.num 1 = a := fun a => show a * 1 = a from Int.mul_one a
noncomputable abbrev q_lab_unit_sides_right_0_law_lab_unit_sides_right_s3 : ∀ a : Int, a * Q.den 1 = a := fun a => show a * 1 = a from Int.mul_one a
theorem q_lab_unit_sides_right_0_0 : ∀ x : Rat, x * 1 = x := fun (x : Rat) => Eq.trans (Eq.rec (motive := fun w _ => x * 1 = Q.frac (Rat.num x) w) (Eq.rec (motive := fun w _ => x * 1 = Q.frac w (Q.den x * Q.den 1)) ((show ∀ x : Rat, ∀ y : Rat, x * y = Q.frac (Rat.num x * Rat.num y) (Q.den x * Q.den y) from q_lab_normal_1_0_0) x ((1 : Rat))) ((show ∀ a : Int, a * Rat.num 1 = a from fun a => show a * 1 = a from Int.mul_one a) ((Rat.num x)))) ((show ∀ a : Int, a * Q.den 1 = a from fun a => show a * 1 = a from Int.mul_one a) ((↑(Rat.den x) : Int)))) (Eq.symm ((show ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) from Q.expand) x))

-- lab-unit-sides / 1
noncomputable abbrev q_lab_unit_sides_1_0_law_lab_unit_sides_1_s0 : ∀ x : Rat, x * 1 = x := q_lab_unit_sides_right_0_0
theorem q_lab_unit_sides_1_0_0 : ∀ x : Rat, x * 1 = x ∧ 1 * x = x := fun (x : Rat) => And.intro ((show ∀ x : Rat, x * 1 = x from q_lab_unit_sides_right_0_0) x) (Eq.trans (q_lab_rat_turn_1_0_0 ((1 : Rat)) x) ((show ∀ x : Rat, x * 1 = x from q_lab_unit_sides_right_0_0) x))

-- lab-cancel-fraction / 1
noncomputable abbrev q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s1 : ∀ a : Int, ∀ b : Int, a = b → b ≠ 0 → Q.frac a b = 1 := Q.toOne
noncomputable abbrev q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s3 : ∀ a : Int, ∀ b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := @Int.mul_ne_zero
theorem q_lab_cancel_fraction_1_0_0 : ∀ p : Int, ∀ d : Int, p ≠ 0 → d ≠ 0 → Q.frac d p * Q.frac p d = 1 := fun (x : Int) => fun (x₂ : Int) => fun (h : x ≠ 0) => fun (h₂ : x₂ ≠ 0) => Eq.trans (q_lab_product_1_0_0_law3 x₂ x x x₂) ((show ∀ a : Int, ∀ b : Int, a = b → b ≠ 0 → Q.frac a b = 1 from Q.toOne) ((x₂ * x)) ((x * x₂)) (q_lab_turn_1_0_0 x₂ x) ((show ∀ a : Int, ∀ b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0 from @Int.mul_ne_zero) x x₂ h h₂))

-- lab-left-inverse / 1
noncomputable abbrev q_lab_left_inverse_1_0_law_lab_left_inverse_1_s0 : ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) := Q.expand
noncomputable abbrev q_lab_left_inverse_1_0_law_lab_left_inverse_1_s2 : ∀ x : Rat, x ≠ 0 → Rat.num x ≠ 0 := Q.numNz
noncomputable abbrev q_lab_left_inverse_1_0_law_lab_left_inverse_1_s3 : ∀ x : Rat, Q.den x ≠ 0 := Q.denNz
theorem q_lab_left_inverse_1_0_0 : ∀ x : Rat, x ≠ 0 → Rat.inv x * x = 1 := fun (x : Rat) => fun (h : x ≠ 0) => Eq.trans (q_s2_2_mulEq_1_0_0 _ _ _ _ _ (q_lab_reciprocal_1_0_0_law1 x) ((show ∀ x : Rat, x = Q.frac (Rat.num x) (Q.den x) from Q.expand) x)) (q_lab_cancel_fraction_1_0_0 ((Rat.num x)) ((↑(Rat.den x) : Int)) ((show ∀ x : Rat, x ≠ 0 → Rat.num x ≠ 0 from Q.numNz) x h) ((show ∀ x : Rat, Q.den x ≠ 0 from Q.denNz) x))

-- lab-undo-pair / 1
theorem q_lab_undo_pair_1_0_0 : ∀ b : Rat, ∀ a : Rat, ∀ c : Rat, a * c = 1 → b * a * c = b := fun (x : Rat) => fun (x₂ : Rat) => fun (x₃ : Rat) => fun (h : x₂ * x₃ = 1) => Eq.trans (Eq.trans (q_lab_rat_group_1_0_0 x x₂ x₃) (q_s2_2_mulEq_1_0_0 _ _ _ _ _ (Eq.refl x) h)) (q_lab_unit_sides_right_0_0 x)

-- lab-unique / 1
theorem q_lab_unique_1_0_0 : ∀ a : Rat, ∀ b : Rat, ∀ c : Rat, b * a = 1 → a * c = 1 → b = c := fun (x : Rat) => fun (x₂ : Rat) => fun (x₃ : Rat) => fun (h : x₂ * x = 1) => fun (h₂ : x * x₃ = 1) => Eq.trans (Eq.rec (motive := fun w _ => x₂ = w * x₃) (Eq.symm (q_lab_undo_pair_1_0_0 x₂ x x₃ h₂)) h) (And.right (q_lab_unit_sides_1_0_0 x₃))
theorem q_lab_unique_1_0_alt_0 : ∀ a : Rat, ∀ b : Rat, ∀ c : Rat, b * a = 1 → a * c = 1 → b = c := fun (x : Rat) => fun (x₂ : Rat) => fun (x₃ : Rat) => fun (h : x₂ * x = 1) => fun (h₂ : x * x₃ = 1) => Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm (And.left (q_lab_unit_sides_1_0_0 x₂))) (q_s2_2_mulEq_1_0_0 _ _ _ _ _ (Eq.refl x₂) (Eq.symm h₂))) (Eq.symm (q_lab_rat_group_1_0_0 x₂ x x₃))) (q_s2_2_mulEq_1_0_0 _ _ _ _ _ h (Eq.refl x₃))) (And.right (q_lab_unit_sides_1_0_0 x₃))

-- lab-identify / 1
theorem q_lab_identify_1_0_0 (a : Rat) (c : Rat) (h : a ≠ 0) (k : a * c = 1) : c = Rat.inv a := Eq.symm (q_lab_unique_1_0_0 a (a)⁻¹ c (q_lab_left_inverse_1_0_0 a h) k)

-- lab-opposite / 1
noncomputable def q_lab_opposite_1_0_0 (a : Rat) : Rat := (Rat.divInt ((-((Rat.num a)))) ((↑(Rat.den a) : Int)))
theorem q_lab_opposite_1_0_0_contract (a : Rat) : ((q_lab_opposite_1_0_0 a) = (-a)) := by
  unfold q_lab_opposite_1_0_0
  rw [← Rat.neg_divInt, Rat.num_divInt_den]

-- lab-common / 1
noncomputable def q_lab_common_1_0_0 (a : Rat) (b : Rat) : Rat := (Rat.divInt ((((((Rat.num a)) * ((↑(Rat.den b) : Int)))) + ((((Rat.num b)) * ((↑(Rat.den a) : Int)))))) ((((↑(Rat.den a) : Int)) * ((↑(Rat.den b) : Int)))))
theorem q_lab_common_1_0_0_contract (a : Rat) (b : Rat) : ((q_lab_common_1_0_0 a b) = (a + b)) := by
  unfold q_lab_common_1_0_0
  have ha : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  rw [← Rat.divInt_add_divInt _ _ ha hb, Rat.num_divInt_den, Rat.num_divInt_den]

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

-- lab-fold / 1
noncomputable def q_lab_fold_1_0_0 (a : Nat) (b : Nat → Nat → Nat) : List Nat → Nat := (List.rec (motive := fun _ => Nat) a (fun (x : Nat) => fun (x₂ : List Nat) => b x))
theorem q_lab_fold_1_0_0_start (a : Nat) (b : Nat → Nat → Nat) : q_lab_fold_1_0_0 a b [] = a := rfl
theorem q_lab_fold_1_0_0_step (a : Nat) (b : Nat → Nat → Nat) (n : Nat) (xs : List Nat) : q_lab_fold_1_0_0 a b (n :: xs) = (b n (q_lab_fold_1_0_0 a b xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_fold_1_0_0_contract (a : Nat) (b : Nat → Nat → Nat) (xs : List Nat) : q_lab_fold_1_0_0 a b xs = List.foldr b a xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_fold_1_0_0_step, ih]
    simp [Nat.add_comm]
noncomputable def q_lab_fold_1_0_alt_0 (a : Nat) (b : Nat → Nat → Nat) : List Nat → Nat := (List.rec (motive := fun _ => Nat) a (fun (x : Nat) => fun (x₂ : List Nat) => fun (x₃ : Nat) => b x x₃))
theorem q_lab_fold_1_0_alt_0_start (a : Nat) (b : Nat → Nat → Nat) : q_lab_fold_1_0_alt_0 a b [] = a := rfl
theorem q_lab_fold_1_0_alt_0_step (a : Nat) (b : Nat → Nat → Nat) (n : Nat) (xs : List Nat) : q_lab_fold_1_0_alt_0 a b (n :: xs) = (b n (q_lab_fold_1_0_alt_0 a b xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_fold_1_0_alt_0_contract (a : Nat) (b : Nat → Nat → Nat) (xs : List Nat) : q_lab_fold_1_0_alt_0 a b xs = List.foldr b a xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_fold_1_0_alt_0_step, ih]
    simp [Nat.add_comm]

-- lab-length / 1
noncomputable def q_lab_length_1_0_0 : List Nat → Nat := (q_lab_fold_1_0_0 ((0 : Nat)) (fun _ => fun (x : Nat) => Nat.succ x))
theorem q_lab_length_1_0_0_start : q_lab_length_1_0_0 [] = 0 := rfl
theorem q_lab_length_1_0_0_step (n : Nat) (xs : List Nat) : q_lab_length_1_0_0 (n :: xs) = (Nat.succ (q_lab_length_1_0_0 xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_length_1_0_0_contract (xs : List Nat) : q_lab_length_1_0_0 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_length_1_0_0_step, ih]
    simp [Nat.add_comm]

-- lab-total / 1
noncomputable def q_lab_total_1_0_0 : List Nat → Nat := (q_lab_fold_1_0_0 ((0 : Nat)) (fun (x : Nat) => fun (x₂ : Nat) => (x + x₂)))
theorem q_lab_total_1_0_0_start : q_lab_total_1_0_0 [] = 0 := rfl
theorem q_lab_total_1_0_0_step (n : Nat) (xs : List Nat) : q_lab_total_1_0_0 (n :: xs) = (n + (q_lab_total_1_0_0 xs)) := by first | rfl | apply Nat.add_comm
theorem q_lab_total_1_0_0_contract (xs : List Nat) : q_lab_total_1_0_0 xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [q_lab_total_1_0_0_step, ih]
    simp [Nat.add_comm]
noncomputable def q_lab_total_1_0_alt_0 : List Nat → Nat := (q_lab_fold_1_0_0 ((0 : Nat)) (fun (x : Nat) => fun (x₂ : Nat) => (x₂ + x)))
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

-- lab-parcel / 1
noncomputable def q_lab_parcel_1_0_0 (xs : List Nat) (d : Nat) : List Nat := (((((List.sum xs)) + ((d * ((List.length xs)))))) :: xs)
noncomputable def q_lab_parcel_1_0_1 (xs : List Nat) (d : Nat) : Nat := (List.sum ((((((List.sum xs)) + ((d * ((List.length xs)))))) :: xs)))
theorem q_lab_parcel_1_0_0_contract (xs : List Nat) (d : Nat) : ((List.length (q_lab_parcel_1_0_0 xs d)) = (Nat.succ (List.length xs))) ∧ ((List.sum (q_lab_parcel_1_0_0 xs d)) = ((2 * (List.sum xs)) + (d * (List.length xs)))) ∧ ((q_lab_parcel_1_0_1 xs d) = (List.sum (q_lab_parcel_1_0_0 xs d))) := by
  unfold q_lab_parcel_1_0_0 q_lab_parcel_1_0_1
  simp [Nat.two_mul]; omega

-- lab-freight / 1
noncomputable def q_lab_freight_1_0_0 : List Nat := (1 :: ((1 :: (([] : List Nat)))))
noncomputable def q_lab_freight_1_0_1 : List Nat := (((0 : Nat)) :: ((((0 : Nat)) :: ((1 :: (([] : List Nat)))))))
noncomputable def q_lab_freight_1_0_2 : Nat := (((List.length ((1 :: ((1 :: (([] : List Nat)))))))) + ((List.sum ((1 :: ((1 :: (([] : List Nat)))))))))
theorem q_lab_freight_1_0_0_contract : ((List.length (q_lab_freight_1_0_0)) = 2) ∧ ((List.length (q_lab_freight_1_0_1)) = 3) ∧ (0 < (List.sum (q_lab_freight_1_0_1))) ∧ (((List.sum (q_lab_freight_1_0_0)) + (List.length (q_lab_freight_1_0_0))) = (q_lab_freight_1_0_2)) ∧ (((List.sum (q_lab_freight_1_0_1)) + (List.length (q_lab_freight_1_0_1))) = (q_lab_freight_1_0_2)) := by
  unfold q_lab_freight_1_0_0 q_lab_freight_1_0_1 q_lab_freight_1_0_2
  decide +kernel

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
theorem q_lab_reduce_1_0_0_law2 (n : Nat) : 2 * (n / 2) + n % 2 = n := by
  by_cases h : 0 < n
  · have e := q_lab_reduce_1_0_0_contract n h
    omega
  · omega

-- lab-descent / 1
theorem q_lab_descent_1_0_0 : ∀ P : Nat → Prop, (∀ n : Nat, P n → (∃ m : Nat, m < n ∧ P m)) → ∀ n : Nat, P n → False := fun (x : Nat → Prop) => fun (h : ∀ n : Nat, x n → (∃ m : Nat, m < n ∧ x m)) => (fun n₀ => Nat.strongRecOn n₀ (fun (x₃ : Nat) => fun (h₂ : ∀ m : Nat, m < x₃ → x m → False) => fun (h₃ : x x₃) => Exists.elim (h x₃ h₃) (fun (x₆ : Nat) => fun (h₄ : x₆ < x₃ ∧ x x₆) => h₂ x₆ (And.left h₄) (And.right h₄))))

-- lab-no-first / 1
theorem q_lab_no_first_1_0_0 (p : Nat → Prop) (none : (∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False) : ∀ a : Nat, p a → ∃ j : Nat, j < a ∧ p j := fun (x : Nat) => fun (h : p x) => Classical.byContradiction (fun (h₂ : (∃ j : Nat, j < x ∧ p j) → False) => none (Exists.intro x (And.intro h (fun (x₄ : Nat) => fun (h₃ : x₄ < x) => fun (h₄ : p x₄) => h₂ (Exists.intro x₄ (And.intro h₃ h₄))))))

-- lab-least / 1
noncomputable abbrev q_lab_least_1_0_law_lab_least_1_s2 (p : Nat → Prop) (h : ∃ n : Nat, p n) : ((∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False) → ∀ a : Nat, p a → ∃ j : Nat, j < a ∧ p j := q_lab_no_first_1_0_0 p
theorem q_lab_least_1_0_0 (p : Nat → Prop) (h : ∃ n : Nat, p n) : ∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False) := Classical.byContradiction (fun (h₂ : (∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False) => Exists.elim h (fun (x₂ : Nat) => fun (h₃ : p x₂) => q_lab_descent_1_0_0 p ((show ((∃ k : Nat, p k ∧ (∀ j : Nat, j < k → p j → False)) → False) → ∀ a : Nat, p a → ∃ j : Nat, j < a ∧ p j from q_lab_no_first_1_0_0 p) h₂) x₂ h₃))

-- lab-table / 1
noncomputable def q_lab_table_1_0_0 (a : Nat) (b : Nat → (Nat → Nat) → Nat) : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun (x : Nat) => Bool.rec (motive := fun _ => Nat) ((0 : Nat)) a ((x == 0))) (fun (x₂ : Nat) => fun (x₃ : Nat → Nat) => fun (x₄ : Nat) => Bool.rec (motive := fun _ => Nat) (x₃ x₄) (b (Nat.succ x₂) x₃) ((x₄ == (Nat.succ x₂))))
theorem q_lab_table_1_0_0_start (a : Nat) (b : Nat → (Nat → Nat) → Nat) (j : Nat) : q_lab_table_1_0_0 a b 0 j = if j = 0 then a else 0 := by
  cases j <;> rfl
theorem q_lab_table_1_0_0_step (a : Nat) (b : Nat → (Nat → Nat) → Nat) (i j : Nat) : q_lab_table_1_0_0 a b (i+1) j = if j = i+1 then b (i+1) (q_lab_table_1_0_0 a b i) else q_lab_table_1_0_0 a b i j := by
  unfold q_lab_table_1_0_0
  simp only [Nat.rec]
  cases h : (j == i+1) <;> simp_all
theorem q_lab_table_1_0_0_contract (a : Nat) (b : Nat → (Nat → Nat) → Nat) (n j : Nat) : q_lab_table_1_0_0 a b n j = if j ≤ n then Q.earlier a b j else 0 := by
  induction n generalizing j with
  | zero =>
    rw [q_lab_table_1_0_0_start]
    by_cases h : j = 0
    · subst j; rw [Q.earlier]; simp
    · simp [h]
  | succ i ih =>
    rw [q_lab_table_1_0_0_step]
    by_cases h : j = i+1
    · subst j
      rw [if_pos rfl, if_pos (Nat.le_refl _), Q.earlier, if_neg (Nat.succ_ne_zero _)]
      congr 1
      funext k
      rw [ih]
      simp [Nat.lt_succ_iff]
    · rw [if_neg h, ih]
      split <;> split <;> first | rfl | omega

-- lab-earlier / 1
noncomputable def q_lab_earlier_1_0_0 (a : Nat) (b : Nat → (Nat → Nat) → Nat) : Nat → Nat := fun (x : Nat) => (q_lab_table_1_0_0 a b) x x
theorem q_lab_earlier_1_0_0_contract (a : Nat) (b : Nat → (Nat → Nat) → Nat) (n : Nat) : q_lab_earlier_1_0_0 a b n = Q.earlier a b n := by
  unfold q_lab_earlier_1_0_0
  rw [q_lab_table_1_0_0_contract, if_pos (Nat.le_refl n)]

-- lab-digits / 1
noncomputable def q_lab_digits_1_0_0 : Nat → Nat := (q_lab_earlier_1_0_0 ((0 : Nat)) (fun (x : Nat) => fun (x₂ : Nat → Nat) => Nat.succ (x₂ ((x / 2)))))
theorem q_lab_digits_1_0_0_start : q_lab_digits_1_0_0 0 = 0 := by unfold q_lab_digits_1_0_0; rw [q_lab_earlier_1_0_0_contract, Q.earlier]; simp
theorem q_lab_digits_1_0_0_step (n : Nat) (p : 0 < n) : q_lab_digits_1_0_0 n = (Nat.succ (q_lab_digits_1_0_0 (n / 2))) := by
  unfold q_lab_digits_1_0_0
  simp only [q_lab_earlier_1_0_0_contract]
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

-- lab-overflow / 1
noncomputable def q_lab_overflow_1_0_0 : Nat := Nat.pred ((((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1)))))))
noncomputable def q_lab_overflow_1_0_1 : Nat := (((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1))))))
noncomputable def q_lab_overflow_1_0_2 : Nat := (q_lab_digits_1_0_0 (Nat.pred ((((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1)))))))))
noncomputable def q_lab_overflow_1_0_3 : Nat := (q_lab_digits_1_0_0 ((((1 + 1)) ^ (Nat.succ ((((1 + 1)) + ((1 + 1))))))))
theorem q_lab_overflow_1_0_0_contract : ((q_lab_overflow_1_0_1) = (Nat.succ (q_lab_overflow_1_0_0))) ∧ ((q_lab_digits_1_0_0 (q_lab_overflow_1_0_0)) = 5) ∧ ((q_lab_digits_1_0_0 (q_lab_overflow_1_0_1)) = 6) ∧ ((q_lab_overflow_1_0_2) = (q_lab_digits_1_0_0 (q_lab_overflow_1_0_0))) ∧ ((q_lab_overflow_1_0_3) = (q_lab_digits_1_0_0 (q_lab_overflow_1_0_1))) := by
  unfold q_lab_overflow_1_0_0 q_lab_overflow_1_0_1 q_lab_overflow_1_0_2 q_lab_overflow_1_0_3
  simp [q_lab_digits_1_0_0, q_lab_earlier_1_0_0_contract, Q.earlier, Nat.pow_succ]

-- lab-bit-pair / 1
noncomputable def q_lab_bit_pair_1_0_0 : Nat := (((1 + 1)) ^ (Nat.succ ((1 + 1))))
noncomputable def q_lab_bit_pair_1_0_1 : Nat := Nat.succ ((((1 + 1)) ^ (Nat.succ ((1 + 1)))))
noncomputable def q_lab_bit_pair_1_0_2 : Nat := (((((1 + 1)) ^ (Nat.succ ((1 + 1))))) / 2)
noncomputable def q_lab_bit_pair_1_0_3 : Nat := (q_lab_digits_1_0_0 ((((((1 + 1)) ^ (Nat.succ ((1 + 1))))) / 2)))
theorem q_lab_bit_pair_1_0_0_contract : ((q_lab_bit_pair_1_0_0) < (q_lab_bit_pair_1_0_1)) ∧ ((q_lab_digits_1_0_0 (q_lab_bit_pair_1_0_0)) = 4) ∧ ((q_lab_digits_1_0_0 (q_lab_bit_pair_1_0_1)) = 4) ∧ (((q_lab_bit_pair_1_0_0) / 2) = (q_lab_bit_pair_1_0_2)) ∧ (((q_lab_bit_pair_1_0_1) / 2) = (q_lab_bit_pair_1_0_2)) ∧ ((q_lab_digits_1_0_0 (q_lab_bit_pair_1_0_2)) = (q_lab_bit_pair_1_0_3)) := by
  unfold q_lab_bit_pair_1_0_0 q_lab_bit_pair_1_0_1 q_lab_bit_pair_1_0_2 q_lab_bit_pair_1_0_3
  simp [q_lab_digits_1_0_0, q_lab_earlier_1_0_0_contract, Q.earlier, Nat.pow_succ]

-- lab-bit-depth / 1
noncomputable abbrev q_lab_bit_depth_1_0_law_lab_bit_depth_1_s2 (P : Nat → Prop) (base : P 0) (step : ∀ n : Nat, 0 < n → P (n / 2) → P n) : ∀ n : Nat, n = 0 ∨ 0 < n := Nat.eq_zero_or_pos
theorem q_lab_bit_depth_1_0_0 (P : Nat → Prop) (base : P 0) (step : ∀ n : Nat, 0 < n → P (n / 2) → P n) : ∀ n : Nat, P n := (fun n₀ => Nat.strongRecOn n₀ (fun (x : Nat) => fun (h : ∀ m : Nat, m < x → P m) => (fun z₀ => Or.elim z₀ (fun (h₂ : x = 0) => Eq.rec (motive := fun w _ => P w) base (Eq.symm h₂)) (fun (h₃ : 0 < x) => step x h₃ (h ((x / 2)) (q_lab_reduce_1_0_0_law1 x h₃)))) ((show ∀ n : Nat, n = 0 ∨ 0 < n from Nat.eq_zero_or_pos) x)))

-- lab-add-witness / 1
noncomputable abbrev q_lab_add_witness_1_0_law_lab_add_witness_1_s7 (d : Nat) (a : Nat) (b : Nat) (u : Nat) (v : Nat) (h : a = d * u) (k : b = d * v) : ∀ d : Nat, ∀ u : Nat, ∀ v : Nat, d * (u + v) = d * u + d * v := Nat.left_distrib
theorem q_lab_add_witness_1_0_0 (d : Nat) (a : Nat) (b : Nat) (u : Nat) (v : Nat) (h : a = d * u) (k : b = d * v) : ∃ w : Nat, a + b = d * w := Exists.intro ((u + v)) (Eq.trans (q_s2_2_addEq_1_0_0 _ _ _ _ _ h k) (Eq.symm ((show ∀ d : Nat, ∀ u : Nat, ∀ v : Nat, d * (u + v) = d * u + d * v from Nat.left_distrib) d u v)))

-- lab-add-divides / 1
noncomputable abbrev q_lab_add_divides_1_0_s5 (d : Nat) (a : Nat) (b : Nat) (h : ∃ u : Nat, a = d * u) (k : ∃ v : Nat, b = d * v) : ∀ u : Nat, ∀ v : Nat, a = d * u → b = d * v → ∃ w : Nat, a + b = d * w := q_lab_add_witness_1_0_0 d a b
theorem q_lab_add_divides_1_0_0 (d : Nat) (a : Nat) (b : Nat) (h : ∃ u : Nat, a = d * u) (k : ∃ v : Nat, b = d * v) : ∃ w : Nat, a + b = d * w := Exists.elim h (fun (x : Nat) => fun (h₂ : a = d * x) => Exists.elim k (fun (x₃ : Nat) => fun (h₃ : b = d * x₃) => q_lab_add_witness_1_0_0 d a b x x₃ h₂ h₃))
theorem q_lab_add_divides_1_0_alt_0 (d : Nat) (a : Nat) (b : Nat) (h : ∃ u : Nat, a = d * u) (k : ∃ v : Nat, b = d * v) : ∃ w : Nat, a + b = d * w := Exists.elim k (fun (x : Nat) => fun (h₂ : b = d * x) => Exists.elim h (fun (x₃ : Nat) => fun (h₃ : a = d * x₃) => q_lab_add_witness_1_0_0 d a b x₃ x h₃ h₂))

-- lab-inverse-map / 1
theorem q_lab_inverse_map_1_0_0 (A B : Type) (f : A → B) (g : B → A) (h : B → A) (left : ∀ x : A, g (f x) = x) (right : ∀ y : B, f (h y) = y) : ∀ y : B, g y = h y := fun (x : B) => Eq.trans (Eq.symm (congrArg g (right x))) (left (h x))
theorem q_lab_inverse_map_1_0_alt_0 (A B : Type) (f : A → B) (g : B → A) (h : B → A) (left : ∀ x : A, g (f x) = x) (right : ∀ y : B, f (h y) = y) : ∀ y : B, g y = h y := fun (x : B) => Eq.rec (motive := fun w _ => g w = h x) (left (h x)) (right x)

-- lab-square-sign / 1
noncomputable def q_lab_square_sign_1_0_0 (k : Nat) : Nat := (((k * (Nat.succ k))) + ((k * (Nat.succ k))))
noncomputable def q_lab_square_sign_1_0_1 (k : Nat) : Nat := 1
theorem q_lab_square_sign_1_0_0_contract (k : Nat) : (((2 * (q_lab_square_sign_1_0_0 k)) + (q_lab_square_sign_1_0_1 k)) = (((2 * k) + 1) * ((2 * k) + 1))) ∧ ((q_lab_square_sign_1_0_1 k) < 2) := by
  unfold q_lab_square_sign_1_0_0 q_lab_square_sign_1_0_1
  grind

-- lab-square-sign / parity
noncomputable abbrev q_lab_square_sign_parity_0_law_lab_square_sign_parity_s0 : ∀ x : Nat, Q.mod2 (x * x) = Q.mod2 (x % 2 * (x % 2)) := Q.factorRem
noncomputable abbrev q_lab_square_sign_parity_0_law_lab_square_sign_parity_s1 : ∀ x : Nat, x % 2 = 0 ∨ x % 2 = 1 := Q.parity
noncomputable abbrev q_lab_square_sign_parity_0_law_lab_square_sign_parity_s2 : Q.mod2 (0 * 0) = 0 := by decide
noncomputable abbrev q_lab_square_sign_parity_0_law_lab_square_sign_parity_s3 : Q.mod2 (1 * 1) = 1 := by decide
theorem q_lab_square_sign_parity_0_0 : ∀ x : Nat, Q.mod2 (x * x) = x % 2 := fun (x : Nat) => Eq.trans ((show ∀ x : Nat, Q.mod2 (x * x) = Q.mod2 (x % 2 * (x % 2)) from Q.factorRem) x) ((fun z₀ => Or.elim z₀ (fun (h : x % 2 = 0) => Eq.rec (motive := fun w _ => Q.mod2 (w * w) = w) ((show Q.mod2 (0 * 0) = 0 from by decide)) (Eq.symm h)) (fun (h₂ : x % 2 = 1) => Eq.rec (motive := fun w _ => Q.mod2 (w * w) = w) ((show Q.mod2 (1 * 1) = 1 from by decide)) (Eq.symm h₂))) ((show ∀ x : Nat, x % 2 = 0 ∨ x % 2 = 1 from Q.parity) x))

-- lab-square-even / 1
noncomputable abbrev q_lab_square_even_1_0_s0 : Nat → Nat := Q.mod2
noncomputable abbrev q_lab_square_even_1_0_law_lab_square_even_1_s2 : ∀ x : Nat, Q.mod2 (2 * x) = 0 := Q.doubleRem
theorem q_lab_square_even_1_0_0 : ∀ a : Nat, ∀ b : Nat, a * a = 2 * (b * b) → a % 2 = 0 := fun (x : Nat) => fun (x₂ : Nat) => fun (h : x * x = 2 * (x₂ * x₂)) => Eq.trans (Eq.trans (Eq.symm (q_lab_square_sign_parity_0_0 x)) (congrArg Q.mod2 h)) ((show ∀ x : Nat, Q.mod2 (2 * x) = 0 from Q.doubleRem) ((x₂ * x₂)))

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

-- lab-half-root / 1
theorem q_lab_half_root_1_0_0 : ∀ a : Nat, ∀ n : Nat, a * a = 2 * (n * n) → n * n = 2 * (a / 2 * (a / 2)) := fun (x : Nat) => fun (x₂ : Nat) => fun (h : x * x = 2 * (x₂ * x₂)) => q_lab_scale_down_1_0_0 x x₂ ((x / 2)) (q_lab_split_even_1_0_0 x (q_lab_square_even_1_0_0 x x₂ h)) h

-- lab-seed / 1
noncomputable abbrev q_lab_seed_1_0_law_lab_seed_1_s3 (n : Nat) (a : Nat) (h : 0 < n ∧ a * a = 2 * (n * n)) : ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n := Q.packRoot
theorem q_lab_seed_1_0_0 (n : Nat) (a : Nat) (h : 0 < n ∧ a * a = 2 * (n * n)) : ∃ m : Nat, m < n ∧ Q.Root m := Exists.intro ((a / 2)) (And.intro (And.right (q_lab_smaller_1_0_0 n ((a / 2)) (And.left h) (q_lab_half_root_1_0_0 a n (And.right h)))) ((show ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n from Q.packRoot) ((a / 2)) n (And.left (q_lab_smaller_1_0_0 n ((a / 2)) (And.left h) (q_lab_half_root_1_0_0 a n (And.right h)))) (q_lab_half_root_1_0_0 a n (And.right h))))

-- lab-drop / 1
noncomputable abbrev q_lab_drop_1_0_s0 : ∀ n : Nat, ∀ a : Nat, 0 < n ∧ a * a = 2 * (n * n) → ∃ m : Nat, m < n ∧ Q.Root m := q_lab_seed_1_0_0
noncomputable abbrev q_lab_drop_1_0_law_lab_drop_1_s0 : ∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n)) := Q.openRoot
noncomputable abbrev q_lab_drop_1_0_law_lab_drop_1_s1 : ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n := Q.packRoot
theorem q_lab_drop_1_0_0 : ∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m) := fun (x : Nat) => fun (h : Q.Root x) => Exists.elim ((show ∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n)) from Q.openRoot) x h) (fun (x₃ : Nat) => q_lab_seed_1_0_0 x x₃)
theorem q_lab_drop_1_0_alt_0 : ∀ n : Nat, Q.Root n → (∃ m : Nat, m < n ∧ Q.Root m) := fun (x : Nat) => fun (h : Q.Root x) => Exists.elim ((show ∀ n : Nat, Q.Root n → (∃ a : Nat, 0 < n ∧ a * a = 2 * (n * n)) from Q.openRoot) x h) (fun (x₃ : Nat) => fun (h₂ : 0 < x ∧ x₃ * x₃ = 2 * (x * x)) => Exists.intro ((x₃ / 2)) (And.intro (And.right (q_lab_smaller_1_0_0 x ((x₃ / 2)) (And.left h₂) (q_lab_half_root_1_0_0 x₃ x (And.right h₂)))) ((show ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n from Q.packRoot) ((x₃ / 2)) x (And.left (q_lab_smaller_1_0_0 x ((x₃ / 2)) (And.left h₂) (q_lab_half_root_1_0_0 x₃ x (And.right h₂)))) (q_lab_half_root_1_0_0 x₃ x (And.right h₂)))))

-- s2-6-sqrt / 1
noncomputable abbrev q_s2_6_sqrt_1_0_s0 : Nat → Prop := Q.Root
theorem q_s2_6_sqrt_1_0_0 : ∀ n : Nat, Q.Root n → False := q_lab_descent_1_0_0 Q.Root q_lab_drop_1_0_0

-- s2-6-sqrt / clear
noncomputable abbrev q_s2_6_sqrt_clear_0_law_s2_6_sqrt_clear_s0 : ∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y) := Q.clear
noncomputable abbrev q_s2_6_sqrt_clear_0_law_s2_6_sqrt_clear_s1 : 2 = Q.cast 2 := Q.two
theorem q_s2_6_sqrt_clear_0_0 : ∀ q : Rat, q * q = 2 → Int.natAbs (Rat.num q) * Int.natAbs (Rat.num q) = 2 * (Rat.den q * Rat.den q) := fun (x : Rat) => fun (h : x * x = 2) => (show ∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y) from Q.clear) x x ((1 + 1)) (Eq.trans h ((show 2 = Q.cast 2 from Q.two)))

-- s2-6-sqrt / 2
noncomputable abbrev q_s2_6_sqrt_2_0_s1 (q : Rat) : Rat → Nat := Rat.den
noncomputable abbrev q_s2_6_sqrt_2_0_s2 (q : Rat) : Rat → Int := Rat.num
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s3 (q : Rat) : ∀ x : Rat, 0 < Rat.den x := Rat.den_pos
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s4 (q : Rat) : ∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y) := Q.clear
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s5 (q : Rat) : 2 = Q.cast 2 := Q.two
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s6 (q : Rat) : ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n := Q.packRoot
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s7 (q : Rat) : ∀ n : Nat, Q.Root n → False := q_s2_6_sqrt_1_0_0
noncomputable abbrev q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s8 (q : Rat) : ∀ q : Rat, q * q = 2 → Int.natAbs (Rat.num q) * Int.natAbs (Rat.num q) = 2 * (Rat.den q * Rat.den q) := q_s2_6_sqrt_clear_0_0
theorem q_s2_6_sqrt_2_0_0 (q : Rat) : q * q = 2 → False := fun (h : q * q = 2) => (show ∀ n : Nat, Q.Root n → False from q_s2_6_sqrt_1_0_0) (Rat.den q) ((show ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n from Q.packRoot) (Rat.den q) ((Int.natAbs (Rat.num q))) ((show ∀ x : Rat, 0 < Rat.den x from Rat.den_pos) q) ((show ∀ q : Rat, q * q = 2 → Int.natAbs (Rat.num q) * Int.natAbs (Rat.num q) = 2 * (Rat.den q * Rat.den q) from q_s2_6_sqrt_clear_0_0) q h))
theorem q_s2_6_sqrt_2_0_alt_0 (q : Rat) : q * q = 2 → False := fun (h : q * q = 2) => (show ∀ n : Nat, Q.Root n → False from q_s2_6_sqrt_1_0_0) (Rat.den q) ((show ∀ n : Nat, ∀ a : Nat, 0 < n → a * a = 2 * (n * n) → Q.Root n from Q.packRoot) (Rat.den q) ((Int.natAbs (Rat.num q))) ((show ∀ x : Rat, 0 < Rat.den x from Rat.den_pos) q) ((show ∀ x : Rat, ∀ y : Rat, ∀ k : Nat, x * y = Q.cast k → Int.natAbs (Rat.num x) * Int.natAbs (Rat.num y) = k * (Rat.den x * Rat.den y) from Q.clear) q q ((1 + 1)) (Eq.trans h ((show 2 = Q.cast 2 from Q.two)))))

-- lab-flip-diagonal / 1
noncomputable abbrev q_lab_flip_diagonal_1_0_law_lab_flip_diagonal_1_s0 : false = true → False := Bool.false_ne_true
noncomputable abbrev q_lab_flip_diagonal_1_0_law_lab_flip_diagonal_1_s1 : (Bool.not false = false → False) → (Bool.not true = true → False) → ∀ b : Bool, Bool.not b = b → False := Q.byBool (fun b => Bool.not b = b → False)
theorem q_lab_flip_diagonal_1_0_0 : ∀ b : Bool, Bool.not b = b → False := (show (Bool.not false = false → False) → (Bool.not true = true → False) → ∀ b : Bool, Bool.not b = b → False from Q.byBool (fun b => Bool.not b = b → False)) (fun (h : Bool.not false = false) => (show false = true → False from Bool.false_ne_true) (Eq.trans (Eq.symm h) q_07_select_1_0_0_law2)) (fun (h₂ : Bool.not true = true) => (show false = true → False from Bool.false_ne_true) (Eq.trans (Eq.symm q_07_select_1_0_0_law1) h₂))

-- lab-diagonal / 1
noncomputable abbrev q_lab_diagonal_1_0_law_lab_diagonal_1_s2 (t : Nat → Nat → Bool) (k : Nat) : ∀ b : Bool, Bool.not b = b → False := q_lab_flip_diagonal_1_0_0
theorem q_lab_diagonal_1_0_0 (t : Nat → Nat → Bool) (k : Nat) : (∀ j : Nat, t k j = Bool.not (t j j)) → False := fun (h : ∀ j : Nat, t k j = Bool.not (t j j)) => (show ∀ b : Bool, Bool.not b = b → False from q_lab_flip_diagonal_1_0_0) (t k k) (Eq.symm (h k))

-- lab-invert-at-zero / 1
theorem q_lab_invert_at_zero_1_0_0 (K : Type) (zero one : K) (mul : K → K → K) (f : K → K) (a : K) (h : f a = zero) (vanish : ∀ y : K, mul zero y = zero) (different : zero = one → False) : (∃ g : K → K, ∀ z : K, mul (f z) (g z) = one) → False := fun (h₂ : ∃ g : K → K, ∀ z : K, mul (f z) (g z) = one) => Exists.elim h₂ (fun (x₂ : K → K) => fun (h₃ : ∀ z : K, mul (f z) (x₂ z) = one) => different (Eq.trans (Eq.symm (vanish (x₂ a))) (Eq.rec (motive := fun w _ => mul w (x₂ a) = one) (h₃ a) h)))

-- lab-period-sum / 1
noncomputable abbrev q_lab_period_sum_1_0_law_lab_period_sum_1_s5 (f : Nat → Nat) (p : Nat) (q : Nat) (h : ∀ x : Nat, f (x + p) = f x) (k : ∀ x : Nat, f (x + q) = f x) : ∀ x : Nat, ∀ y : Nat, ∀ z : Nat, x + y + z = x + (y + z) := Nat.add_assoc
theorem q_lab_period_sum_1_0_0 (f : Nat → Nat) (p : Nat) (q : Nat) (h : ∀ x : Nat, f (x + p) = f x) (k : ∀ x : Nat, f (x + q) = f x) : ∀ x : Nat, f (x + (p + q)) = f x := fun (x : Nat) => Eq.trans (Eq.trans (Eq.symm (congrArg f ((show ∀ x : Nat, ∀ y : Nat, ∀ z : Nat, x + y + z = x + (y + z) from Nat.add_assoc) x p q))) (k ((x + p)))) (h x)
theorem q_lab_period_sum_1_0_alt_0 (f : Nat → Nat) (p : Nat) (q : Nat) (h : ∀ x : Nat, f (x + p) = f x) (k : ∀ x : Nat, f (x + q) = f x) : ∀ x : Nat, f (x + (p + q)) = f x := fun (x : Nat) => Eq.trans (Eq.trans (Eq.symm (congrArg f (q_lab_nest_1_0_0 x p q))) (k ((x + p)))) (h x)

-- lab-many-periods / 1
noncomputable abbrev q_lab_many_periods_1_0_s3 (f : Nat → Nat) (p : Nat) (h : ∀ x : Nat, f (x + p) = f x) : ∀ q : Nat, (∀ x : Nat, f (x + q) = f x) → ∀ x : Nat, f (x + (q + p)) = f x := fun q r => q_lab_period_sum_1_0_0 f q p r h
noncomputable abbrev q_lab_many_periods_1_0_law_lab_many_periods_1_s3 (f : Nat → Nat) (p : Nat) (h : ∀ x : Nat, f (x + p) = f x) : ∀ x : Nat, f (x + 0 * p) = f x := fun x => by simp
noncomputable abbrev q_lab_many_periods_1_0_law_lab_many_periods_1_s4 (f : Nat → Nat) (p : Nat) (h : ∀ x : Nat, f (x + p) = f x) : ∀ n : Nat, Nat.succ n * p = n * p + p := fun n => Nat.succ_mul n p
theorem q_lab_many_periods_1_0_0 (f : Nat → Nat) (p : Nat) (h : ∀ x : Nat, f (x + p) = f x) : ∀ n : Nat, ∀ x : Nat, f (x + n * p) = f x := Nat.rec (motive := (fun n : Nat => ∀ x : Nat, f (x + n * p) = f x)) ((show ∀ x : Nat, f (x + 0 * p) = f x from fun x => by simp)) (fun (x : Nat) => fun (h₂ : ∀ x₂ : Nat, f (x₂ + x * p) = f x₂) => fun (x₃ : Nat) => Eq.rec (motive := fun w _ => f (x₃ + w) = f x₃) ((show ∀ q : Nat, (∀ x : Nat, f (x + q) = f x) → (∀ x : Nat, f (x + (q + p)) = f x) from fun q r => q_lab_period_sum_1_0_0 f q p r h) ((x * p)) h₂ x₃) (Eq.symm ((show ∀ n : Nat, Nat.succ n * p = n * p + p from fun n => Nat.succ_mul n p) x)))

-- lab-two-windows / 1
noncomputable abbrev q_lab_two_windows_1_0_law_lab_two_windows_1_s4 (d : Nat) (a : Nat) (b : Nat) (h : d ≤ a ∨ d ≤ b) : a ≤ max a b := Nat.le_max_left a b
noncomputable abbrev q_lab_two_windows_1_0_law_lab_two_windows_1_s5 (d : Nat) (a : Nat) (b : Nat) (h : d ≤ a ∨ d ≤ b) : b ≤ max a b := Nat.le_max_right a b
theorem q_lab_two_windows_1_0_0 (d : Nat) (a : Nat) (b : Nat) (h : d ≤ a ∨ d ≤ b) : d ≤ max a b := (fun z₀ => Or.elim z₀ (fun (h₂ : d ≤ a) => q_lab_meet_order_3_0_0 Nat _ _ _ (h₂) ((show a ≤ max a b from Nat.le_max_left a b))) (fun (h₃ : d ≤ b) => q_lab_meet_order_3_0_0 Nat _ _ _ (h₃) ((show b ≤ max a b from Nat.le_max_right a b)))) h

-- lab-uniform-window / 1
noncomputable abbrev q_lab_uniform_window_1_0_law_lab_uniform_window_1_s4 (a : Nat) (b : Nat) (d : Nat → Nat) (h : ∀ t : Nat, d t ≤ a ∨ d t ≤ b) : ∀ x : Nat, x ≤ a ∨ x ≤ b → x ≤ max a b := fun x => q_lab_two_windows_1_0_0 x a b
theorem q_lab_uniform_window_1_0_0 (a : Nat) (b : Nat) (d : Nat → Nat) (h : ∀ t : Nat, d t ≤ a ∨ d t ≤ b) : ∃ c : Nat, ∀ t : Nat, d t ≤ c := Exists.intro ((max a b)) (fun (x : Nat) => (show ∀ x : Nat, x ≤ a ∨ x ≤ b → x ≤ max a b from fun x => q_lab_two_windows_1_0_0 x a b) (d x) (h x))

-- lab-reflect-bound / 1
theorem q_lab_reflect_bound_1_0_0 (A : Type) (S L R : A → Prop) (r : A → A) (keep : ∀ z : A, S z → S (r z)) (bound : ∀ z : A, S z → R z) (mirror : ∀ z : A, R (r z) → L z) : ∀ z : A, S z → L z ∧ R z := fun (x : A) => fun (h : S x) => And.intro (mirror x (bound (r x) (keep x h))) (bound x h)

-- lab-translate-gaps / 1
noncomputable abbrev q_lab_translate_gaps_1_0_law_lab_translate_gaps_1_s10 (a : Int) (b : Int) (c : Int) (t : Int) (x : Int) (y : Int) (z : Int) (h : x = a + t) (k : y = b + t) (m : z = c + t) : ∀ u : Int, ∀ v : Int, u + t - (v + t) = u - v := fun u v => by omega
theorem q_lab_translate_gaps_1_0_0 (a : Int) (b : Int) (c : Int) (t : Int) (x : Int) (y : Int) (z : Int) (h : x = a + t) (k : y = b + t) (m : z = c + t) : y - x = b - a ∧ z - y = c - b := And.intro (Eq.rec (motive := fun w _ => w - x = b - a) (Eq.rec (motive := fun w _ => b + t - w = b - a) ((show ∀ u : Int, ∀ v : Int, u + t - (v + t) = u - v from fun u v => by omega) b a) (Eq.symm h)) (Eq.symm k)) (Eq.rec (motive := fun w _ => w - y = c - b) (Eq.rec (motive := fun w _ => c + t - w = c - b) ((show ∀ u : Int, ∀ v : Int, u + t - (v + t) = u - v from fun u v => by omega) c b) (Eq.symm k)) (Eq.symm m))

-- Check transitive axiom dependencies for every declaration.
#print axioms q_lab_boarding_1_0_0
#print axioms q_lab_boarding_2_0_0
#print axioms q_lab_boarding_2_0_1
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
#print axioms q_lab_again_twice_1_0_0
#print axioms q_lab_again_twice_1_0_0_contract
#print axioms q_lab_round_trip_1_0_0
#print axioms q_lab_round_trip_1_0_1
#print axioms q_lab_round_trip_1_0_0_contract
#print axioms q_lab_round_trip_2_0_0
#print axioms q_lab_round_trip_2_0_1
#print axioms q_lab_round_trip_2_0_0_contract
#print axioms q_lab_round_trip_2_0_alt_0
#print axioms q_lab_round_trip_2_0_alt_1
#print axioms q_lab_round_trip_2_0_alt_0_contract
#print axioms q_lab_callbacks_1_0_0
#print axioms q_lab_callbacks_1_0_0_contract
#print axioms q_lab_callbacks_1_0_alt_0
#print axioms q_lab_callbacks_1_0_alt_0_contract
#print axioms q_lab_callbacks_2_0_0
#print axioms q_lab_callbacks_2_0_0_contract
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
#print axioms q_lab_absurd_1_0_0
#print axioms q_lab_absurd_2_0_0
#print axioms q_lab_deny_proof_1_0_0
#print axioms q_lab_deny_proof_1_0_alt_0
#print axioms q_lab_deny_proof_2_0_0
#print axioms q_lab_reverse_promise_1_0_0
#print axioms q_lab_reverse_promise_1_0_1
#print axioms q_lab_reverse_promise_1_0_0_contract
#print axioms q_lab_reverse_promise_1_0_alt_0
#print axioms q_lab_reverse_promise_1_0_alt_1
#print axioms q_lab_reverse_promise_1_0_alt_0_contract
#print axioms q_lab_apply_evidence_1_0_0
#print axioms q_lab_apply_evidence_1_0_1
#print axioms q_lab_assume_1_0_0
#print axioms q_lab_broken_promise_1_0_0
#print axioms q_lab_broken_promise_1_0_0_contract
#print axioms q_lab_broken_promise_2_0_0
#print axioms q_lab_both_1_0_0
#print axioms q_lab_both_1_0_0_contract
#print axioms q_lab_both_2_0_0
#print axioms q_lab_both_3_0_0
#print axioms q_lab_fan_1_0_0
#print axioms q_lab_fan_2_0_0
#print axioms q_lab_dispatch_1_0_0
#print axioms q_lab_dispatch_1_0_alt_0
#print axioms q_lab_dispatch_2_0_0
#print axioms q_lab_negative_chain_1_0_0
#print axioms q_lab_negative_chain_1_0_alt_0
#print axioms q_lab_negative_chain_2_0_0
#print axioms q_lab_negative_chain_2_0_alt_0
#print axioms q_lab_negative_chain_3_0_0
#print axioms q_lab_either_1_0_0
#print axioms q_lab_either_1_0_1
#print axioms q_lab_either_1_0_0_contract
#print axioms q_lab_again_promise_1_0_0
#print axioms q_lab_again_promise_1_0_0_contract
#print axioms q_lab_access_1_0_0
#print axioms q_lab_access_1_0_0_contract
#print axioms q_lab_access_2_0_0
#print axioms q_lab_access_2_0_0_contract
#print axioms q_lab_encode_or_1_0_0
#print axioms q_lab_encode_or_1_0_0_contract
#print axioms q_lab_encode_or_1_0_alt_0
#print axioms q_lab_encode_or_1_0_alt_0_contract
#print axioms q_lab_two_doors_1_0_0
#print axioms q_lab_two_doors_2_0_0
#print axioms q_lab_equiv_1_0_0
#print axioms q_lab_equiv_1_0_0_contract
#print axioms q_lab_equiv_1_0_alt_0
#print axioms q_lab_equiv_1_0_alt_0_contract
#print axioms q_lab_iff_directions_1_0_0
#print axioms q_lab_iff_directions_2_0_0
#print axioms q_lab_iff_directions_2_0_alt_0
#print axioms q_lab_bridge_1_0_0
#print axioms q_lab_bridge_2_0_0
#print axioms q_lab_twin_1_0_0
#print axioms q_lab_twin_2_0_0
#print axioms q_lab_ranges_1_0_0
#print axioms q_lab_ranges_1_0_0_contract
#print axioms q_lab_depend_1_0_0
#print axioms q_lab_depend_1_0_0_contract
#print axioms q_lab_depend_2_0_0
#print axioms q_lab_collapse_1_0_0
#print axioms q_lab_collapse_1_0_1
#print axioms q_lab_collapse_1_0_2
#print axioms q_lab_collapse_1_0_0_contract
#print axioms q_lab_again_reading_1_0_0
#print axioms q_lab_again_reading_1_0_alt_0
#print axioms q_lab_retract_1_0_0
#print axioms q_lab_retract_2_0_0
#print axioms q_lab_retract_2_0_alt_0
#print axioms q_lab_logic_boundary_1_0_0
#print axioms q_lab_logic_boundary_1_0_1
#print axioms q_lab_logic_boundary_1_0_0_contract
#print axioms q_lab_logic_boundary_2_0_0
#print axioms q_lab_pivot_1_0_0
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
#print axioms q_lab_lockstep_1_0_0
#print axioms q_lab_mutual_1_0_law_lab_mutual_1_s8
#print axioms q_lab_mutual_1_0_0
#print axioms q_lab_mutual_1_0_alt_0
#print axioms q_lab_is_zero_1_0_0
#print axioms q_lab_is_zero_1_0_0_start
#print axioms q_lab_is_zero_1_0_0_step
#print axioms q_lab_is_zero_1_0_0_contract
#print axioms q_lab_is_zero_1_0_alt_0
#print axioms q_lab_is_zero_1_0_alt_0_start
#print axioms q_lab_is_zero_1_0_alt_0_step
#print axioms q_lab_is_zero_1_0_alt_0_contract
#print axioms q_lab_edge_2_0_0
#print axioms q_lab_edge_2_0_0_contract
#print axioms q_lab_edge_1_0_0
#print axioms q_lab_edge_1_0_1
#print axioms q_lab_edge_1_0_0_contract
#print axioms q_lab_timer_1_0_0
#print axioms q_lab_timer_1_0_0_contract
#print axioms q_lab_timer_2_0_0
#print axioms q_lab_timer_2_0_0_start
#print axioms q_lab_timer_2_0_0_step
#print axioms q_lab_timer_2_0_0_contract
#print axioms q_lab_staircase_1_0_0
#print axioms q_lab_staircase_1_0_0_start
#print axioms q_lab_staircase_1_0_0_step
#print axioms q_lab_staircase_1_0_0_contract
#print axioms q_lab_staircase_2_0_0
#print axioms q_lab_staircase_2_0_0_contract
#print axioms q_lab_join_1_0_0
#print axioms q_lab_join_1_0_0_contract
#print axioms q_lab_cut_1_0_0
#print axioms q_lab_cut_1_0_0_start
#print axioms q_lab_cut_1_0_0_step
#print axioms q_lab_cut_1_0_0_contract
#print axioms q_lab_cut_1_0_alt_0
#print axioms q_lab_cut_1_0_alt_0_start
#print axioms q_lab_cut_1_0_alt_0_step
#print axioms q_lab_cut_1_0_alt_0_contract
#print axioms q_lab_left_zero_1_0_s0
#print axioms q_lab_left_zero_1_0_0
#print axioms q_lab_shift_1_0_s0
#print axioms q_lab_shift_1_0_0
#print axioms q_lab_swap_1_0_s0
#print axioms q_lab_swap_1_0_0
#print axioms q_lab_through_1_0_0
#print axioms q_lab_nest_1_0_s0
#print axioms q_lab_nest_1_0_0
#print axioms q_lab_rewire_1_0_0
#print axioms q_lab_successor_1_0_s0
#print axioms q_lab_successor_1_0_0
#print axioms q_lab_successor_2_0_law_lab_successor_2_s0
#print axioms q_lab_successor_2_0_law_lab_successor_2_s1
#print axioms q_lab_successor_2_0_0
#print axioms q_lab_peel_1_0_0
#print axioms q_lab_cancel_1_0_0
#print axioms q_lab_suffix_1_0_0
#print axioms q_lab_repairs_1_0_0
#print axioms q_lab_repairs_1_0_alt_0
#print axioms q_lab_repairs_cross_0_0
#print axioms q_lab_again_double_1_0_0
#print axioms q_lab_again_double_1_0_0_contract
#print axioms q_lab_again_double_1_0_alt_0
#print axioms q_lab_again_double_1_0_alt_0_contract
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
#print axioms q_lab_same_1_0_0
#print axioms q_lab_same_1_0_0_contract
#print axioms q_lab_same_1_0_alt_0
#print axioms q_lab_same_1_0_alt_0_contract
#print axioms q_lab_order_1_0_0
#print axioms q_lab_order_1_0_0_contract
#print axioms q_lab_order_1_0_alt_0
#print axioms q_lab_order_1_0_alt_0_contract
#print axioms q_lab_lower_1_0_0
#print axioms q_lab_lower_1_0_0_contract
#print axioms q_lab_lower_1_0_alt_0
#print axioms q_lab_lower_1_0_alt_0_contract
#print axioms q_lab_upper_1_0_0
#print axioms q_lab_upper_1_0_0_contract
#print axioms q_lab_upper_1_0_alt_0
#print axioms q_lab_upper_1_0_alt_0_contract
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
#print axioms q_lab_reconcile_1_0_0
#print axioms q_lab_reconcile_1_0_1
#print axioms q_lab_reconcile_1_0_2
#print axioms q_lab_reconcile_1_0_0_contract
#print axioms q_lab_strict_1_0_0
#print axioms q_lab_strict_1_0_0_contract
#print axioms q_lab_strict_1_0_alt_0
#print axioms q_lab_strict_1_0_alt_0_contract
#print axioms q_lab_clamp_1_0_0
#print axioms q_lab_clamp_1_0_0_contract
#print axioms q_lab_clamp_1_0_alt_0
#print axioms q_lab_clamp_1_0_alt_0_contract
#print axioms q_lab_clamp_2_0_0
#print axioms q_lab_clamp_2_0_0_contract
#print axioms q_lab_clamp_2_0_alt_0
#print axioms q_lab_clamp_2_0_alt_0_contract
#print axioms q_lab_clamp_3_0_0
#print axioms q_lab_clamp_3_0_0_contract
#print axioms q_lab_clamp_3_0_alt_0
#print axioms q_lab_clamp_3_0_alt_0_contract
#print axioms q_lab_bounds_1_0_0
#print axioms q_lab_strict_chain_1_0_0
#print axioms q_lab_signed_1_0_0
#print axioms q_lab_signed_1_0_1
#print axioms q_lab_signed_1_0_0_contract
#print axioms q_lab_signed_2_0_0
#print axioms q_lab_signed_2_0_1
#print axioms q_lab_signed_2_0_0_contract
#print axioms q_lab_int_parts_1_0_0
#print axioms q_lab_int_parts_1_0_0_contract
#print axioms q_lab_int_parts_1_0_alt_0
#print axioms q_lab_int_parts_1_0_alt_0_contract
#print axioms q_lab_int_parts_2_0_0
#print axioms q_lab_int_parts_2_0_0_contract
#print axioms q_lab_balance_1_0_0
#print axioms q_lab_balance_1_0_0_contract
#print axioms q_lab_mirror_1_0_0
#print axioms q_lab_mirror_1_0_0_contract
#print axioms q_lab_distance_1_0_0
#print axioms q_lab_distance_1_0_0_contract
#print axioms q_lab_distance_1_0_alt_0
#print axioms q_lab_distance_1_0_alt_0_contract
#print axioms q_lab_merge_1_0_0
#print axioms q_lab_merge_1_0_0_contract
#print axioms q_lab_overdraft_2_0_0
#print axioms q_lab_overdraft_2_0_1
#print axioms q_lab_overdraft_2_0_0_contract
#print axioms q_lab_overdraft_1_0_0
#print axioms q_lab_overdraft_1_0_1
#print axioms q_lab_overdraft_1_0_2
#print axioms q_lab_overdraft_1_0_3
#print axioms q_lab_overdraft_1_0_0_contract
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
#print axioms q_lab_cross_1_0_0
#print axioms q_lab_cross_1_0_0_contract
#print axioms q_lab_factor_step_1_0_law_lab_factor_step_1_s0
#print axioms q_lab_factor_step_1_0_law_lab_factor_step_1_s1
#print axioms q_lab_factor_step_1_0_0
#print axioms q_lab_factor_step_2_0_law_lab_factor_step_2_s0
#print axioms q_lab_factor_step_2_0_law_lab_factor_step_2_s1
#print axioms q_lab_factor_step_2_0_law_lab_factor_step_2_s2
#print axioms q_lab_factor_step_2_0_0
#print axioms q_lab_turn_1_0_s0
#print axioms q_lab_turn_1_0_s1
#print axioms q_lab_turn_1_0_law_lab_turn_1_s0
#print axioms q_lab_turn_1_0_law_lab_turn_1_s1
#print axioms q_lab_turn_1_0_law_lab_turn_1_s4
#print axioms q_lab_turn_1_0_0
#print axioms q_lab_fraction_2_0_0
#print axioms q_lab_fraction_2_0_0_contract
#print axioms q_lab_fraction_3_0_0
#print axioms q_lab_fraction_3_0_0_contract
#print axioms q_lab_fraction_1_0_0
#print axioms q_lab_fraction_1_0_1
#print axioms q_lab_fraction_1_0_2
#print axioms q_lab_fraction_1_0_0_contract
#print axioms q_lab_unit_1_0_0
#print axioms q_lab_unit_1_0_0_contract
#print axioms q_lab_reciprocal_1_0_0
#print axioms q_lab_reciprocal_1_0_0_contract
#print axioms q_lab_reciprocal_1_0_0_law1
#print axioms q_lab_rescale_1_0_0
#print axioms q_lab_rescale_1_0_1
#print axioms q_lab_rescale_1_0_2
#print axioms q_lab_rescale_1_0_3
#print axioms q_lab_rescale_1_0_0_contract
#print axioms q_lab_negative_price_1_0_0
#print axioms q_lab_negative_price_1_0_1
#print axioms q_lab_negative_price_1_0_2
#print axioms q_lab_negative_price_1_0_0_contract
#print axioms q_lab_price_pair_1_0_0
#print axioms q_lab_price_pair_1_0_1
#print axioms q_lab_price_pair_1_0_2
#print axioms q_lab_price_pair_1_0_3
#print axioms q_lab_price_pair_1_0_0_contract
#print axioms q_lab_product_1_0_0
#print axioms q_lab_product_1_0_0_contract
#print axioms q_lab_product_1_0_0_law3
#print axioms q_lab_normal_1_0_law_lab_normal_1_s0
#print axioms q_lab_normal_1_0_0
#print axioms q_lab_rat_turn_1_0_law_lab_rat_turn_1_s0
#print axioms q_lab_rat_turn_1_0_0
#print axioms q_lab_rat_group_1_0_law_lab_rat_group_1_s0
#print axioms q_lab_rat_group_1_0_law_lab_rat_group_1_s1
#print axioms q_lab_rat_group_1_0_law_lab_rat_group_1_s2
#print axioms q_lab_rat_group_1_0_0
#print axioms q_lab_unit_sides_right_0_law_lab_unit_sides_right_s0
#print axioms q_lab_unit_sides_right_0_law_lab_unit_sides_right_s1
#print axioms q_lab_unit_sides_right_0_law_lab_unit_sides_right_s2
#print axioms q_lab_unit_sides_right_0_law_lab_unit_sides_right_s3
#print axioms q_lab_unit_sides_right_0_0
#print axioms q_lab_unit_sides_1_0_law_lab_unit_sides_1_s0
#print axioms q_lab_unit_sides_1_0_0
#print axioms q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s1
#print axioms q_lab_cancel_fraction_1_0_law_lab_cancel_fraction_1_s3
#print axioms q_lab_cancel_fraction_1_0_0
#print axioms q_lab_left_inverse_1_0_law_lab_left_inverse_1_s0
#print axioms q_lab_left_inverse_1_0_law_lab_left_inverse_1_s2
#print axioms q_lab_left_inverse_1_0_law_lab_left_inverse_1_s3
#print axioms q_lab_left_inverse_1_0_0
#print axioms q_lab_undo_pair_1_0_0
#print axioms q_lab_unique_1_0_0
#print axioms q_lab_unique_1_0_alt_0
#print axioms q_lab_identify_1_0_0
#print axioms q_lab_opposite_1_0_0
#print axioms q_lab_opposite_1_0_0_contract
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
#print axioms q_lab_fold_1_0_0
#print axioms q_lab_fold_1_0_0_start
#print axioms q_lab_fold_1_0_0_step
#print axioms q_lab_fold_1_0_0_contract
#print axioms q_lab_fold_1_0_alt_0
#print axioms q_lab_fold_1_0_alt_0_start
#print axioms q_lab_fold_1_0_alt_0_step
#print axioms q_lab_fold_1_0_alt_0_contract
#print axioms q_lab_length_1_0_0
#print axioms q_lab_length_1_0_0_start
#print axioms q_lab_length_1_0_0_step
#print axioms q_lab_length_1_0_0_contract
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
#print axioms q_lab_parcel_1_0_0
#print axioms q_lab_parcel_1_0_1
#print axioms q_lab_parcel_1_0_0_contract
#print axioms q_lab_freight_1_0_0
#print axioms q_lab_freight_1_0_1
#print axioms q_lab_freight_1_0_2
#print axioms q_lab_freight_1_0_0_contract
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
#print axioms q_lab_no_first_1_0_0
#print axioms q_lab_least_1_0_law_lab_least_1_s2
#print axioms q_lab_least_1_0_0
#print axioms q_lab_table_1_0_0
#print axioms q_lab_table_1_0_0_start
#print axioms q_lab_table_1_0_0_step
#print axioms q_lab_table_1_0_0_contract
#print axioms q_lab_earlier_1_0_0
#print axioms q_lab_earlier_1_0_0_contract
#print axioms q_lab_digits_1_0_0
#print axioms q_lab_digits_1_0_0_start
#print axioms q_lab_digits_1_0_0_step
#print axioms q_lab_digits_1_0_0_contract
#print axioms q_lab_overflow_1_0_0
#print axioms q_lab_overflow_1_0_1
#print axioms q_lab_overflow_1_0_2
#print axioms q_lab_overflow_1_0_3
#print axioms q_lab_overflow_1_0_0_contract
#print axioms q_lab_bit_pair_1_0_0
#print axioms q_lab_bit_pair_1_0_1
#print axioms q_lab_bit_pair_1_0_2
#print axioms q_lab_bit_pair_1_0_3
#print axioms q_lab_bit_pair_1_0_0_contract
#print axioms q_lab_bit_depth_1_0_law_lab_bit_depth_1_s2
#print axioms q_lab_bit_depth_1_0_0
#print axioms q_lab_add_witness_1_0_law_lab_add_witness_1_s7
#print axioms q_lab_add_witness_1_0_0
#print axioms q_lab_add_divides_1_0_s5
#print axioms q_lab_add_divides_1_0_0
#print axioms q_lab_add_divides_1_0_alt_0
#print axioms q_lab_inverse_map_1_0_0
#print axioms q_lab_inverse_map_1_0_alt_0
#print axioms q_lab_square_sign_1_0_0
#print axioms q_lab_square_sign_1_0_1
#print axioms q_lab_square_sign_1_0_0_contract
#print axioms q_lab_square_sign_parity_0_law_lab_square_sign_parity_s0
#print axioms q_lab_square_sign_parity_0_law_lab_square_sign_parity_s1
#print axioms q_lab_square_sign_parity_0_law_lab_square_sign_parity_s2
#print axioms q_lab_square_sign_parity_0_law_lab_square_sign_parity_s3
#print axioms q_lab_square_sign_parity_0_0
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
#print axioms q_lab_half_root_1_0_0
#print axioms q_lab_seed_1_0_law_lab_seed_1_s3
#print axioms q_lab_seed_1_0_0
#print axioms q_lab_drop_1_0_s0
#print axioms q_lab_drop_1_0_law_lab_drop_1_s0
#print axioms q_lab_drop_1_0_law_lab_drop_1_s1
#print axioms q_lab_drop_1_0_0
#print axioms q_lab_drop_1_0_alt_0
#print axioms q_s2_6_sqrt_1_0_s0
#print axioms q_s2_6_sqrt_1_0_0
#print axioms q_s2_6_sqrt_clear_0_law_s2_6_sqrt_clear_s0
#print axioms q_s2_6_sqrt_clear_0_law_s2_6_sqrt_clear_s1
#print axioms q_s2_6_sqrt_clear_0_0
#print axioms q_s2_6_sqrt_2_0_s1
#print axioms q_s2_6_sqrt_2_0_s2
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s3
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s4
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s5
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s6
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s7
#print axioms q_s2_6_sqrt_2_0_law_s2_6_sqrt_2_s8
#print axioms q_s2_6_sqrt_2_0_0
#print axioms q_s2_6_sqrt_2_0_alt_0
#print axioms q_lab_flip_diagonal_1_0_law_lab_flip_diagonal_1_s0
#print axioms q_lab_flip_diagonal_1_0_law_lab_flip_diagonal_1_s1
#print axioms q_lab_flip_diagonal_1_0_0
#print axioms q_lab_diagonal_1_0_law_lab_diagonal_1_s2
#print axioms q_lab_diagonal_1_0_0
#print axioms q_lab_invert_at_zero_1_0_0
#print axioms q_lab_period_sum_1_0_law_lab_period_sum_1_s5
#print axioms q_lab_period_sum_1_0_0
#print axioms q_lab_period_sum_1_0_alt_0
#print axioms q_lab_many_periods_1_0_s3
#print axioms q_lab_many_periods_1_0_law_lab_many_periods_1_s3
#print axioms q_lab_many_periods_1_0_law_lab_many_periods_1_s4
#print axioms q_lab_many_periods_1_0_0
#print axioms q_lab_two_windows_1_0_law_lab_two_windows_1_s4
#print axioms q_lab_two_windows_1_0_law_lab_two_windows_1_s5
#print axioms q_lab_two_windows_1_0_0
#print axioms q_lab_uniform_window_1_0_law_lab_uniform_window_1_s4
#print axioms q_lab_uniform_window_1_0_0
#print axioms q_lab_reflect_bound_1_0_0
#print axioms q_lab_translate_gaps_1_0_law_lab_translate_gaps_1_s10
#print axioms q_lab_translate_gaps_1_0_0
