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
