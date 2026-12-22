import Mathlib
import Archive.Wiedijk100Theorems.AbelRuffini
import PrimeNumberTheoremAnd.Consequences
import PrimeNumberTheoremAnd.PerronFormula
import PrimeNumberTheoremAnd.IEANTN.ZetaDefinitions
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
import RiemannHypothesisProject.GuinandWeilConcrete.PolynomialGaussianFormulaIdentity
import RiemannHypothesisProject.RiemannVonMangoldt.RiemannXiJensen
import RiemannHypothesisProject.LiCriterion.ZetaBombieriLagariasCriterion
import RiemannHypothesisProject.LiCriterion.WeilPairing
import RiemannHypothesisProject.SelfAdjointSpectralBridge
import RiemannHypothesisProject.Hardy.CriticalLineZeroInfinitude
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

namespace Q
def atSeven (f : Nat → Nat) := f 7
def sumAt (f g : Nat → Nat) := f 5 + g 7
theorem powPair (a b : Nat) : a ^ (b+1) * a = a ^ b * a * a := by rw [Nat.pow_succ]
theorem addFront (a b c : Nat) (e : b + c = c + b) : a + (b + c) = a + (c + b) :=
  congrArg (Nat.add a) e
end Q
namespace Q
def Step (a : Nat) := ∀ b : Nat, a + b = b + a → a + Nat.succ b = Nat.succ b + a
theorem sumInd (a : Nat) (z : a + 0 = 0 + a) (step : Step a) : ∀ b : Nat, a + b = b + a :=
  Nat.rec (motive := fun b => a + b = b + a) z step
def Least (P : Nat → Prop) := ∃ n, P n ∧ ∀ m, P m → n ≤ m
def Falls (P : Nat → Prop) := ∀ n, P n → ∃ m, m < n ∧ P m
theorem smaller (P : Nat → Prop) (h : Least P → False) : Falls P := by
  intro n pn
  apply Classical.byContradiction
  intro none
  exact h ⟨n,pn,fun m pm => Nat.le_of_not_lt (fun l => none ⟨m,l,pm⟩)⟩
theorem descent (P : Nat → Prop) (d : Falls P) (e : ∃ n, P n) : False := by
  obtain ⟨n,pn⟩ := e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,l,pm⟩ := d n pn
    exact ih m l pm
theorem move (c : Nat) {a b : Nat} (h : a ≤ b) : c + a ≤ c + b := Nat.add_le_add_left h c
theorem opposite (a : Int) : a + -a = 0 := by omega
theorem sign (a : Nat) : Int.negSucc a = -Int.ofNat (Nat.succ a) := rfl
theorem magnitude (a : Nat) : Int.natAbs (Int.ofNat a) = a := rfl
theorem subFlip (a b : Int) : b - a = -(a - b) := by omega
theorem cross (a b c d : Int) (h : b ≠ 0 ∧ d ≠ 0) :
    a * d = c * b → Rat.divInt a b = Rat.divInt c d :=
  (Rat.divInt_eq_divInt_iff h.1 h.2).mpr
theorem two (a : Rat) : a * 2 = a + a := by
  have e : (2 : Rat) = 1 + 1 := by exact Rat.natCast_add 1 1
  rw [e, Rat.mul_add, Rat.mul_one]
end Q
def mid (a b : Rat) := (a + b) / 2
namespace Q
theorem low (a b : Rat) : a + a < a + b → a < mid a b := by
  intro h
  apply (Rat.lt_div_iff (by decide : (0:Rat) < 2)).mpr
  rwa [two]
theorem high (a b : Rat) : a + b < b + b → mid a b < b := by
  intro h
  apply (Rat.div_lt_iff (by decide : (0:Rat) < 2)).mpr
  rwa [two]
end Q

namespace Q
theorem ratMoveL (a b : Rat) : a < b → a + a < a + b := Rat.add_lt_add_left.mpr
theorem ratMoveR (a b : Rat) : a < b → a + b < b + b := Rat.add_lt_add_right.mpr
def AddLaws := (∀ a b : Rat, a + b = b + a) ∧
    (∀ a b c : Rat, a + b + c = a + (b + c)) ∧
    (∀ a : Rat, a + 0 = a) ∧ (∀ a : Rat, a + -a = 0)
def MulLaws := (∀ a b : Rat, a * b = b * a) ∧
    (∀ a b c : Rat, a * b * c = a * (b * c)) ∧
    (∀ a : Rat, a * 1 = a)
def Distrib := ∀ a b c : Rat, a * (b+c) = a*b + a*c
def Inverses := ∀ a : Rat, a ≠ 0 → a⁻¹ * a = 1
structure FieldLaws : Prop where
  add : AddLaws
  mul : MulLaws
  distrib : Distrib
  inv : Inverses
  distinct : (0 : Rat) ≠ 1
theorem ratAdd : AddLaws := ⟨Rat.add_comm,Rat.add_assoc,Rat.add_zero,Rat.add_neg_cancel⟩
theorem ratMul : MulLaws := ⟨Rat.mul_comm,Rat.mul_assoc,Rat.mul_one⟩
theorem distinct : (0:Rat) ≠ 1 := by decide
def RingLaws := AddLaws ∧ MulLaws ∧ Distrib
theorem makeField (r : RingLaws) (i : Inverses) (d : (0:Rat) ≠ 1) : FieldLaws :=
  ⟨r.1,r.2.1,r.2.2,i,d⟩

def Root (n : Nat) := ∃ a : Nat, 0 < n ∧ a*a = 2*(n*n)
theorem modTwo (x : Nat) : x*x % 2 = x % 2 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]
theorem evenDouble (x : Nat) : 2*(x*x) % 2 = 0 := by omega
def EvenRule := ∀ a b : Nat, a*a = 2*(b*b) → a % 2 = 0
def Smaller (n : Nat) := ∃ m, m < n ∧ Root m
theorem shrink (rule : EvenRule) (n : Nat) (h : Root n) : Smaller n := by
  obtain ⟨a,hn,eq⟩ := h
  have ha := rule a n eq
  let k := a / 2
  have hk : a = 2*k := by unfold k; omega
  rw [hk, show 2*k*(2*k) = 2*(2*(k*k)) by ac_rfl] at eq
  have e := (Nat.mul_left_cancel (by decide : 0 < 2) eq).symm
  have hn2 := Nat.mul_pos hn hn
  have kp : 0 < k := by
    apply Nat.lt_of_not_ge
    intro h0
    have hz : k = 0 := by omega
    rw [hz] at e
    simp at e
    omega
  have lt : k < n := by
    apply Nat.lt_of_not_ge
    intro hge
    have hh := Nat.mul_le_mul hge hge
    have pos := Nat.mul_pos kp kp
    omega
  exact ⟨k,lt,n,kp,e⟩
theorem reduceAt (n : Nat) (h : Root n) (rule : EvenRule) : Smaller n := shrink rule n h
theorem conflict (P : Nat → Prop) (least : Least P) (d : Falls P) : False := by
  obtain ⟨n,pn,h⟩ := least
  obtain ⟨m,l,pm⟩ := d n pn
  exact Nat.not_le_of_lt l (h m pm)
theorem clearDen (q : Rat) (h : q*q = 2) :
    q.num.natAbs * q.num.natAbs = 2 * (q.den*q.den) := by
  have p : (q.den:Int) ≠ 0 := by exact_mod_cast q.den_nz
  have e : Rat.divInt q.num q.den * Rat.divInt q.num q.den = Rat.divInt 2 1 := by
    rw [Rat.num_divInt_den, h]
    rfl
  rw [Rat.divInt_mul_divInt] at e
  have ce := (Rat.divInt_eq_divInt_iff (Int.mul_ne_zero p p) (by decide : (1:Int) ≠ 0)).mp e
  rw [Int.mul_one] at ce
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, show Int.natAbs 2 = 2 by rfl] using congrArg Int.natAbs ce
end Q
namespace Q
theorem pack : AddLaws ∧ (MulLaws ∧ Distrib) → RingLaws := id
theorem first (b a c : Rat) (h : a*c = 1) : b = b*(a*c) := by rw [h, Rat.mul_one]
theorem last (b a c : Rat) (h : b*a = 1) : b*a*c = c := by rw [h, Rat.one_mul]
end Q
namespace Q
def ConsStep {A : Type} (P : List A → Prop) :=
  ∀ x xs, P xs → P (x :: xs)
theorem consAt {A : Type} (P : List A → Prop) (x : A) (xs : List A)
    (step : ConsStep P) : P xs → P (x :: xs) := step x xs
theorem lists {A : Type} (P : List A → Prop) (e : P []) (s : ConsStep P) :
    ∀ xs, P xs := List.rec (motive := P) e s
def Shrinks := ∀ n : Nat, 0 < n → n / 2 < n
def History (n : Nat) := ∀ m : Nat, m < n → Nat
def Body := ∀ n : Nat, History n → Nat
def bitsBody (d : Shrinks) : Body :=
  fun n recCall => if h : 0 < n then Nat.succ (recCall (n/2) (d n h)) else 0
noncomputable def run (f : Body) : Nat → Nat :=
  WellFounded.fix (C := fun _ => Nat) Nat.lt_wfRel.wf f
theorem run_eq (f : Body) (n : Nat) : run f n = f n (fun m _ => run f m) :=
  WellFounded.fix_eq _ _ _
theorem stepBits (d : Shrinks) (n : Nat) (h : 0 < n) :
    run (bitsBody d) n = Nat.succ (run (bitsBody d) (n/2)) := by
  rw [run_eq]
  simp only [bitsBody, dif_pos h]
theorem zeroBits (d : Shrinks) : run (bitsBody d) 0 = 0 := by
  rw [run_eq]
  simp [bitsBody]
def mod2 (a : Nat) := a % 2
theorem asRoot (a n : Nat) (p : 0 < n) (e : a*a = 2*(n*n)) : Root n := ⟨a,p,e⟩
theorem denPos (q : Rat) : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
end Q
namespace Q
def BitSpec (f : Nat → Nat) := f 0 = 0 ∧ ∀ n, 0 < n → f n = Nat.succ (f (n/2))
theorem bitsOK (d : Shrinks) : BitSpec (run (bitsBody d)) := ⟨zeroBits d,stepBits d⟩
end Q

namespace Q
theorem toMin {A : Type} [LinearOrder A] (a b : A) : a ≤ b → min a b = a :=
  min_eq_left
theorem fromMin {A : Type} [LinearOrder A] (a b : A) (h : min a b = a) : a ≤ b :=
  h ▸ min_le_right a b

def Before (P : Nat → Prop) (n : Nat) := ∀ m : Nat, m < n → P m
theorem emptyBefore (P : Nat → Prop) : Before P 0 :=
  fun m h => False.elim (Nat.not_lt_zero m h)
theorem extendBefore (P : Nat → Prop) (n : Nat) (earlier : Before P n) (current : P n) :
    Before P (Nat.succ n) := by
  intro m h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hm | hm
  · exact earlier m hm
  · exact hm.symm ▸ current
end Q
