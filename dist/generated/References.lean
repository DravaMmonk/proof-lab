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

namespace Q

def turn (n : Nat) := if n < 3 then (n + 1) % 3 else n
def flip (n : Nat) := if n < 3 then (3 - n) % 3 else n
def TurnFlip (n : Nat) := flip (turn n)
def FlipTurn (n : Nat) := turn (flip n)

section
variable {G H : Type} [Group G] [Group H] (f : G →* H)

def KernelIso := Nonempty ((G ⧸ f.ker) ≃* f.range)
theorem kernelIso : KernelIso f := ⟨QuotientGroup.quotientKerEquivRange f⟩
theorem indexImage (h : KernelIso f) : f.ker.index = Nat.card f.range := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e.toEquiv

end
end Q

namespace Q
def image {R : Type} [CommRing R] (I : Ideal R) (r : R) := Ideal.Quotient.mk I r
def numeral (F : Type) [Field F] (n : Nat) : F := n

theorem positiveChar (F : Type) [Field F] [Fintype F] :
    ∃ n : Nat, 0 < n ∧ numeral F n = 0 :=
  ⟨ringChar F, (CharP.char_is_prime F (ringChar F)).pos, CharP.cast_eq_zero F _⟩

theorem raiseOne {F : Type} [Field F] [Fintype F] (x : F)
    (h : x ^ (Fintype.card F - 1) = 1) : x ^ Fintype.card F = x := by
  calc
    x ^ Fintype.card F = x ^ (Fintype.card F - 1 + 1) := by rw [Nat.sub_add_cancel Fintype.card_pos]
    _ = x := by rw [pow_succ, h, one_mul]

end Q

namespace Q

open Polynomial

theorem sumRoot {F : Type} [Field F] (p q : Polynomial F) (a : F)
    (hp : IsRoot p a) (hq : IsRoot q a) : IsRoot (p + q) a := by
  change eval a p = 0 at hp
  change eval a q = 0 at hq
  change eval a (p + q) = 0
  rw [eval_add, hp, hq, add_zero]

theorem fiveBasis {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 5) K V) : Module.finrank K V = 5 := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

abbrev Vec := Rat × Rat
def origin : Vec := (0, 0)
def ex : Vec := (1, 0)
def ey : Vec := (0, 1)
def twiceThrice (v : Vec) := (2 * v.1, 3 * v.2)
def EigenAt (v : Vec) := twiceThrice v = (2 : Rat) • v
def NonzeroVec (v : Vec) := v ≠ 0
theorem zeroVec : EigenAt origin ∧ (NonzeroVec origin → False) := by
  norm_num [NonzeroVec, EigenAt, origin, twiceThrice, Prod.ext_iff]
theorem axisOne : EigenAt ex ∧ NonzeroVec ex := by
  norm_num [NonzeroVec, EigenAt, ex, twiceThrice, Prod.ext_iff]
theorem axisTwo : NonzeroVec ey ∧ (EigenAt ey → False) := by
  norm_num [NonzeroVec, EigenAt, ey, twiceThrice, Prod.ext_iff]

end Q

namespace Q

section
variable {n : Nat} [NeZero n]

noncomputable def charSum (a : ZMod n) : Complex :=
  ∑ χ : DirichletCharacter Complex n, χ a

noncomputable def charFilter (a b : ZMod n) : Complex :=
  ∑ χ : DirichletCharacter Complex n, χ a⁻¹ * χ b

omit [NeZero n] in
theorem collect (a b : ZMod n) : charFilter a b = charSum (a⁻¹ * b) := by
  simp only [charFilter, charSum, map_mul]

theorem orthogonal (a : ZMod n) (h : a ≠ 1) : charSum a = 0 :=
  DirichletCharacter.sum_characters_eq_zero Complex h

theorem charCard (m : Nat) [NeZero m] :
    Nat.card (DirichletCharacter Complex m) = m.totient :=
  DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex m

end

section
variable {F E : Type} [Field F] [Field E] [Algebra F E]

def SplitIn (p : Polynomial F) (E : Type) [Field E] [Algebra F E] : Prop :=
  (p.map (algebraMap F E)).Splits

theorem minimalSplits (x : E) [IsGalois F E] : SplitIn (minpoly F x) E :=
  IsGalois.splits F x

end
end Q

namespace Q
abbrev Units (n : Nat) := (ZMod n)ˣ
theorem unitsCard (n : Nat) [NeZero n] : Nat.card (Q.Units n) = n.totient := by
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units_eq_totient n
theorem countChars (n : Nat) (hn : 0 < n) :
    Nat.card (DirichletCharacter Complex n) = n.totient := by
  letI : NeZero n := ⟨ne_of_gt hn⟩
  exact charCard n
end Q

def Q.SolvableGal {F : Type} [Field F] (p : Polynomial F) : Prop := IsSolvable p.Gal

namespace Q

open Polynomial AbelRuffini
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

-- Separate the arithmetic test, the action on roots and the solvability obstruction.
noncomputable def quintic (b : ℕ) : Polynomial ℚ := Φ ℚ 4 b
abbrev Eisen (b : ℕ) : Prop := 2 ∣ b ∧ ¬4 ∣ b
theorem irreducibleQuintic (b : ℕ) (e : Eisen b) : Irreducible (quintic b) :=
  irreducible_Phi 4 b 2 (by decide) (by decide) e.1 e.2

def fiveRoots (b : ℕ) : Prop := Fintype.card ((quintic b).rootSet ℂ) = 5
def fullAction (b : ℕ) : Prop :=
  Function.Surjective (Polynomial.Gal.galActionHom (quintic b) ℂ)
def permSolvable (b : ℕ) : Prop := IsSolvable (Equiv.Perm ((quintic b).rootSet ℂ))

theorem countRoots (b : ℕ) (hi : Irreducible (quintic b)) : fiveRoots b :=
  complex_roots_Phi 4 b hi.separable
theorem allPermutations (b : ℕ) (hb : b < 4) (hi : Irreducible (quintic b)) : fullAction b :=
  (gal_Phi 4 b hb hi).2
theorem solvableImage (b : ℕ) (h : fullAction b) (hs : SolvableGal (quintic b)) :
    permSolvable b := by
  letI : IsSolvable (quintic b).Gal := hs
  exact solvable_of_surjective (f := Polynomial.Gal.galActionHom (quintic b) ℂ) h
theorem permObstruction (b : ℕ) (h : fiveRoots b) : permSolvable b → False := by
  apply Equiv.Perm.not_solvable ((quintic b).rootSet ℂ)
  unfold fiveRoots at h
  rw_mod_cast [Cardinal.mk_fintype, h]

theorem algebraicRoot (b : ℕ) (hi : Irreducible (quintic b)) :
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ Polynomial.aeval x (quintic b) = 0 := by
  have count : Fintype.card ((quintic b).rootSet ℂ) = 5 := countRoots b hi
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ((quintic b).rootSet ℂ) by
    rw [count]; decide)
  obtain ⟨hn, he⟩ := Polynomial.mem_rootSet.mp hx
  exact ⟨x, ⟨quintic b, hn, he⟩, he⟩

end Q

namespace Q

open Filter Topology

abbrev Approx := CauSeq Rat abs
def SameReal (a b : Approx) := a ≈ b

noncomputable def asReal (q : Rat) : Real := q
theorem reflectSquare (q : Rat) (h : asReal q * asReal q = 2) : q * q = 2 := by
  apply Rat.cast_injective (α := Real)
  simpa [asReal] using h

noncomputable def recip (n : Nat) : Real := 1 / (n + 1 : Real)
theorem recipPos (n : Nat) : 0 < recip n := by unfold recip; positivity
theorem recipAnti {m n : Nat} (h : m ≤ n) : recip n ≤ recip m := by
  unfold recip
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

def Limit (u : Nat → Real) (a : Real) := Tendsto u atTop (𝓝 a)
def Tail (e : Real) (k : Nat) := ∀ n : Nat, k ≤ n → recip n < e
theorem tailAt (e : Real) (m : Nat) (h : recip m < e) : Tail e m :=
  fun _ hn => lt_of_le_of_lt (recipAnti hn) h

theorem tailLimit (h : ∀ e : Real, 0 < e → ∃ k, Tail e k) : Limit recip 0 := by
  refine Metric.tendsto_atTop.mpr (fun e he => ?_)
  obtain ⟨k, hk⟩ := h e he
  exact ⟨k, fun n hn => by simpa only [Real.dist_eq, sub_zero, abs_of_pos (recipPos n)] using hk n hn⟩

end Q

namespace Q

def unitOpen := Set.Ioo (0 : Real) 1
def Upper (S : Set Real) (b : Real) := b ∈ upperBounds S
theorem unitSup : IsLUB unitOpen 1 := isLUB_Ioo (by norm_num)
theorem zeroNotUpper : Upper unitOpen 0 → False := by
  intro h
  have h' := h (a := 1 / 2) (by norm_num [unitOpen])
  norm_num at h'
theorem twoNotLeast : Upper unitOpen 2 ∧ (IsLUB unitOpen 2 → False) :=
  ⟨fun _ h => le_trans h.2.le (by norm_num), fun h => (by norm_num : (1:Real) ≠ 2) (unitSup.unique h)⟩
noncomputable def recipQuarter : Real := 1 / 4

end Q

namespace Q
open Filter Topology

theorem limitAdd {u v : Nat → Real} {a b : Real} (hu : Limit u a) (hv : Limit v b) :
    Limit (u + v) (a + b) := Filter.Tendsto.add hu hv

theorem limitUnique {u : Nat → Real} {a b : Real} (hx : Limit u a) (hy : Limit u b) :
    a = b := tendsto_nhds_unique hx hy

noncomputable def ceiling (u : Nat → Real) := ⨆ n, u n
theorem boundedMono (u : Nat → Real) (h : Monotone u) (b : BddAbove (Set.range u)) :
    Limit u (ceiling u) := tendsto_atTop_ciSup h b

noncomputable def partials (u : Nat → Real) (n : Nat) := ∑ i ∈ Finset.range n, u i
noncomputable def alternating (n : Nat) := (-1) ^ n * recip n
noncomputable def absolute (u : Nat → Real) (n : Nat) := |u n|
def Converges (u : Nat → Real) := ∃ a, Limit (partials u) a
def Escapes (u : Nat → Real) := Tendsto u atTop atTop

theorem notFinite (u : Nat → Real) (h : Escapes u) (a : Real) (ha : Limit u a) : False := by
  have h₁ := (tendsto_atTop.1 h) (a + 1)
  have h₂ := (show Tendsto u atTop (𝓝 a) from ha).eventually (gt_mem_nhds (lt_add_one a))
  obtain ⟨n, hn, hn'⟩ := (h₁.and h₂).exists
  exact (not_lt_of_ge hn) hn'

theorem altConverges (h : Antitone recip) (hz : Limit recip 0) : Converges alternating :=
  h.tendsto_alternating_series_of_tendsto_zero hz

theorem absAlt : absolute alternating = recip := by
  ext n
  simp [absolute, alternating, abs_mul, abs_of_pos (recipPos n)]

def ProductConverges (u : Nat → Real) := Multipliable fun n => 1 + u n
theorem absSummable (u : Nat → Real) (h : Converges (absolute u)) : Summable u := by
  obtain ⟨a, ha⟩ := h
  have h' := (hasSum_iff_tendsto_nat_of_nonneg (f := absolute u) (fun i => abs_nonneg _) a).mpr ha
  exact h'.summable.of_norm_bounded fun n => le_of_eq (Real.norm_eq_abs (u n))

end Q
def Q.Dominated (u v : Nat → Real) := ∀ n, ‖u n‖ ≤ v n

namespace Q
open Filter Topology

def SubLimit (u : Nat → Real) (a : Real) := ∃ r : Nat → Nat, StrictMono r ∧ Limit (u ∘ r) a
def InSet (u : Nat → Real) (s : Set Real) := ∀ n, u n ∈ s
theorem subLimit (s : Set Real) (u : Nat → Real) (h : IsCompact s) (hu : InSet u s) :
    ∃ a, a ∈ s ∧ SubLimit u a := h.tendsto_subseq hu

noncomputable def decode (x : Real) : Nat → Bool := by
  classical
  exact if h : x ∈ cantorSet then cantorSetEquivNatToBool ⟨x,h⟩ else fun _ => false
theorem decodeOnto : Function.Surjective decode := by
  intro b
  let x := cantorSetEquivNatToBool.symm b
  exact ⟨x.val, by simp [decode, x.property, x]⟩

def diagonal (t : Nat → Nat → Bool) (n : Nat) := !(t n n)
theorem diagonalDiff (t : Nat → Nat → Bool) (n : Nat) :
    t n n = diagonal t n → False := by
  unfold diagonal
  cases t n n <;> decide

def GoodDelta (e d : Real) :=
  ∀ x y : Real, dist x y < d → dist (2 * x) (2 * y) < e
theorem deltaBound (e d : Real) (hd : 2 * d ≤ e) : GoodDelta e d := by
  intro x y h
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:Real) < 2)]
  rw [Real.dist_eq] at h
  linarith

theorem tooLarge (h : GoodDelta 4 3) : False := by
  have bad := h 2 0 (by norm_num [Real.dist_eq])
  norm_num [Real.dist_eq] at bad

theorem hit (a b : Real) (f : Real → Real) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (lo : f a ≤ 0) (hi : 0 ≤ f b) :
    ∃ c : Real, c ∈ Set.Icc a b ∧ f c = 0 :=
  intermediate_value_Icc hab hf (show (0 : Real) ∈ Set.Icc (f a) (f b) from ⟨lo,hi⟩)

end Q

namespace Q
open Filter Topology

def SlopeLimit (f : Real → Real) (x m : Real) := Tendsto (slope f x) (𝓝[≠] x) (𝓝 m)
def DerivInside (f d : Real → Real) (a b : Real) :=
  ∀ x ∈ Set.Ioo a b, HasDerivAt f (d x) x

def SmoothTwo (f : Real → Real) (a b : Real) :=
  ContDiffOn Real 2 f (Set.uIcc a b)
noncomputable def linearApprox (f : Real → Real) (a b : Real) :=
  taylorWithinEval f 1 (Set.uIcc a b) a b
noncomputable def curvature (f : Real → Real) (x : Real) := iteratedDeriv 2 f x
def Between (a b x : Real) := x ∈ Set.uIoo a b

theorem remainder (f : Real → Real) (a b : Real) (h : a ≠ b) (sm : SmoothTwo f a b) :
    ∃ c : Real, Between a b c ∧
      f b - linearApprox f a b = curvature f c * (b - a) ^ 2 / 2 := by
  obtain ⟨c,hc,ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h sm
  exact ⟨c, hc, by simpa [curvature, linearApprox] using ht⟩

end Q

namespace Q
open MeasureTheory Filter Topology
open scoped Interval

noncomputable def lowSum (n : Nat) : Real :=
  (∑ i ∈ Finset.range (n+1), (i : Real) / (n+1 : Real)) / (n+1 : Real)
noncomputable def highSum (n : Nat) : Real :=
  (∑ i ∈ Finset.range (n+1), ((i : Real)+1) / (n+1 : Real)) / (n+1 : Real)

theorem sumGap : highSum = lowSum + recip := by
  ext n
  have h : (n : Real) + 1 ≠ 0 := by positivity
  simp only [highSum, lowSum, recip, Pi.add_apply, add_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

noncomputable def area (f : Real → Real) (a b : Real) := ∫ x in a..b, f x
noncomputable def prefixArea (f : Real → Real) (a : Real) := area f a
def CanIntegrate (f : Real → Real) (a b : Real) := IntervalIntegrable f volume a b
def Primitive (f g : Real → Real) (a b : Real) :=
  ∀ x ∈ Set.uIcc a b, HasDerivAt f (g x) x
def MeasurableNear (g : Real → Real) (b : Real) := StronglyMeasurableAtFilter g (𝓝 b) volume

theorem ftcOne (f : Real → Real) (a b : Real) (hi : CanIntegrate f a b)
    (hm : MeasurableNear f b) (hc : ContinuousAt f b) : HasDerivAt (prefixArea f a) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem ftcTwo (f g : Real → Real) (a b : Real) (hp : Primitive f g a b) (hi : CanIntegrate g a b) :
    area g a b = f b - f a := intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi

def RayDeriv (f g : Real → Real) (a : Real) := ∀ x ∈ Set.Ioi a, HasDerivAt f (g x) x
def IntegrableTail (g : Real → Real) (a : Real) := IntegrableOn g (Set.Ioi a)
def AtInfinity (f : Real → Real) (m : Real) := Tendsto f atTop (𝓝 m)
noncomputable def tailArea (g : Real → Real) (a : Real) := ∫ x in Set.Ioi a, g x

theorem tailFTC (f g : Real → Real) (a m : Real) (hc : ContinuousWithinAt f (Set.Ici a) a) (hd : RayDeriv f g a)
    (hi : IntegrableTail g a) (ht : AtInfinity f m) : tailArea g a = m - f a :=
  integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi ht

noncomputable def mass (s : Set Real) := volume.real s
noncomputable def countArea (s : Set Real) := ∫ x, s.indicator (fun _ => (1 : Real)) x
theorem indicatorMass (s : Set Real) (hs : MeasurableSet s) : countArea s = mass s := by
  rw [countArea, integral_indicator hs, setIntegral_const]
  simp [mass]

end Q

namespace Q

noncomputable def halfReal : Real := 1/2
def InUnit (x : Real) := |x| < 1
noncomputable def powers (x : Real) (n : Nat) := x ^ n
noncomputable def geomValue (x : Real) := (1 - x)⁻¹
theorem geometricSum (x : Real) (h : InUnit x) : HasSum (powers x) (geomValue x) :=
  hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, InUnit] using h)
theorem geometricRadius (x : Real) (h : Summable (powers x)) : InUnit x := by
  simpa [InUnit, Real.norm_eq_abs] using (summable_geometric_iff_norm_lt_one.mp h)

noncomputable def integratedPower (x : Real) (n : Nat) : Real := ∫ t in (0:Real)..x, t ^ n
noncomputable def logTerms (x : Real) (n : Nat) := x ^ (n+1) / ((n:Real) + 1)
noncomputable def negLog (x : Real) := -Real.log (1 - x)
theorem integratePower (x : Real) : integratedPower x = logTerms x := by
  ext n
  simp [integratedPower, integral_pow, logTerms]
theorem logExpansion (x : Real) (h : InUnit x) : HasSum (logTerms x) (negLog x) :=
  Real.hasSum_pow_div_log_of_abs_lt_one h

def TermDerivs (g d : Nat → Real → Real) := ∀ n y, HasDerivAt (g n) (d n y) y
def Majorant (d : Nat → Real → Real) (u : Nat → Real) := ∀ n y, ‖d n y‖ ≤ u n
def SumsAt (g : Nat → Real → Real) (a : Real) := Summable fun n => g n a
noncomputable def functionSum (g : Nat → Real → Real) (x : Real) := ∑' n, g n x
theorem seriesDeriv (g d : Nat → Real → Real) (u : Nat → Real) (a x : Real)
    (hs : Summable u) (hd : TermDerivs g d) (hb : Majorant d u) (ha : SumsAt g a) :
    HasDerivAt (functionSum g) (functionSum d x) x := hasDerivAt_tsum hs hd hb ha x

noncomputable def expTerms (x : Real) (n : Nat) := x ^ n / n.factorial
noncomputable def sineTerms (x : Real) (n : Nat) := (-1)^n * x^(2*n+1) / (2*n+1).factorial
noncomputable def cosineTerms (x : Real) (n : Nat) := (-1)^n * x^(2*n) / (2*n).factorial
theorem expExpansion (x : Real) : HasSum (expTerms x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

end Q

namespace Q
noncomputable def seriesValue (u : Nat → Real) := ∑' n, u n
noncomputable def neg (x : Real) := -x
end Q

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

namespace Q
open Complex
open scoped ComplexConjugate

noncomputable def minusOne : ℂ := -1
noncomputable def minusI : ℂ := -I
noncomputable def conjugate (z : ℂ) := conj z
noncomputable def liftReal (x : ℝ) : ℂ := x
noncomputable def modulus (z : ℂ) := ‖z‖
noncomputable def polar (r a : ℝ) : ℂ := r * exp (a * I)
noncomputable def cpi := (Real.pi : ℂ)
noncomputable def fullTurn : ℂ := 2 * cpi * I
noncomputable def lowerCut : ℂ := -(cpi * I)
noncomputable def lowerPi := -Real.pi
def Principal (z : ℂ) := lowerPi < z.im ∧ z.im ≤ Real.pi

theorem negIRoot : minusI * minusI = minusOne ∧ (0 < minusI.im → False) := by
  simp [minusI,minusOne]
theorem iRoot : I * I = minusOne ∧ 0 < I.im := by simp [minusOne]
theorem eulerFinish : minusOne + 0 * I = minusOne := by simp

theorem turnNonzero : fullTurn = 0 → False := by
  unfold fullTurn cpi
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem upperPrincipal : Principal (cpi * I) := by
  simp [Principal,cpi,lowerPi,Real.pi_pos]
theorem lowerExcluded : Principal lowerCut → False := by
  simp [Principal,lowerCut,cpi,lowerPi]
theorem logExpInStrip (z : ℂ) (h : Principal z) : log (exp z) = z := log_exp h.1 h.2

noncomputable def along (f : ℂ → ℂ) (z u : ℂ) := fderiv ℝ f z u
def CR (f : ℂ → ℂ) (z : ℂ) := along f z I = I * along f z 1
theorem cauchyRiemann (f : ℂ → ℂ) (z : ℂ) :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ CR f z :=
  differentiableAt_complex_iff_differentiableAt_real
theorem conjDerivative (z u : ℂ) : along conjugate z u = conjugate u := by
  exact DFunLike.congr_fun (conjCLE.hasFDerivAt (x := z)).fderiv u
theorem conjObstruction : conjugate I = I * conjugate 1 → False := by
  intro h
  have hh := congrArg Complex.im h
  norm_num [conjugate] at hh

end Q

namespace Q
def Edge (z : ℂ) := |z.im| = Real.pi
end Q
namespace Q
open Complex Metric Filter Topology
open scoped ComplexConjugate

noncomputable def squareLength (z : ℂ) := z * conjugate z

theorem squareLinear (z : ℂ) : DifferentiableAt ℝ squareLength z :=
  differentiableAt_id.mul conjCLE.differentiableAt
theorem atDirection (z t : ℂ) : along squareLength z t = z * conj t + conj z * t := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).mul (conjCLE.hasFDerivAt (x := z))
  rw [along, show squareLength = id * ⇑conjCLE from rfl, h.fderiv]
  simp
theorem squareCR (z : ℂ) : CR squareLength z ↔ z = 0 := by
  rw [CR, atDirection, atDirection]
  simp only [conj_I, map_one, mul_one]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show (2 * I) * z = 0 by linear_combination -h)).resolve_left
    exact mul_ne_zero (by norm_num) I_ne_zero
  · rintro rfl
    simp

theorem anotherPoint (s : Set ℂ) (o : IsOpen s) (h : (0:ℂ) ∈ s) :
    ∃ w : ℂ, w ∈ s ∧ (w = 0 → False) := by
  have hs : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ s := mem_nhdsWithin_of_mem_nhds (o.mem_nhds h)
  exact (hs.and (self_mem_nhdsWithin : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0)).exists

theorem openAnalytic (s : Set ℂ) (f : ℂ → ℂ) (c : ℂ) (o : IsOpen s)
    (h : DifferentiableOn ℂ f s) (hc : c ∈ s) : AnalyticAt ℂ f c := h.analyticAt (o.mem_nhds hc)
theorem onOpen (s : Set ℂ) (f : ℂ → ℂ) (o : IsOpen s)
    (h : DifferentiableOn ℂ f s) (c : ℂ) (hc : c ∈ s) : DifferentiableAt ℂ f c :=
  h.differentiableAt (o.mem_nhds hc)
end Q

namespace Q
open Complex Metric Filter Topology
open scoped Real

noncomputable def roundTrip : ℝ := 2 * Real.pi
noncomputable def contour (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := ∮ z in C(c,r), f z
noncomputable def kernel (w z : ℂ) := (z - w)⁻¹
noncomputable def weighted (f : ℂ → ℂ) (w z : ℂ) := kernel w z * f z
def BoundaryEq (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) := Set.EqOn f g (sphere c r)
def OnDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := DifferentiableOn ℂ f (closedBall c r)
def Inside (c w : ℂ) (r : ℝ) := w ∈ ball c r
theorem circleZero (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (hr : 0 ≤ r)
    (h : OnDisk f c r) : contour f c r = 0 :=
  DiffContOnCl.circleIntegral_eq_zero hr (h.mono closure_ball_subset_closedBall).diffContOnCl
theorem circleResidue (c w : ℂ) (r : ℝ) (hw : Inside c w r) :
    contour (kernel w) c r = fullTurn := circleIntegral.integral_sub_inv_of_mem_ball hw
theorem circleValue (c w : ℂ) (r : ℝ) (f : ℂ → ℂ) (h : OnDisk f c r) (hw : Inside c w r) :
    contour (weighted f w) c r = fullTurn * f w := h.circleIntegral_sub_inv_smul hw
theorem weightedEq (c w : ℂ) (r : ℝ) (f g : ℂ → ℂ) (hw : Inside c w r)
    (h : BoundaryEq f g c r) :
    contour (weighted f w) c r = contour (weighted g w) c r := by
  apply circleIntegral.integral_congr (pos_of_mem_ball hw).le
  intro z hz
  simp only [weighted, h hz]

noncomputable def taylorTerms (f : ℂ → ℂ) (c z : ℂ) (n : Nat) :=
  (n.factorial : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c
def SameNear (f g : ℂ → ℂ) (c : ℂ) := f =ᶠ[𝓝 c] g

-- Removing the imaginary axis leaves two regions on which the constants can differ.
def islands : Set ℂ := {z | z.re ≠ 0}
def flat (_ : ℂ) : ℂ := 0
noncomputable def jump (z : ℂ) : ℂ := if z.re < 0 then 0 else 1

theorem jumpLeft {z : ℂ} (h : z.re < 0) : SameNear flat jump z := by
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with w hw
  exact (if_pos (show w.re < 0 from hw)).symm

theorem analyticPair : AnalyticOnNhd ℂ flat islands ∧ AnalyticOnNhd ℂ jump islands := by
  refine ⟨fun _ _ => analyticAt_const, ?_⟩
  intro z hz
  rcases lt_or_gt_of_ne (show z.re ≠ 0 from hz) with h | h
  · exact analyticAt_const.congr (jumpLeft h)
  · apply (analyticAt_const (v := (1 : ℂ))).congr
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with w hw
    exact (if_neg (not_lt.mpr (show 0 < w.re from hw).le)).symm

theorem agreeLeft : minusOne ∈ islands ∧ SameNear flat jump minusOne :=
  ⟨by simp [islands, minusOne], jumpLeft (by simp [minusOne])⟩

theorem differRight : (1 : ℂ) ∈ islands ∧ flat 1 ≠ jump 1 := by
  simp [islands, flat, jump]

def Peak (f : ℂ → ℂ) (s : Set ℂ) (c : ℂ) := IsMaxOn (norm ∘ f) s c
def BoundedImage (f : ℂ → ℂ) := Bornology.IsBounded (Set.range f)
def VanishesFar (f : ℂ → ℂ) := Tendsto f (cocompact ℂ) (𝓝 0)
def Entire (f : ℂ → ℂ) := Differentiable ℂ f
def Nonconstant (p : Polynomial ℂ) := 0 < p.degree
noncomputable def reciprocalPoly (p : Polynomial ℂ) (z : ℂ) := (p.eval z)⁻¹
def Rootless (p : Polynomial ℂ) := ∀ z : ℂ, p.eval z ≠ 0

theorem invEntire (p : Polynomial ℂ) (h : Rootless p) : Entire (reciprocalPoly p) :=
  p.differentiable.inv h
theorem invFar (p : Polynomial ℂ) (h : Nonconstant p) : VanishesFar (reciprocalPoly p) := by
  rw [VanishesFar, ← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_cobounded.comp (by
    simpa only [tendsto_norm_atTop_iff_cobounded]
      using p.tendsto_norm_atTop h tendsto_norm_cobounded_atTop)
theorem invAtZero (p : Polynomial ℂ) (h : Rootless p) :
    reciprocalPoly p 0 = 0 → False := inv_ne_zero (h 0)
theorem noRoots (p : Polynomial ℂ) (h : (∃ z : ℂ, p.IsRoot z) → False) : Rootless p :=
  fun z hz => h ⟨z,hz⟩

end Q

namespace Q
noncomputable def travel (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (t : ℝ) :=
  deriv (circleMap c r) t * f (circleMap c r t)
noncomputable def totalTravel (u : ℝ → ℂ) := ∫ t in (0:ℝ)..roundTrip, u t

theorem travelEq (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (h : BoundaryEq f g c r) :
    travel f c r = travel g c r := by
  ext t
  simp only [travel, h (circleMap_mem_sphere c hr t)]
end Q
namespace Q
open Complex Filter Topology Metric

def Punctured (f : ℂ → ℂ) (w : ℂ) := ∀ᶠ z in 𝓝[≠] w, DifferentiableAt ℂ f z
def FiniteNear (f : ℂ → ℂ) (w : ℂ) := ∃ v, Tendsto f (𝓝[≠] w) (𝓝 v)
def InfiniteNear (f : ℂ → ℂ) (w : ℂ) := Tendsto f (𝓝[≠] w) (Bornology.cobounded ℂ)
noncomputable def burst (z : ℂ) := exp z⁻¹

theorem meroLimits (f : ℂ → ℂ) (w : ℂ) (h : MeromorphicAt f w) :
    FiniteNear f w ∨ InfiniteNear f w := by
  rcases le_or_gt 0 (meromorphicOrderAt f w) with h' | h'
  · exact Or.inl (tendsto_nhds_of_meromorphicOrderAt_nonneg h h')
  · exact Or.inr (tendsto_cobounded_of_meromorphicOrderAt_neg h')

theorem burstRegular : Punctured burst 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (differentiableAt_id.inv (show z ≠ 0 from hz)).cexp

theorem burstNotFinite (h : FiniteNear burst 0) : False := by
  obtain ⟨v,hv⟩ := h
  have along : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  apply not_tendsto_atTop_of_tendsto_nhds (hv.comp along).norm
  simpa [burst,Function.comp_def,Complex.norm_exp] using Real.tendsto_exp_atTop

theorem burstNotInfinite (h : InfiniteNear burst 0) : False := by
  have along : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atBot (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (RCLike.tendsto_ofReal_atBot_cobounded ℂ)
  apply not_tendsto_atTop_of_tendsto_nhds Real.tendsto_exp_atBot
  have hg := tendsto_norm_atTop_iff_cobounded.mpr (Tendsto.comp h along)
  simpa [burst,Function.comp_def,Complex.norm_exp] using hg

noncomputable def invZ (z : ℂ) := z⁻¹
def NegativeOrder (f : ℂ → ℂ) := meromorphicOrderAt f 0 < 0
theorem invPole : NegativeOrder invZ := by
  change meromorphicOrderAt (id : ℂ → ℂ)⁻¹ 0 < 0
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_id]
  exact WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)

noncomputable def minusTwoI : ℤ := -2
noncomputable def minusOneI : ℤ := -1
noncomputable def powerAt (w : ℂ) (n : ℤ) (z : ℂ) := (z-w)^n
theorem modeVanishes (c w : ℂ) (r : ℝ) (n : ℤ) (h : n ≠ minusOneI) :
    contour (powerAt w n) c r = 0 := circleIntegral.integral_sub_zpow_of_ne h c w r
theorem modeResidue (c w : ℂ) (r : ℝ) (hw : Inside c w r) :
    contour (powerAt w minusOneI) c r = fullTurn := by
  have h : powerAt w minusOneI = kernel w := by ext z; simp [powerAt, kernel,minusOneI]
  rw [h,circleResidue c w r hw]

structure Expansion where
  indices : Finset Nat
  point : Nat → ℂ
  exponent : Nat → ℤ
  coefficient : Nat → ℂ

def AllInside (e : Expansion) (c : ℂ) (r : ℝ) := ∀ i ∈ e.indices, Inside c (e.point i) r
noncomputable def part (e : Expansion) (i : Nat) (z : ℂ) :=
  e.coefficient i * powerAt (e.point i) (e.exponent i) z
noncomputable def principalPart (e : Expansion) (z : ℂ) := ∑ i ∈ e.indices, part e i z
noncomputable def residueSum (e : Expansion) :=
  ∑ i ∈ e.indices, if e.exponent i = minusOneI then e.coefficient i else 0

theorem partOK {e : Expansion} {c : ℂ} {r : ℝ} (h : AllInside e c r) (i : Nat) (hi : i ∈ e.indices) :
    CircleIntegrable (part e i) c r := by
  have hw := h i hi
  have hne : e.point i ∉ sphere c |r| := by
    rw [abs_of_pos (pos_of_mem_ball hw), mem_sphere]
    exact (mem_ball.mp hw).ne
  exact (circleIntegrable_sub_zpow_iff.mpr (.inr (.inr hne))).const_fun_smul

theorem principalIntegral (e : Expansion) (c : ℂ) (r : ℝ) (h : AllInside e c r) :
    contour (principalPart e) c r = fullTurn * residueSum e := by
  unfold contour principalPart residueSum
  rw [circleIntegral.integral_fun_sum (partOK h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold part
  rw [circleIntegral.integral_const_mul]
  change e.coefficient i * contour _ _ _ = _
  by_cases hn : e.exponent i = minusOneI
  · rw [if_pos hn, hn, modeResidue c _ r (h i hi), mul_comm]
  · rw [if_neg hn, modeVanishes c _ r _ hn, mul_zero, mul_zero]

theorem splitContour (e : Expansion) (c : ℂ) (r : ℝ) (g : ℂ → ℂ) (hr : 0 ≤ r)
    (hg : OnDisk g c r) (h : AllInside e c r) :
    contour (g + principalPart e) c r = contour g c r + contour (principalPart e) c r := by
  have h₁ := ContinuousOn.circleIntegrable hr (hg.continuousOn.mono sphere_subset_closedBall)
  exact circleIntegral.integral_add h₁ (CircleIntegrable.fun_sum _ (partOK h))

end Q

namespace Q
noncomputable def twoPoles : Expansion where
  indices := {0,1}
  point i := if i = 0 then 1 else -1
  exponent _ := -1
  coefficient i := if i = 0 then 1 else -1

noncomputable def canceling (z : ℂ) := (z-1)⁻¹ - (z+1)⁻¹
theorem cancelExpansion : canceling = principalPart twoPoles := by
  ext z
  simp [principalPart, twoPoles, part, powerAt, canceling,sub_eq_add_neg]
theorem bothInside : AllInside twoPoles 0 2 := by
  simp [AllInside,twoPoles,Inside, Metric.mem_ball]
theorem cancelResidues : residueSum twoPoles = 0 := by
  simp [residueSum,twoPoles,minusOneI]
end Q

namespace Q
open Filter Topology
noncomputable def patch (a z : ℂ) := if z = 0 then a else z/z
theorem puncturedPatch (a : ℂ) : Punctured (patch a) 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz0] with w hw
  simp [patch,hw]
theorem patchOne : ContinuousAt (patch 1) 0 := by
  have he : patch 1 = fun _ => 1 := by
    ext z
    by_cases hz : z = 0 <;> simp [patch,hz]
  rw [he]
  exact continuousAt_const
theorem patchZero (h : ContinuousAt (patch 0) 0) : False := by
  have he : patch 0 =ᶠ[𝓝[≠] (0:ℂ)] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [patch,show z ≠ 0 from hz]
  have q := tendsto_nhds_unique (h.continuousWithinAt (s := {(0:ℂ)}ᶜ)).tendsto
      (tendsto_const_nhds.congr' he.symm)
  simp [patch] at q
end Q
namespace Q
open Filter Topology Metric Complex MeromorphicOn

def RegularRim (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ∀ z ∈ sphere c r, AnalyticAt ℂ f z ∧ f z ≠ 0
def MeroDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := MeromorphicOn f (closedBall c r)
def AnalyticDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := AnalyticOnNhd ℂ f (closedBall c r)
noncomputable def active (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ((divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)).toFinset
noncomputable def indexSum (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℤ :=
  ∑ z ∈ active f c r, divisor f (closedBall c r) z
noncomputable def indexIntegral (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := contour (logDeriv f) c r
noncomputable def weight (n : ℤ) : ℂ := fullTurn * n

private theorem activeInterior {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : MeroDisk f c r)
    (hb : RegularRim f c r) {z : ℂ} (hz : z ∈ active f c r) : z ∈ ball c r := by
  let D := divisor f (closedBall c r)
  have hs : z ∈ D.support := by simpa [active,D] using hz
  have hu := D.supportWithinDomain hs
  refine (mem_closedBall.mp hu).lt_of_ne ?_
  intro h
  obtain ⟨ha,hn⟩ := hb z (mem_sphere.mpr h)
  exact hs (by simp [D,hf.divisor_apply hu,ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn])

private theorem logProduct {s : Finset ℂ} {d : ℂ → ℤ} {z : ℂ} (hne : ∀ w ∈ s, z ≠ w)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    logDeriv ((∏ w ∈ s, (· - w) ^ d w) • g) z =
      (∑ w ∈ s, (d w : ℂ) * (z-w)⁻¹) + logDeriv g z := by
  let v : ℂ → ℂ → ℂ := fun w x => (x-w) ^ d w
  have nz : ∀ w ∈ s, v w z ≠ 0 := fun w hw => zpow_ne_zero _ (sub_ne_zero.mpr (hne w hw))
  have hd : ∀ w ∈ s, DifferentiableAt ℂ (v w) z :=
    fun w hw => (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hne w hw)))
  have he : (∏ w ∈ s, (· - w) ^ d w) • g = fun x => (∏ w ∈ s, v w x) * g x := by
    ext x
    simp [v,Finset.prod_apply]
  rw [he,logDeriv_mul z (Finset.prod_ne_zero_iff.mpr nz) hn
    (DifferentiableAt.fun_finsetProd hd) hg.differentiableAt,logDeriv_prod nz hd]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  refine (logDeriv_fun_zpow (f := fun x : ℂ => x - w) (differentiableAt_id.sub_const w) (d w)).trans ?_
  simp [logDeriv_apply]

private theorem extractRim {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : MeroDisk f c r) (hb : RegularRim f c r) :
    ∃ g : ℂ → ℂ, OnDisk g c r ∧ ∀ z ∈ sphere c r, logDeriv f z =
      (∑ w ∈ active f c r, ((divisor f (closedBall c r) w : ℤ) : ℂ) * (z-w)⁻¹) + g z := by
  let U := closedBall c r
  let D := divisor f U
  have hU : Preperfect U := by
    unfold U
    rw [← closure_ball c hr.ne']
    exact isOpen_ball.preperfect.perfect_closure.acc
  have ha := circleMap_mem_sphere c hr.le 0
  obtain ⟨hd,hn⟩ := hb _ ha
  have ht : ∀ z : U, meromorphicOrderAt f z ≠ ⊤ := fun z =>
    hf.meromorphicOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
      (sphere_subset_closedBall ha) z.property (by rw [hd.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn]; simp)
  obtain ⟨g,hg,hgn,he⟩ := hf.extract_zeros_poles ht (D.finiteSupport (isCompact_closedBall c r))
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := active f c r)
    (by simp [Function.FactorizedRational.mulSupport,active])] at he
  refine ⟨logDeriv g, ?_, ?_⟩
  · intro z hz
    exact ((hg z hz).deriv.div (hg z hz) (hgn ⟨z,hz⟩)).differentiableAt.differentiableWithinAt
  intro z hz
  have hu := sphere_subset_closedBall hz
  have hne : ∀ w ∈ active f c r, z ≠ w := by
    rintro _ hw rfl
    exact (mem_ball.mp (activeInterior hf hb hw)).ne (mem_sphere.mp hz)
  have hv : DifferentiableAt ℂ ((∏ w ∈ active f c r, (· - w) ^ D w) • g) z := by
    apply DifferentiableAt.smul _ (hg z hu).differentiableAt
    exact DifferentiableAt.finsetProd fun w hw =>
      (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hne w hw)))
  have hmf := (hb z hz).1
  have hEq : f =ᶠ[𝓝 z] ((∏ w ∈ active f c r, (· - w) ^ D w) • g) := by
    apply (hmf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hv.continuousAt).mp
    have hmg : MeromorphicAt ((∏ w ∈ active f c r, (· - w) ^ D w) • g) z := by
      apply MeromorphicAt.smul _ (hg z hu).meromorphicAt
      fun_prop
    exact hmf.meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hmg hu hU he
  rw [← logProduct (d := D) hne g (hg z hu) (hgn ⟨z,hu⟩)]
  simp only [logDeriv_apply, hEq.deriv_eq,hEq.eq_of_nhds]
end Q

namespace Q
open Filter Metric Complex MeromorphicOn

theorem argumentPrinciple (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : MeroDisk f c r) (hb : RegularRim f c r) :
    indexIntegral f c r = weight (indexSum f c r) := by
  obtain ⟨g,hg,he⟩ := extractRim hr hf hb
  let d := divisor f (closedBall c r)
  let v := fun w z : ℂ => (d w : ℂ) * (z-w)⁻¹
  have hi : ∀ w ∈ active f c r, CircleIntegrable (v w) c r := by
    intro w hw
    have hne : w ∉ sphere c |r| := by
      rw [abs_of_pos hr,mem_sphere]
      exact (mem_ball.mp (activeInterior hf hb hw)).ne
    exact (circleIntegrable_sub_inv_iff.mpr (.inr hne)).const_fun_smul
  have hgi := ContinuousOn.circleIntegrable hr.le (hg.continuousOn.mono sphere_subset_closedBall)
  have hzero : (∮ z in C(c,r), g z) = 0 := circleZero c r g hr.le hg
  unfold indexIntegral contour
  rw [circleIntegral.integral_congr (g := fun z => (∑ w ∈ active f c r, v w z) + g z) hr.le he,
    circleIntegral.integral_add (CircleIntegrable.fun_sum _ hi) hgi,hzero,add_zero,
    circleIntegral.integral_fun_sum hi,weight,indexSum,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  unfold v
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball
    (activeInterior hf hb hw),mul_comm]
  rfl

def SmallChange (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖

theorem changeRim (f g : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hf : AnalyticDisk f c r) (hg : AnalyticDisk g c r) (hs : SmallChange f g c r) :
    RegularRim f c r ∧ RegularRim g c r := by
  constructor
  · intro z hz
    exact ⟨hf z (sphere_subset_closedBall hz), norm_pos_iff.mp ((norm_nonneg _).trans_lt (hs z hz))⟩
  · intro z hz
    refine ⟨hg z (sphere_subset_closedBall hz), fun h => ?_⟩
    simpa [h] using hs z hz

theorem changeIntegral (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : RegularRim f c r) (hg : RegularRim g c r) (hs : SmallChange f g c r) :
    indexIntegral f c r = indexIntegral g c r := by
  have integrable {h : ℂ → ℂ} (hh : RegularRim h c r) : CircleIntegrable (logDeriv h) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    obtain ⟨ha,hn⟩ := hh z hz
    exact (ha.deriv.div ha hn).continuousAt.continuousWithinAt
  unfold indexIntegral contour
  symm
  rw [← sub_eq_zero, ← circleIntegral.integral_sub (integrable hg) (integrable hf)]
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => log (g z / f z)) hr.le
  intro z hz
  obtain ⟨df,nf⟩ := hf z hz
  obtain ⟨dg,ng⟩ := hg z hz
  have hsmall : ‖g z / f z - 1‖ < 1 := by
    rw [div_sub_one nf,norm_div,div_lt_one (norm_pos_iff.mpr nf)]
    exact hs z hz
  have hslit : g z / f z ∈ slitPlane := by
    have hle := (abs_re_le_norm (g z / f z - 1)).trans_lt hsmall
    rw [sub_re,one_re] at hle
    exact mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hle).1]))
  rw [← logDeriv_div z ng nf dg.differentiableAt df.differentiableAt]
  exact (((dg.differentiableAt.fun_div df.differentiableAt nf).hasDerivAt).clog hslit).hasDerivWithinAt

theorem weightInjective (n m : ℤ) (h : weight n = weight m) : n = m := by
  exact_mod_cast (mul_left_cancel₀ turnNonzero h : (n : ℂ) = m)
end Q
namespace Q
open Filter Metric Complex Topology

def Accumulate (f g : ℂ → ℂ) (z : ℂ) := ∃ᶠ w in 𝓝[≠] z, f w = g w
theorem agreeNear (f g : ℂ → ℂ) (z : ℂ) (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z)
    (h : Accumulate f g z) : SameNear f g z := (a.frequently_eq_iff_eventually_eq b).mp h

noncomputable def cube (z : ℂ) := z^3
noncomputable def halfC : ℂ := 1/2
noncomputable def shifted (a z : ℂ) := cube z + a
theorem cubeAnalytic : AnalyticDisk cube 0 1 := by
  intro z _
  unfold cube
  fun_prop
theorem shiftAnalytic (a : ℂ) : AnalyticDisk (shifted a) 0 1 := by
  intro z hz
  exact (cubeAnalytic z hz).add analyticAt_const
theorem cubeRim : RegularRim cube 0 1 := by
  intro z hz
  refine ⟨cubeAnalytic z (sphere_subset_closedBall hz),pow_ne_zero _ ?_⟩
  have he : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  exact norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)

theorem shiftSmall : SmallChange cube (shifted halfC) 0 1 := by
  intro z hz
  have he : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  norm_num [shifted, cube, halfC, norm_pow, he, norm_div]
theorem shiftOnRim : shifted 1 (-1) = 0 := by norm_num [shifted,cube]
theorem shiftFails (h : SmallChange cube (shifted 1) 0 1) : False :=
  (changeRim _ _ _ _ cubeAnalytic (shiftAnalytic _) h).2 (-1)
    (by simp) |>.2 <| shiftOnRim

theorem cubeLogDeriv : logDeriv cube = fun z => (3:ℂ) * kernel 0 z := by
  ext z
  change logDeriv (· ^ (3:ℕ)) z = 3 * kernel 0 z
  rw [logDeriv_pow z 3]
  norm_num [kernel,div_eq_mul_inv]
theorem cubeIntegral : indexIntegral cube 0 1 = 3 * contour (kernel 0) 0 1 := by
  unfold indexIntegral contour
  rw [cubeLogDeriv, circleIntegral.integral_const_mul]
end Q

namespace Q
noncomputable section
open ArithmeticFunction Complex Filter Set
open scoped Topology

def mu (n : ℕ) : ℤ := moebius n
def mangoldt (n : ℕ) : ℝ := vonMangoldt n
def divisorOne : ArithmeticFunction ℝ := ↑ArithmeticFunction.zeta
def mobiusReal : ArithmeticFunction ℝ := ↑moebius
def deltaDiv : ArithmeticFunction ℝ := 1

theorem muTwo : mu 2 = -1 := moebius_apply_prime Nat.prime_two
theorem muFour : mu 4 = 0 := by
  simpa [mu] using moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
theorem muSquare : mu 2 * mu 2 = 1 := by rw [muTwo]; norm_num
theorem primePowerWeight (n k : ℕ) (hk : k ≠ 0) :
    mangoldt (n ^ k) = mangoldt n := vonMangoldt_apply_pow hk
theorem primeWeight (p : ℕ) (hp : p.Prime) : mangoldt p = Real.log p :=
  vonMangoldt_apply_prime hp

def unitSeq : ℕ → ℂ := 1
def muSeq (n : ℕ) : ℂ := mu n
def termWeight (n : ℕ) (s : ℂ) := (n : ℂ) ^ s
def dirTerm (f : ℕ → ℂ) (s : ℂ) (n : ℕ) := LSeries.term f s n

theorem unitTerm (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    dirTerm unitSeq s n = 1 / termWeight n s :=
  LSeries.term_of_ne_zero hn _ _
theorem lprod (s : ℂ) (f g : ℕ → ℂ) (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeries (LSeries.convolution f g) s = LSeries f s * LSeries g s :=
  LSeries_convolution' hf hg

def primeRecip (n : ℕ) := if n.Prime then (1 : ℝ) / n else 0
def primeBlock (k : ℕ) :=
  (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
def blockSum (k : ℕ) := ∑ p ∈ primeBlock k, primeRecip p

theorem bigBlock (k : ℕ) : 1 / 2 ≤ blockSum k := by
  unfold blockSum
  refine (one_half_le_sum_primes_ge_one_div k).trans_eq (Finset.sum_congr rfl ?_)
  intro p hp
  exact (if_pos (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)).symm

theorem smallBlock (h : Summable primeRecip) : ∃ k, blockSum k < 1 / 2 := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp h (Iio (1 / 2))
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨s.sup _root_.id + 1, hs _ ?_⟩
  refine Finset.disjoint_left.mpr fun p hp hps => ?_
  obtain ⟨hp', hlt⟩ := Finset.mem_sdiff.mp hp
  have hle : p ≤ s.sup _root_.id := Finset.le_sup (f := _root_.id) hps
  exact hlt (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle, Nat.prime_of_mem_primesBelow hp'⟩)

def absNat (f : ℕ → ℂ) := Summable (fun n => ‖f n‖)
def multNat (f : ℕ → ℂ) := ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n
def primeFactorsOf (f : ℕ → ℂ) (p : Nat.Primes) := ∑' e : ℕ, f ((p : ℕ) ^ e)
def totalNat (f : ℕ → ℂ) := ∑' n, f n
def zWeights (s : ℂ) (n : ℕ) := (n : ℂ) ^ (-s)
def geometricFactors (s : ℂ) (p : Nat.Primes) := (1 - (p : ℂ) ^ (-s))⁻¹

theorem generalProduct (f : ℕ → ℂ) (normal : f 0 = 0 ∧ f 1 = 1)
    (hm : multNat f) (ha : absNat f) :
    HasProd (primeFactorsOf f) (totalNat f) :=
  EulerProduct.eulerProduct_hasProd normal.2 hm ha normal.1
theorem weightNormal (s : ℂ) (hs : 1 < s.re) :
    zWeights s 0 = 0 ∧ zWeights s 1 = 1 :=
  ⟨map_zero (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)),
    map_one (riemannZetaSummandHom (ne_zero_of_one_lt_re hs))⟩
theorem weightMult (s : ℂ) (hs : 1 < s.re) : multNat (zWeights s) :=
  fun {_ _} _ => map_mul (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)) _ _
theorem weightAbs (s : ℂ) (hs : 1 < s.re) : absNat (zWeights s) :=
  summable_riemannZetaSummand hs
theorem weightGeom (s : ℂ) (hs : 1 < s.re) (ha : absNat (zWeights s)) :
    geometricFactors s = primeFactorsOf (zWeights s) := by
  funext p
  exact EulerProduct.one_sub_inv_eq_geometric_of_summable_norm
    (f := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)) p.prop ha
theorem weightTotal (s : ℂ) (hs : 1 < s.re) : totalNat (zWeights s) = riemannZeta s :=
  tsum_riemannZetaSummand hs
end
end Q

namespace Q
noncomputable section
open RiemannHypothesisProject RiemannHypothesisProject.ComplexCompactExhaustion

def zeroWindow := canonicalExactPositiveOrdinateZetaZeroWindow.window
def windowRoot (s : ZetaZeroSubtype) := (s : ℂ)
def zeroCount := canonicalPositiveOrdinateZetaZeroMultiplicityCount
def distinctCount := canonicalPositiveOrdinateZetaZeroCount
def rightWindow (a t : ℝ) := (zeroWindow t).filter (fun r => a < (windowRoot r).re)
def rightCount (a t : ℝ) := ((rightWindow a t).card : ℝ)
def countScale (t : ℝ) := (t + 1) * (Real.log (t + 1) + 1)
def locationBound (t a : ℝ) := ∀ r ∈ zeroWindow t, (windowRoot r).re ≤ a

theorem rightSubset (a t : ℝ) : rightCount a t ≤ distinctCount t := by
  rw [rightCount,rightWindow,distinctCount,canonicalExactPositiveOrdinateZetaZeroWindow.heightCount_eq_card]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
theorem countMajorant : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → zeroCount t ≤ c * countScale t := by
  obtain ⟨c,hc,hb⟩ := exists_unconditional_canonicalMultiplicityCount_mulLog_bound
  exact ⟨c,hc,fun t ht => by simpa [countScale,zeroCount,mul_assoc] using hb t ht⟩
theorem windowMax (t : ℝ) (h : ∀ s : ℂ, riemannZeta s = 0 → s.re < 1) :
    ∃ a : ℝ, a < 1 ∧ locationBound t a := by
  by_cases hn : (zeroWindow t).Nonempty
  · obtain ⟨r,_,hr⟩ := Finset.exists_max_image (zeroWindow t) (fun p => (windowRoot p).re) hn
    exact ⟨_,h (windowRoot r) (mem_riemannZetaZeros.mp r.property),hr⟩
  · exact ⟨0,zero_lt_one,fun r h => (hn ⟨r,h⟩).elim⟩

theorem emptyEdge (a t : ℝ) (h : locationBound t a) : rightCount a t = 0 := by
  have he : rightWindow a t = ∅ := by
    ext r
    simp only [rightWindow, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun hr => (not_lt_of_ge (h r hr.1)) hr.2
  simp [rightCount,he]

def normPower (x : ℝ) (s : ℂ) := ‖(x : ℂ) ^ s‖
def realPower (x a : ℝ) := x ^ a
theorem sizeOfPower (x : ℝ) (s : ℂ) (hx : 0 < x) :
    normPower x s = realPower x s.re := Complex.norm_cpow_eq_rpow_re_of_pos hx _
theorem onLineSize (x : ℝ) : realPower x (1 / 2) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm
end
end Q

namespace Q
def negEven (n : ℕ) : ℂ := -2 * (n + 1)
theorem excludeRight (s : ℂ) (h : 1 ≤ s.re) : riemannZeta s = 0 → False :=
  riemannZeta_ne_zero_of_one_le_re h
end Q

namespace Q
noncomputable section
open RiemannHypothesisProject RiemannHypothesisProject.Hardy Filter

def signedZ (t : ℝ) := |∫ u in t..2*t, hardyFunctionReal u|
def absZ (t : ℝ) := ∫ u in t..2*t, |hardyFunctionReal u|
def lowerZ := ∃ b : ℝ, 2 ≤ b ∧ ∀ t : ℝ, b ≤ t → t / 2 ≤ absZ t
def upperZ (p : ℝ) := ∃ c b : ℝ, 0 < c ∧ 2 ≤ b ∧ ∀ t : ℝ, b ≤ t → signedZ t ≤ c * t ^ p
def finiteHardy := positiveHardyZeroHeights.Finite
def lineZeros := {s : ℂ | IsNontrivialZetaZero s ∧ IsCriticalLine s}
def hardyImage := criticalLinePoint '' positiveHardyZeroHeights

def threeQuarters : ℝ := 3/4
theorem upperLinear : upperZ 1 := by
  obtain ⟨c,b,hc,hb,hu⟩ := exists_hardyUpperIntegralBound
  refine ⟨c,b,hc,hb,fun t ht => (hu t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hc.le

theorem hardyGap (b p : ℝ) (hp' : p < 1) (h : lowerZ) (k : upperZ p) :
    ∃ t : ℝ, b ≤ t ∧ signedZ t < absZ t := by
  obtain ⟨b₁, _, hl⟩ := h
  obtain ⟨c, b₂, _, _, hu⟩ := k
  have grow := tendsto_rpow_atTop (sub_pos.mpr hp')
  obtain ⟨t, ht, h₁, h₂, hp, hs⟩ := ((eventually_ge_atTop b).and
    ((eventually_ge_atTop b₁).and ((eventually_ge_atTop b₂).and
    ((eventually_gt_atTop 0).and (grow.eventually (eventually_gt_atTop (2*c))))))).exists
  refine ⟨t,ht,lt_of_le_of_lt (hu t h₂) (lt_of_lt_of_le ?_ (hl t h₁))⟩
  have e : t ^ (1-p) * t ^ p = t := by
    rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have g := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hp p)
  linarith

theorem hardyToImage (h : finiteHardy → False) : hardyImage.Infinite :=
  (show positiveHardyZeroHeights.Infinite from h).image criticalLinePoint_injective.injOn

theorem hardySubset : hardyImage ⊆ lineZeros := by
  rintro _ ⟨_,h,rfl⟩
  exact criticalLinePoint_mem_nontrivial_criticalLine_zero_set h
end
end Q

namespace Q
open Complex MeasureTheory
open scoped ComplexConjugate

abbrev Wave := C(UnitAddCircle, ℂ)
noncomputable def tone (n : ℤ) : Wave := fourier n
noncomputable def sample (f : Wave) (x : ℝ) := f (x : UnitAddCircle)
noncomputable def overlap (u v : Wave) := ∫ x, conj (u x) * v x ∂AddCircle.haarAddCircle
noncomputable def coefficient (f : Wave) : ℤ → ℂ := fourierCoeff f
noncomputable def beatHalf : ℝ := 1/2
noncomputable def beatQuarter : ℝ := 1/4

theorem samplePeriodic (f : Wave) (x : ℝ) : sample f (x+1) = sample f x := by
  rw [sample,AddCircle.coe_add_period]
  rfl
theorem zeroTone (x : ℝ) : sample (tone 0) x = 1 := fourier_zero
theorem doubleSample (x : ℝ) : sample (tone 2) x = exp (2 * Real.pi * I * 2 * x) := by
  simp [sample,tone]
theorem doubleAtHalf : sample (tone 2) beatHalf = 1 := by
  rw [doubleSample, beatHalf,ofReal_div,ofReal_one,ofReal_ofNat]
  convert exp_two_pi_mul_I using 2
  ring
theorem doubleAtQuarter : sample (tone 2) beatQuarter = -1 := by
  rw [doubleSample, beatQuarter,ofReal_div,ofReal_one,ofReal_ofNat]
  convert exp_pi_mul_I using 2
  ring

theorem overlapCoeff (k : ℤ) (f : Wave) : overlap (tone k) f = coefficient f k := by
  simp [coefficient,overlap,tone,fourierCoeff]
theorem sameTone (k : ℤ) : overlap (tone k) (tone k) = 1 := by
  rw [overlapCoeff, coefficient,tone,fourierCoeff_fourier,Pi.single_eq_same]
theorem crossTone (k m : ℤ) (h : k ≠ m) : overlap (tone k) (tone m) = 0 := by
  rw [overlapCoeff, coefficient,tone,fourierCoeff_fourier,Pi.single_eq_of_ne h]

noncomputable def mix (a b : ℂ) : Wave := a • tone 1 + b • tone 2
theorem mixCoeff (a b : ℂ) (n : ℤ) :
    coefficient (mix a b) n = a * coefficient (tone 1) n + b * coefficient (tone 2) n := by
  have hi (f : Wave) : Integrable f AddCircle.haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := congrFun (fourierCoeff.add (hi (a • tone 1)) (hi (b • tone 2))) n
  exact h.trans (congrArg₂ (· + ·) (fourierCoeff.const_mul _ _ _) (fourierCoeff.const_mul _ _ _))

noncomputable def spectralEnergy (v : ℤ → ℂ) := ∑' n, ‖v n‖^2
noncomputable def waveEnergy (f : Wave) := ∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle
theorem parseval (f : Wave) : spectralEnergy (coefficient f) = waveEnergy f := by
  have h := tsum_sq_fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f] with t ht
  simp [ht]

noncomputable def atSignal (v : ℤ → ℂ) (t : ℝ) (n : ℤ) := v n * sample (tone n) t
theorem pointwiseSeries (f : Wave) (t : ℝ) (h : Summable (coefficient f)) :
    HasSum (atSignal (coefficient f) t) (sample f t) :=
  has_pointwise_sum_fourier_series_of_summable (f := f) h _
end Q

namespace Q
open Complex MeasureTheory

theorem oneSpike (n : ℤ) : spectralEnergy (coefficient (tone n)) = 1 := by
  unfold spectralEnergy coefficient tone
  rw [fourierCoeff_fourier,tsum_eq_single n]
  · simp
  · intro m hm
    simp [Pi.single_eq_of_ne hm]
theorem doubleZero : sample (tone 2) 0 = 1 := by simp [doubleSample]

open scoped Real
noncomputable def reciprocalSquares (n : ℕ) := 1 / (((n : ℝ)+1)^2)
noncomputable def cosineSeries (x : ℝ) (n : ℕ) :=
  reciprocalSquares n * Real.cos (2 * π * ((n : ℝ)+1) * x)
noncomputable def bernoulliTwo (x : ℝ) :=
  (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x

theorem cosineSum (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (cosineSeries x) (π^2 * bernoulliTwo x) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero h)
  norm_num [Nat.factorial] at hs
  convert! hs using 1
  · ext n; simp [cosineSeries,reciprocalSquares]
  simp [bernoulliTwo]
  exact Or.inl (by ring)
theorem bernoulliAtZero : bernoulliTwo 0 = 1/6 := by
  rw [bernoulliTwo, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero,
    eq_ratCast, bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),bernoulli'_two]
  norm_num
theorem atPhaseZero : cosineSeries 0 = reciprocalSquares := by
  ext n
  simp [cosineSeries]
end Q

namespace Q
open scoped Real
theorem bernoulliAtOne : bernoulliTwo 1 = 1/6 := by
  rw [bernoulliTwo, Polynomial.eval_one_map, Polynomial.bernoulli_eval_one,eq_ratCast,bernoulli'_two]
  norm_num
theorem atPhaseOne : cosineSeries 1 = reciprocalSquares := by
  ext n
  have h : Real.cos (2*π*((n:ℝ)+1)) = 1 := by
    rw [mul_comm,← Nat.cast_add_one,Real.cos_nat_mul_two_pi]
  simp [cosineSeries,h]
theorem halfReverses (h : cosineSeries beatHalf = reciprocalSquares) : False := by
  have hv := congrFun h 0
  have hh : 2*π*beatHalf = π := by unfold beatHalf; ring
  norm_num [cosineSeries,reciprocalSquares,hh] at hv
end Q

namespace Q
theorem baselZero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧ cosineSeries 0 = reciprocalSquares ∧
    bernoulliTwo 0 = 1/6 := ⟨by simp,atPhaseZero,bernoulliAtZero⟩
theorem baselOne : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧ cosineSeries 1 = reciprocalSquares ∧
    bernoulliTwo 1 = 1/6 := ⟨by simp,atPhaseOne,bernoulliAtOne⟩
end Q

namespace Q
open MeasureTheory FourierTransform Convolution ContinuousLinearMap
open scoped Real

noncomputable def transform (f : ℝ → ℂ) := 𝓕 f
noncomputable def inverseF (f : ℝ → ℂ) := 𝓕⁻ f
noncomputable def convolution (f g : ℝ → ℂ) := f ⋆[mul ℂ ℂ] g
theorem recover (f : ℝ → ℂ) (hc : Continuous f) (hf : Integrable f) (ht : Integrable (transform f)) :
    inverseF (transform f) = f := hc.fourierInv_fourier_eq hf ht
theorem convolved (f g : ℝ → ℂ) (t : ℝ) (hf : Integrable f) (hg : Integrable g)
    : transform (convolution f g) t = transform f t * transform g t :=
  Real.fourier_mul_convolution_eq hf hg t
theorem average (f : ℝ → ℂ) : transform f 0 = ∫ x, f x := by
  simp [transform,Real.fourier_eq]

noncomputable def gaussian (b : ℂ) (x : ℝ) := Complex.exp (-π * b * x^2)
noncomputable def inverseWidth (b : ℂ) := b⁻¹
noncomputable def scaleGauss (b : ℂ) := 1 / b^(1/2:ℂ)
noncomputable def amplitude (a : ℂ) (f : ℝ → ℂ) (x : ℝ) := a * f x
theorem gaussianFT (b : ℂ) (h : 0 < b.re) :
    transform (gaussian b) = amplitude (scaleGauss b) (gaussian (inverseWidth b)) := by
  unfold transform gaussian
  rw [fourier_gaussian_pi h]
  unfold amplitude
  simp [scaleGauss,inverseWidth,div_eq_mul_inv]

def Decays (f : ℝ → ℂ) := f =O[Filter.cocompact ℝ] (fun x => |x|^(-2:ℝ))
noncomputable def lattice (f : ℝ → ℂ) := ∑' n : ℤ, f n
noncomputable def periodicSum (f : ℝ → ℂ) (x : ℝ) := ∑' n : ℤ, f (x+n)
noncomputable def samplesFT (f : ℝ → ℂ) (n : ℤ) := transform f n
theorem gaussianDecay (b : ℂ) (h : 0 < b.re) : Decays (gaussian b) := by
  have hp : (-↑π * b : ℂ).re < 0 := by
    rw [neg_mul, Complex.neg_re,neg_lt_zero,Complex.re_ofReal_mul]
    exact mul_pos Real.pi_pos h
  unfold Decays gaussian
  simpa only [zero_mul,add_zero] using (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hp 0 (-2)).isBigO
theorem dualDecay (b : ℂ) (h : 0 < b.re) : Decays (transform (gaussian b)) := by
  rw [gaussianFT b h]
  have hp : 0 < (inverseWidth b).re := by
    rw [inverseWidth, Complex.inv_re]
    exact div_pos h (Complex.normSq_pos.mpr fun e => by simp [e] at h)
  exact Asymptotics.IsBigO.const_mul_left (gaussianDecay _ hp) _
end Q

namespace Q
open MeasureTheory Complex
noncomputable def lineIntegral (f : ℝ → ℂ) := ∫ x, f x
noncomputable def rebuild (v : ℤ → ℂ) (x : ℝ) := ∑' n, atSignal v x n
noncomputable def thetaLine (t : ℂ) := lattice (gaussian t)
theorem zeroRebuild (f : ℝ → ℂ) : rebuild (samplesFT f) 0 = lattice (transform f) := by
  simp [rebuild, samplesFT, atSignal, sample, tone, lattice]
theorem scaleLattice (a : ℂ) (f : ℝ → ℂ) : lattice (amplitude a f) = a * lattice f := tsum_mul_left
theorem thetaVertical (b : ℂ) : thetaLine b = jacobiTheta (I * b) := by
  unfold thetaLine lattice gaussian jacobiTheta
  apply tsum_congr
  intro n
  rw [ofReal_intCast]
  congr 1
  ring_nf
  rw [I_sq]
  ring

noncomputable def expMinus (t : ℝ) : ℂ := Real.exp (-t)
noncomputable def scaled (f : ℝ → ℂ) (a t : ℝ) := f (a * t)
noncomputable def mellinFactor (a : ℝ) (s : ℂ) := (a : ℂ)^(-s)
theorem mellinScale (f : ℝ → ℂ) (a : ℝ) (s : ℂ) (ha : 0 < a) :
    mellin (scaled f a) s = mellinFactor a s * mellin f s := mellin_comp_mul_left f s ha
theorem expMellin (s : ℂ) : mellin expMinus s = GammaIntegral s :=
  congrFun GammaIntegral_eq_mellin.symm s
end Q

namespace Q
open Filter MeasureTheory ContinuousMap TopologicalSpace Asymptotics
open scoped FourierTransform

theorem periodicWave (f : ℝ → ℂ) (hc : Continuous f) (hf : Decays f) :
    ∃ F : Wave, periodicSum f 0 = sample F 0 ∧ coefficient F = samplesFT f := by
  let u : C(ℝ, ℂ) := ⟨f,hc⟩
  have h : ∀ K : Compacts ℝ, Summable fun n : ℤ => ‖(u.comp (ContinuousMap.addRight n)).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_norm_restrict_cocompact u (by norm_num : (0:ℝ) < 2) hf K).comp_tendsto
        Int.tendsto_coe_cofinite)
  let v : Wave := ⟨(u.periodic_tsum_comp_add_zsmul 1).lift, continuous_coinduced_dom.mpr (map_continuous _)⟩
  refine ⟨v,?_,funext (Real.fourierCoeff_tsum_comp_add h)⟩
  simpa only [v, u, sample, periodicSum, coe_mk, Function.Periodic.lift_coe, zsmul_one,
    comp_apply, coe_addRight, zero_add] using (hasSum_apply (summable_of_locally_summable_norm h).hasSum 0).tsum_eq

theorem dualSummable (f : ℝ → ℂ) (ht : Decays (transform f)) : Summable (samplesFT f) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) (ht.comp_tendsto Int.tendsto_coe_cofinite)
end Q

namespace Q
open MeasureTheory
noncomputable def waveMean (F : Wave) := ∫ x, F x ∂AddCircle.haarAddCircle
theorem meanZeroCoeff (F : Wave) : waveMean F = coefficient F 0 := by
  simp [waveMean,coefficient,fourierCoeff]
theorem sumZero (f : ℝ → ℂ) : periodicSum f 0 = lattice f := by
  simp [periodicSum,lattice]
theorem originFreq (f : ℝ → ℂ) (F : Wave) (e : coefficient F = samplesFT f) :
    coefficient F 0 = transform f 0 := by
  rw [e,samplesFT,Int.cast_zero]
end Q

namespace Q
noncomputable def zeroC : ℂ := 0
theorem gammaNext (s : ℂ) (h : 0 < s.re) : Complex.Gamma (s+1) = s * Complex.Gamma s :=
  Complex.Gamma_add_one s (fun he => by simp [he] at h)
theorem betaCancel (s : ℂ) (h : Complex.Gamma s ≠ 0)
    (he : Complex.Gamma s = s * Complex.Gamma s * Complex.betaIntegral s 1) :
    s * Complex.betaIntegral s 1 = 1 := by
  apply mul_left_cancel₀ h
  linear_combination -he
end Q

namespace Q
noncomputable section
open RiemannHypothesisProject RiemannHypothesisProject.ComplexCompactExhaustion Filter
open scoped Topology

def gwRoots (p : Polynomial ℝ) :=
  guinandWeilPiMultiplicityPolynomialGaussianLiteratureZeroSide (guinandWeilPiEvenPolynomial p)
def gwPrimes (p : Polynomial ℝ) :=
  guinandWeilLiteraturePrimeSide (guinandWeilPiEvenPolynomialGaussianSchwartz p)
def gwPoles (p : Polynomial ℝ) :=
  guinandWeilPiPolynomialGaussianLiteraturePoleSide (guinandWeilPiEvenPolynomial p)
def gwGamma (p : Polynomial ℝ) :=
  guinandWeilLiteratureGammaSide (guinandWeilPiEvenPolynomialGaussianSchwartz p)
def gwLimit (p : Polynomial ℝ) (a : ℝ) := Tendsto
  (guinandWeilPiMultiplicityPolynomialGaussianLiteratureTruncatedZeroSide
    (guinandWeilPiEvenPolynomial p) closedBallZero) atTop (𝓝 a)
theorem gwExhaust (p : Polynomial ℝ) : gwLimit p (gwRoots p) :=
  tendsto_guinandWeilPiMultiplicityPolynomialGaussianLiteratureTruncatedZeroSide _ _
theorem gwIdentity (p : Polynomial ℝ) : gwRoots p = gwPrimes p + gwPoles p + gwGamma p :=
  guinandWeilPiEvenPolynomialGaussianLiteratureFormula p
theorem gwUnique (p : Polynomial ℝ) (a b : ℝ) (ha : gwLimit p a) (hb : gwLimit p b) :
    a = b := tendsto_nhds_unique ha hb
theorem extraZero (a b : ℝ) (h : a + b = a) : b = 0 := by linarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Module.End ℂ E)
def symmetricOp := u.IsSymmetric
def eigen (z : ℂ) := u.HasEigenvalue z
def shift (z : ℂ) := 1 / 2 + z * Complex.I
theorem realEigen (z : ℂ) (hs : symmetricOp u) (he : eigen u z) :
    ∃ t : ℝ, (t : ℂ) = z := symmetric_eigenvalue_has_real_height hs he
theorem shiftedReal (t : ℝ) : (shift (t : ℂ)).re = 1/2 := by simp [shift]
end

section
variable (K : Type) [Field K] [NumberField K]
def fieldZeta := NumberField.dedekindZeta K
def fieldResidue := NumberField.dedekindZeta_residue K
def residueLimit (f : ℂ → ℂ) (a : ℝ) :=
  Tendsto (fun s : ℝ => ((s : ℂ)-1) * f s) (𝓝[>] 1) (𝓝 (a : ℂ))
theorem fieldLimit : residueLimit (fieldZeta K) (fieldResidue K) :=
  NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
theorem uniqueResidue (f : ℂ → ℂ) (a b : ℝ)
    (ha : residueLimit f a) (hb : residueLimit f b) : a = b :=
  Complex.ofReal_injective (tendsto_nhds_unique ha hb)
end

abbrev Sample := Fin 3 → ℂ
def onSample (a : Sample) := ∀ j, (a j).re = 1/2
def refSample (j : Fin 3) := shift ((j.val:ℂ)^2)
def displaced (j : Fin 3) := refSample j + 1/6
def heights (a : Sample) (j : Fin 3) := (a j).im
def pairStatistic (f : Fin 3 → ℝ) (g : ℝ → ℝ) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, g (f i - f j)
theorem sameHeights : heights displaced = heights refSample := by
  funext j
  simp [heights,displaced]
theorem referenceOn : onSample refSample := by
  intro j
  simp [refSample,shift,pow_two]
theorem displacedOff : onSample displaced → False := by
  intro h
  have he := h 0
  norm_num [displaced,refSample,shift] at he
end
end Q

namespace Q

def NoSmall (n : Nat) := ∀ m : Nat, 2 ≤ m → m ≤ n.sqrt → ¬ m ∣ n

theorem bigFactors (n a b : Nat) (ha : Nat.sqrt n < a) (hb : Nat.sqrt n < b) :
    n < a * b :=
  lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_le_mul ha hb)

end Q

namespace Q

def AllPrime (l : List Nat) := ∀ p ∈ l, Nat.Prime p
def Factors (n : Nat) (l : List Nat) := l.prod = n ∧ AllPrime l

theorem allPrime (n : Nat) : AllPrime n.primeFactorsList :=
  fun _ h => Nat.prime_of_mem_primeFactorsList h

theorem permCanon (n : Nat) (l : List Nat) (h : Factors n l) :
    l.Perm n.primeFactorsList := Nat.primeFactorsList_unique h.1 h.2

def Count (n p : Nat) := n.factorization p
theorem count2 : Count 2 2 = 1 := Nat.prime_two.factorization_self
theorem count3 : Count 3 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
theorem countMul (a b p : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    Count (a * b) p = Count a p + Count b p := by
  simp only [Count, Nat.factorization_mul ha hb, Finsupp.add_apply]

theorem crt (m n a b : Nat) (h : Nat.Coprime m n) :
    ∃ x : Nat, x % m = a % m ∧ x % n = b % n :=
  ⟨(Nat.chineseRemainder h a b).val, (Nat.chineseRemainder h a b).property⟩

end Q

namespace Q

def MinimalFour (z : Int) :=
  ∃ x y : Int, Fermat42.Minimal x y z ∧ x % 2 = 1 ∧ 0 < z

theorem minimize (a b c : Int) (h : Fermat42 a b c) : ∃ z : Int, MinimalFour z := by
  obtain ⟨x, y, z, h⟩ := Fermat42.exists_pos_odd_minimal h
  exact ⟨z, x, y, h⟩

theorem descend (z : Int) (h : MinimalFour z) : False := by
  obtain ⟨x, y, hmin, hx, hz⟩ := h
  exact Fermat42.not_minimal hmin hx hz

theorem pyth (m n : Int) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

end Q

namespace Q

theorem countTen : Nat.primeCounting 10 = 4 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  decide

theorem smallSieve (p : Nat)
    (h : 8 < p ∧ (2 ∣ p → False) ∧ (3 ∣ p → False) ∧ p < 16) :
    8 < p ∧ p.Prime := by
  refine ⟨h.1, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
  intro m h2 hm
  have bound : p.sqrt < 4 := Nat.sqrt_lt.mpr h.2.2.2
  have : m < 4 := lt_of_le_of_lt hm bound
  interval_cases m
  · exact h.2.1
  · exact h.2.2.1

theorem strictPostulate (n p : Nat) (h : 1 < n) (hp : p.Prime) (hle : p ≤ 2 * n) :
    p < 2 * n := by
  exact lt_of_le_of_ne hle (fun e => Nat.not_prime_mul (by decide) (ne_of_gt h) (e ▸ hp))

end Q

namespace Q

def Residue (a p : Nat) := IsSquare (a : ZMod p)
def PowOne (a p : Nat) := (a : ZMod p) ^ (p / 2) = 1
def NonzeroMod (a p : Nat) := (a : ZMod p) ≠ 0

theorem eulerCheck (a p : Nat) (hp : p.Prime) (ha : NonzeroMod a p) :
    Residue a p → PowOne a p := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (ZMod.euler_criterion p ha).mp

noncomputable def LegSeven (a : Int) : Int := @legendreSym 7 ⟨by decide⟩ a
theorem legSeven : (Residue 3 7 → False) → LegSeven 3 = -1 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (legendreSym.eq_neg_one_iff' 7 (a := 3)).mpr

theorem swapResidue (p q : Nat) (h : p.Prime ∧ q.Prime) (hp : p % 4 = 3)
    (hq : q % 4 = 3) (ne : p ≠ q) : Residue p q → Residue q p → False := by
  letI : Fact p.Prime := ⟨h.1⟩
  letI : Fact q.Prime := ⟨h.2⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hq hp ne.symm).mp

end Q

namespace Q
noncomputable section
open Filter Asymptotics Complex ArithmeticFunction
open scoped Topology

def primeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
def identityReal (x : ℝ) := x
def countModel (x : ℝ) := x / Real.log x
def thetaScaled (x : ℝ) := Chebyshev.theta x / Real.log x
def equivalent (u v : ℝ → ℝ) := u ~[atTop] v
def lowerOrder (u v : ℝ → ℝ) := u =o[atTop] v
def lambdaSeries (s : ℂ) := LSeries (fun n => (vonMangoldt n : ℂ)) s
def logWeight (s : ℂ) := - deriv riemannZeta s / riemannZeta s
def poleMain (s : ℂ) := 1 / (s-1)
def remainderZeta := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
def boundaryRegular (g : ℂ → ℂ) := ContinuousOn g {s | 1 ≤ s.re}
def matchesSeries (g : ℂ → ℂ) := ∀ s : ℂ, 1 < s.re → g s = lambdaSeries s - poleMain s
def summableWeights := ∀ σ : ℝ, 1 < σ →
  Summable (nterm (fun n => (vonMangoldt n : ℂ)) σ)
def weightLimit := Tendsto (fun n => cumsum vonMangoldt n / n) atTop (𝓝 1)
def weightsNonnegative := 0 ≤ (fun n => vonMangoldt n)

theorem residueOneClass (s : ℂ) (hs : 1 < s.re) :
    remainderZeta s = lambdaSeries s - poleMain s := by
  have he := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
  have hu : vonMangoldt.residueClass (1 : ZMod 1) = vonMangoldt := by
    ext n
    simp [vonMangoldt.residueClass,Subsingleton.eq_one]
  simpa [remainderZeta,lambdaSeries,poleMain,hu] using he
theorem residualLog (s : ℂ) (hs : 1 < s.re) : remainderZeta s = logWeight s - poleMain s :=
  (residueOneClass s hs).trans (congrArg (· - poleMain s)
    (LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs))
theorem analyticBoundary : boundaryRegular remainderZeta :=
  vonMangoldt.continuousOn_LFunctionResidueClassAux 1
theorem weightsSum : summableWeights := by
  intro σ h
  simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ h).norm
theorem transferTauberian (g : ℂ → ℂ) (ha : weightsNonnegative)
    (hs : summableWeights) (hc : boundaryRegular g) (he : matchesSeries g) : weightLimit := by
  apply WienerIkeharaTheorem'' ha hs hc
  intro s hs
  rw [Complex.ofReal_one]
  exact he s hs

theorem convertToPsi (h : weightLimit) : equivalent Chebyshev.psi identityReal := by
  refine (isEquivalent_iff_tendsto_one (v := identityReal) ?_).mpr ?_
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => hx.ne'
  have hs := (show Tendsto (fun n => cumsum vonMangoldt n / n) atTop (𝓝 1) from h).comp
    ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  have ht := hs.mul tendsto_floor_add_one_div_self
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, Pi.div_apply, identityReal, Chebyshev.psi_eq_sum_Icc,
    cumsum, Nat.range_succ_eq_Icc_zero, Nat.cast_add, Nat.cast_one]
  field_simp

def higherPowers := Chebyshev.psi - Chebyshev.theta
def primeRemainder (x : ℝ) :=
  ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)
theorem powersSmall : lowerOrder higherPowers identityReal := by
  have h : higherPowers =O[atTop] fun x : ℝ => 2 * x.sqrt * x.log := by
    refine isBigO_iff'.mpr ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx
    simp only [higherPowers, Pi.sub_apply, Real.norm_eq_abs,one_mul]
    exact (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx).trans (le_abs_self _)
  apply h.trans_isLittleO
  simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2
theorem skipPowers (h : equivalent Chebyshev.psi identityReal)
    (he : lowerOrder higherPowers identityReal) : equivalent Chebyshev.theta identityReal :=
  Asymptotics.IsEquivalent.add_isLittleO'' h he
theorem removeLog (h : equivalent Chebyshev.theta identityReal) :
    equivalent thetaScaled countModel :=
  Asymptotics.IsEquivalent.div h (Asymptotics.IsEquivalent.refl (u := Real.log))
def partialSummation := primeCount =ᶠ[atTop] thetaScaled + primeRemainder
theorem partialCounts : partialSummation :=
  (eventually_ge_atTop (2:ℝ)).mono fun _ hx =>
    Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
theorem endCounts (hm : equivalent thetaScaled countModel)
    (he : lowerOrder primeRemainder countModel) (hs : partialSummation) :
    equivalent primeCount countModel :=
  (hs.isEquivalent).trans (Asymptotics.IsEquivalent.add_isLittleO hm he)

end
end Q

namespace Q
noncomputable section
open RiemannHypothesisProject RiemannHypothesisProject.ComplexCompactExhaustion
open scoped ComplexConjugate

theorem conjugateRoot (s : ℂ) (h : IsNontrivialZetaZero s) :
    IsNontrivialZetaZero (conjugate s) := by
  refine ⟨zetaZeroConjugationSymmetry s h.1, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact h.2.1 ⟨n, by simpa [conjugate, map_ofNat] using congrArg (conj : ℂ → ℂ) hn⟩
  · intro he
    exact h.2.2 (by simpa [conjugate] using congrArg (conj : ℂ → ℂ) he)

theorem reflectedPositive (s : ℂ) (h : (1-s).re < 1) : 0 < s.re := by
  simp at h
  exact h
theorem sameHeight (s : ℂ) : (1-conjugate s).im = s.im := by simp [conjugate]
theorem reflectedUpper (s : ℂ) (h : 1/2 ≤ (1-s).re) : s.re ≤ 1/2 := by
  rw [Complex.sub_re,Complex.one_re] at h
  linarith

-- Enlarge only a point set, never the zeta function or its zero predicate.
def fourExtra (s : ℂ) :=
  (s.re = 1/3 ∨ s.re = 2/3) ∧ (s.im = 1 ∨ s.im = -1)
def toySet := lineZeros ∪ {s | fourExtra s}
def symmetricSet (a : Set ℂ) := ∀ s ∈ a, conjugate s ∈ a ∧ 1-s ∈ a
def middle (a : Set ℂ) := {s ∈ a | s.re = 1/2}
def offSample : ℂ := 1/3 + Complex.I
def midSample : ℂ := 1/2 + Complex.I
theorem toySymmetric : symmetricSet toySet := by
  rintro s (⟨hz,hl⟩ | hf)
  · exact ⟨Or.inl ⟨conjugateRoot _ hz,hl⟩, Or.inl ⟨isNontrivialZetaZero_one_sub hz, by
      simp only [IsCriticalLine,Complex.sub_re,Complex.one_re] at hl ⊢
      linarith⟩⟩
  · constructor <;> right <;> change fourExtra _
    all_goals
      obtain ⟨he|he,hi|hi⟩ := hf <;> norm_num [fourExtra,conjugate,he,hi]
theorem middleContains : lineZeros ⊆ middle toySet := fun _ h => ⟨Or.inl h,h.2⟩
theorem offInToy : offSample ∈ toySet := Or.inr (by change fourExtra _; norm_num [fourExtra,offSample])
theorem offNotMiddle : offSample.re = 1/2 → False := by norm_num [offSample]
theorem midOnLine : midSample.re = 1/2 := by norm_num [midSample]

abbrev liValue := fullZetaLiCoefficient
abbrev weilValue := zetaLiWeilNormSq
theorem weilValueEq (n : ℕ) : weilValue n = 2 * liValue n :=
  zetaLiWeilNormSq_eq_two_mul_fullZetaLiCoefficient n

def liRadius (s : ℂ) := ‖1 - s⁻¹‖
def liTerm (s : ℂ) (n : ℕ) := (zetaLiComplexSummand s n).re
theorem lineRadius (s : ℂ) (h : s.re = 1/2) : liRadius s = 1 := by
  have e : s = criticalLinePoint s.im := by apply Complex.ext <;> simp [criticalLinePoint,h]
  rw [e]
  exact criticalLineLiRatio_norm _
theorem termPositive (s : ℂ) (n : ℕ) (h : liRadius s = 1) : 0 ≤ liTerm s n := by
  have ht := Complex.re_le_norm ((1-s⁻¹)^n)
  rw [norm_pow, show ‖1-s⁻¹‖ = 1 from h,one_pow] at ht
  simpa [liTerm,zetaLiComplexSummand] using ht
theorem liSum (n : ℕ) (h : ∀ s : ℂ, IsNontrivialZetaZero s → 0 ≤ liTerm s n) :
    0 ≤ liValue n := by
  apply tsum_nonneg
  intro r
  have hz : IsNontrivialZetaZero (r : ℂ) := by
    refine ⟨r.1.2,not_isTrivialZetaZero_of_im_ne_zero (ne_of_gt r.2),?_⟩
    intro he
    have hp : 0 < (r : ℂ).im := r.2
    simp [he] at hp
  exact mul_nonneg (zetaZeroMultiplicityReal_pos r.1).le (mul_nonneg (by norm_num) (h _ hz))

def prefixOK (f : ℕ → ℝ) (k : ℕ) := ∀ n : ℕ, 0 < n → n ≤ k → 0 ≤ f n
def truncatedTest (k n : ℕ) : ℝ := if n ≤ k then 1 else -1
theorem finiteTest (k : ℕ) : prefixOK (truncatedTest k) k :=
  fun _ _ h => by simp [truncatedTest,h]
theorem nextTest (k : ℕ) : 0 ≤ truncatedTest k (k+1) → False := by simp [truncatedTest]

open Filter Asymptotics
def errorScale (x : ℝ) := Real.sqrt x * (Real.log x)^2
def slower (x : ℝ) := x ^ (3/4 : ℝ)
def bigBound (f g : ℝ → ℝ) := f =O[atTop] g
def psiError := Chebyshev.psi - identityReal
theorem slowerSmall : lowerOrder slower identityReal := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · exact (eventually_gt_atTop (0:ℝ)).mono fun _ h hz => (h.ne' hz).elim
  · refine (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    change x ^ (-(1/4 : ℝ)) = x ^ (3/4 : ℝ) / x
    rw [show -(1/4 : ℝ) = 3/4 - 1 by norm_num,Real.rpow_sub hx,Real.rpow_one]
theorem errorSmaller : lowerOrder errorScale slower := by
  have h := (isBigO_refl Real.sqrt atTop).mul_isLittleO
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1/4))
  refine h.congr' ?_ ?_
  · filter_upwards with x
    norm_num [errorScale]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [slower,Real.sqrt_eq_rpow,← Real.rpow_add hx]
    norm_num
theorem slowerNotBounded (h : lowerOrder errorScale slower) : bigBound slower errorScale → False :=
  Asymptotics.IsLittleO.not_isBigO h <|
    ((eventually_gt_atTop (1:ℝ)).mono fun x hx => show errorScale x ≠ 0 from
      mul_ne_zero (Real.sqrt_pos.2 (zero_lt_one.trans hx)).ne' (pow_ne_zero _ (Real.log_pos hx).ne')).frequently
theorem compareErrors (f g : ℝ → ℝ) (h : bigBound f g) (k : lowerOrder g identityReal) :
    lowerOrder f identityReal := Asymptotics.IsBigO.trans_isLittleO h k
end
end Q

namespace Q
noncomputable section
open Complex Complex.Hadamard Filter
open scoped Topology

def perronKernel (x σ : ℝ) := VerticalIntegral' (Perron.f x) σ
def ramp (x : ℝ) := 1 - 1 / (x : ℂ)
theorem perronBelow (x σ : ℝ) (hx : 0 < x) (hl : x < 1) (hc : 0 < σ) :
    perronKernel x σ = 0 := by
  simp only [perronKernel,VerticalIntegral',Perron.formulaLtOne hx hl hc,smul_zero]
theorem perronAbove (x σ : ℝ) (hx : 1 < x) (hc : 0 < σ) :
    perronKernel x σ = ramp x := Perron.formulaGtOne hx hc

abbrev XiIndex := divisorZeroIndex₀ riemannXi Set.univ
def xiRoot (p : XiIndex) := divisorZeroIndex₀_val p
def awayXi (s : ℂ) := ∀ p : XiIndex, s ≠ xiRoot p
def xiDerivative (s : ℂ) := logDeriv riemannXi s
def zeroTerm (s : ℂ) (p : XiIndex) := 1 / (s - xiRoot p) + 1 / xiRoot p
def zeroSeries (s : ℂ) := ∑' p, zeroTerm s p
def archTerms (s : ℂ) :=
  1/s + 1/(s-1) - (Real.log Real.pi : ℂ)/2 + Complex.digamma (s/2)/2

theorem xiAvoids (s : ℂ) (h : riemannXi s ≠ 0) : awayXi s := by
  intro p hp
  have he : AnalyticOnNhd ℂ riemannXi Set.univ :=
    RiemannHypothesisProject.ComplexCompactExhaustion.analyticOnNhd_riemannXi _
  apply divisorZeroIndex₀_val_mem_divisor_support p
  change MeromorphicOn.divisor riemannXi Set.univ (xiRoot p) = 0
  rw [← hp, MeromorphicOn.AnalyticOnNhd.divisor_apply he (Set.mem_univ _),
    analyticOrderAt_eq_zero.mpr (Or.inr h)]
  rfl

theorem xiSeriesSum (s : ℂ) (hs : awayXi s) : Summable (zeroTerm s) :=
  summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hs

theorem xiSeries (s : ℂ) (hs : awayXi s) :
    xiDerivative s = xiDerivative 0 + zeroSeries s := by
  obtain ⟨P,hdeg,hfac⟩ := riemannXi_hadamard_factorization_no_monomial
  have hd : P.natDegree ≤ 1 :=
    Polynomial.natDegree_le_of_degree_le (by simpa using hdeg)
  have hconst : P.derivative.natDegree = 0 := by
    have h := Polynomial.natDegree_derivative_le P
    omega
  have hzero : awayXi 0 := xiAvoids 0 (by rw [riemannXi_zero];norm_num)
  have e0 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hzero
  have es := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hs
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst,Polynomial.eval_C] at e0 es
  simp only [zero_sub,div_neg_eq_neg_div,neg_add_cancel,tsum_zero,add_zero] at e0
  unfold xiDerivative
  rw [e0]
  exact es

end
end Q

namespace Q
noncomputable section
open Complex

theorem xiRight (s : ℂ) (hs : 1 < s.re) : riemannXi s ≠ 0 := by
  have he : riemannXi s = s * (s-1) * Complex.Gammaℝ s * riemannZeta s / 2 :=
    RiemannHypothesisProject.ComplexCompactExhaustion.riemannXi_eq_polynomial_mul_GammaR_mul_riemannZeta hs
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [he]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (ne_zero_of_one_lt_re hs) (sub_ne_zero.mpr hs1))
    (Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs))) (riemannZeta_ne_zero_of_one_lt_re hs)) two_ne_zero
theorem derivativeSeries (s : ℂ) (hs : 1 < s.re) :
    lambdaSeries s = archTerms s - xiDerivative s := by
  have he : xiDerivative s = archTerms s - lambdaSeries s :=
    RiemannHypothesisProject.ComplexCompactExhaustion.logDeriv_riemannXi_eq_rightHalfPlaneLiteratureTerms hs
  rw [he,sub_sub_cancel]
end
end Q

namespace Q
noncomputable section
open Complex Filter
open scoped Topology

-- Symmetric truncation keeps the two signs of the ordinate together.
def cutZeros (x : ℝ) (y : ℕ → ℝ) (n : ℕ) : ℂ :=
  riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Ioo (-y n) (y n))
    (fun r => (x : ℂ)^r / r)
def perronIntegrand (x : ℝ) (s : ℂ) := logWeight s * (x : ℂ)^s / s
def verticalCut (x : ℝ) (y : ℕ → ℝ) (n : ℕ) :=
  VIntegral' (perronIntegrand x) 2 (-y n) (y n)
def contourCut (x : ℝ) (y : ℕ → ℝ) (n : ℕ) :=
  RectangleIntegral' (perronIntegrand x) (-(2 * (n : ℂ) + 1) - (y n : ℂ) * I) (2 + (y n : ℂ) * I)
def otherEdges (x : ℝ) (y : ℕ → ℝ) := contourCut x y - verticalCut x y
def constantTerms (x : ℝ) := (x : ℂ) - ↑(Real.log (2 * Real.pi))
def trivialPart (x : ℝ) (n : ℕ) : ℂ := ↑((∑ k ∈ Finset.range n, logTerms (1 / x^2) k) / 2)
def trivialValue (x : ℝ) : ℂ := ↑(negLog (1 / x^2) / 2)
def psiValue (x : ℝ) := (Chebyshev.psi x : ℂ)
def seqLimit (f : ℕ → ℂ) (b : ℂ) := Tendsto f atTop (𝓝 b)
def residueBalance (x : ℝ) (y : ℕ → ℝ) :=
  ∀ᶠ n in atTop, contourCut x y n =
    constantTerms x + trivialPart x n - cutZeros x y n
def goodHeights (y : ℕ → ℝ) := Tendsto y atTop atTop ∧ ∀ n, 0 < y n
def nonIntegral (x : ℝ) := ∀ n : ℕ, x ≠ n

def perronData (x : ℝ) (y : ℕ → ℝ) :=
  1 < x ∧ nonIntegral x ∧ goodHeights y ∧
  (1 < x → nonIntegral x → goodHeights y → seqLimit (verticalCut x y) (psiValue x)) ∧
  seqLimit (otherEdges x y) 0

theorem sumTrivial (x : ℝ) (hx : 1 < x) :
    seqLimit (trivialPart x) (trivialValue x) := by
  have ht : InUnit (1 / x^2) := by
    have h : 1 < x ^ 2 := one_lt_pow₀ hx (by decide)
    rw [InUnit, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    simpa using h
  exact (continuous_ofReal.tendsto _).comp ((logExpansion _ ht).tendsto_sum_nat.div_const 2)

theorem edgeLimits (x : ℝ) (y : ℕ → ℝ)
    (hv : seqLimit (verticalCut x y) (psiValue x)) (he : seqLimit (otherEdges x y) 0) :
    seqLimit (contourCut x y) (psiValue x) := by
  have h := Filter.Tendsto.add hv he
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => add_sub_cancel _ _)

theorem zeroLimits (x : ℝ) (y : ℕ → ℝ) (hr : residueBalance x y)
    (ht : seqLimit (trivialPart x) (trivialValue x)) (hc : seqLimit (contourCut x y) (psiValue x)) :
    seqLimit (cutZeros x y) (constantTerms x + trivialValue x - psiValue x) := by
  refine (Filter.Tendsto.sub (Filter.Tendsto.const_add (constantTerms x) ht) hc).congr' ?_
  filter_upwards [hr] with n hn
  rw [hn]
  ring
end
end Q

namespace Q
noncomputable section
open Complex Filter ArithmeticFunction
open scoped Topology

def zetaLimit (a : ℂ) := Tendsto riemannZeta (𝓝[≠] 1) (𝓝 a)
def poleLimit (a : ℂ) := Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 a)
theorem finitePole (a : ℂ) (h : zetaLimit a) : poleLimit 0 := by
  have h' : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _)
  simpa [poleLimit] using h'.mul h
theorem poleClash (h₀ : poleLimit 0) (h₁ : poleLimit 1) : False :=
  zero_ne_one (tendsto_nhds_unique h₀ h₁)
def piSquaredSix := (Real.pi : ℂ) ^ 2 / 6
theorem baselZeta (h : HasSum reciprocalSquares (Real.pi ^ 2 / 6)) :
    riemannZeta 2 = piSquaredSix := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (2 : ℂ).re)]
  simpa [reciprocalSquares,piSquaredSix,Complex.cpow_ofNat] using
    (Complex.hasSum_ofReal.mpr h).tsum_eq
def halfNeg : ℂ := -1 / 2
def offPole (s : ℂ) := s ≠ 1

def charSeq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n
def charFactor {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Nat.Primes) :=
  (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))⁻¹
theorem charTwo (χ : DirichletCharacter ℂ 4) : charSeq χ 2 = 0 :=
  χ.map_nonunit ((ZMod.isUnit_iff_coprime 2 4).not.mpr (by decide))
theorem charFive (χ : DirichletCharacter ℂ 4) : charSeq χ 5 = 1 := by
  rw [charSeq,show ((5 : ℕ) : ZMod 4) = 1 by decide,map_one]

def inAP (q a : ℕ) := {p : ℕ | p.Prime ∧ (p : ZMod q) = a}
def progressionWeight (q a n : ℕ) : ℝ :=
  (if n.Prime then vonMangoldt.residueClass (a : ZMod q) n else 0) / n

theorem classDiverges (q a : ℕ) (hq : q ≠ 0) (ha : a.Coprime q) :
    Summable (progressionWeight q a) → False := by
  letI : NeZero q := ⟨hq⟩
  exact vonMangoldt.not_summable_residueClass_prime_div ((ZMod.isUnit_iff_coprime a q).mpr ha)
theorem finiteClass (q a : ℕ) (h : (inAP q a).Finite) : Summable (progressionWeight q a) := by
  apply summable_of_hasFiniteSupport
  have eq : Function.support (progressionWeight q a) = inAP q a :=
    vonMangoldt.support_residueClass_prime_div (a : ZMod q)
  change (Function.support (progressionWeight q a)).Finite
  exact eq.symm ▸ h
theorem primesAbove (q a : ℕ) (h : (inAP q a).Finite → False) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ Nat.ModEq q p a := by
  obtain ⟨p, hp, hgt⟩ := Set.infinite_iff_exists_gt.mp (show (inAP q a).Infinite from h) n
  exact ⟨p,hgt,hp.1,(ZMod.natCast_eq_natCast_iff _ _ _).mp hp.2⟩
end
end Q

namespace Q
noncomputable section
open Complex HurwitzZeta RiemannHypothesisProject
def thetaEven := evenKernel 0
def thetaCos := cosKernel 0
def thetaReal (x : ℝ) := (jacobiTheta (I * x)).re
def thetaPair := hurwitzEvenFEPair 0
def swapPair (p : WeakFEPair ℂ) := p.symm
def thetaTransform (p : WeakFEPair ℂ) (s : ℂ) := p.Λ (s / 2) / 2

theorem evenIsTheta : thetaEven = thetaReal := by
  funext x
  simpa [thetaEven,thetaReal,jacobiTheta_eq_jacobiTheta₂] using
    congrArg Complex.re (evenKernel_def 0 x)
theorem cosIsTheta : thetaCos = thetaReal := by
  funext x
  simpa [thetaCos,thetaReal,jacobiTheta_eq_jacobiTheta₂] using
    congrArg Complex.re (cosKernel_def 0 x)
theorem thetaSelfDual (h : thetaEven = thetaCos) : swapPair thetaPair = thetaPair := by
  unfold thetaEven thetaCos at h
  unfold thetaPair swapPair hurwitzEvenFEPair WeakFEPair.symm
  congr 1 <;> simp [h]
theorem thetaReciprocity (s : ℂ) :
    thetaTransform thetaPair (1-s) = thetaTransform (swapPair thetaPair) s := by
  unfold thetaTransform swapPair
  rw [sub_div, (by simp : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ)),
    (by rfl : (1 / 2 : ℝ) = thetaPair.k),thetaPair.functional_equation,
    (by rfl : thetaPair.ε = 1),one_smul]
theorem thetaComplete (s : ℂ) :
    completedRiemannZeta s = thetaTransform thetaPair s := rfl

def poleTerms (s : ℂ) := 1 / s + 1 / (1 - s)
def entirePart := completedRiemannZeta₀
theorem stripPoles (s : ℂ) :
    entirePart s = completedRiemannZeta s + poleTerms s := by
  rw [completedRiemannZeta_eq,poleTerms,entirePart]
  ring
theorem poleReflection (s : ℂ) : poleTerms (1-s) = poleTerms s := by
  simp only [poleTerms,sub_sub_cancel,add_comm]
def xiFactor (s : ℂ) := s * (s-1)
theorem reflectedFactor (s : ℂ) : xiFactor (1-s) = xiFactor s := by unfold xiFactor; ring
theorem xiFormula (s : ℂ) :
    riemannXi s = (xiFactor s * entirePart s + 1) / 2 := rfl

abbrev NontrivRoot := IsNontrivialZetaZero
abbrev TrivialSite := IsTrivialZetaZero
theorem rootMirrorNotZero (s : ℂ) (h : NontrivRoot s) : 1 - s ≠ 0 := sub_ne_zero.mpr h.2.2.symm
theorem fromCompletedZero (s : ℂ) (h : s ≠ 0) (hz : completedRiemannZeta s = 0) :
    riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero h,hz,zero_div]
end
end Q


-- q_01_01_1_0
noncomputable def q_01_01_1_0_0  : Bool := true
#print axioms q_01_01_1_0_0
noncomputable def q_01_01_1_0_1  : Nat := 2
#print axioms q_01_01_1_0_1
noncomputable def q_01_01_1_0_2  : Type := Nat
#print axioms q_01_01_1_0_2

-- q_01_01_1_1
noncomputable def q_01_01_1_1_0  : Bool := false
#print axioms q_01_01_1_1_0
noncomputable def q_01_01_1_1_1  : Nat := 7
#print axioms q_01_01_1_1_1
noncomputable def q_01_01_1_1_2  : Type := Bool
#print axioms q_01_01_1_1_2

-- q_01_letters_2_0
noncomputable def q_01_letters_2_0_0  : String := "3"
#print axioms q_01_letters_2_0_0
noncomputable def q_01_letters_2_0_1  : Int := -3
#print axioms q_01_letters_2_0_1
noncomputable def q_01_letters_2_0_2  : Nat := 3
#print axioms q_01_letters_2_0_2

-- q_01_letters_2_1
noncomputable def q_01_letters_2_1_0  : String := "7"
#print axioms q_01_letters_2_1_0
noncomputable def q_01_letters_2_1_1  : Int := -7
#print axioms q_01_letters_2_1_1
noncomputable def q_01_letters_2_1_2  : Nat := 7
#print axioms q_01_letters_2_1_2

-- q_01_letters_1_0
noncomputable def q_01_letters_1_0_0 (A : Type) (n : Nat) (a : A) : A := a
#print axioms q_01_letters_1_0_0
noncomputable def q_01_letters_1_0_1 (A : Type) (n : Nat) (a : A) : Type := A
#print axioms q_01_letters_1_0_1
noncomputable def q_01_letters_1_0_2 (A : Type) (n : Nat) (a : A) : Nat := n
#print axioms q_01_letters_1_0_2

-- q_01_letters_1_1
noncomputable def q_01_letters_1_1_0 (B : Type) (m : Nat) (b : B) : B := b
#print axioms q_01_letters_1_1_0
noncomputable def q_01_letters_1_1_1 (B : Type) (m : Nat) (b : B) : Type := B
#print axioms q_01_letters_1_1_1
noncomputable def q_01_letters_1_1_2 (B : Type) (m : Nat) (b : B) : Nat := m
#print axioms q_01_letters_1_1_2

-- q_01_02_1_0
noncomputable abbrev q_01_02_1_0_s1  : Type := Nat
#print axioms q_01_02_1_0_s1
noncomputable def q_01_02_1_0_0  : Type := Nat
#print axioms q_01_02_1_0_0
noncomputable def q_01_02_1_0_1  : Nat := 0
#print axioms q_01_02_1_0_1
noncomputable def q_01_02_1_0_2  : Type 1 := Type
#print axioms q_01_02_1_0_2

-- q_01_02_1_1
noncomputable abbrev q_01_02_1_1_s1  : Type := Bool
#print axioms q_01_02_1_1_s1
noncomputable def q_01_02_1_1_0  : Type := Bool
#print axioms q_01_02_1_1_0
noncomputable def q_01_02_1_1_1  : Bool := false
#print axioms q_01_02_1_1_1
noncomputable def q_01_02_1_1_2  : Type 1 := Type
#print axioms q_01_02_1_1_2

-- q_01_03_1_0
noncomputable abbrev q_01_03_1_0_s1 (P : Prop) (h : P) : Bool := true
#print axioms q_01_03_1_0_s1
theorem q_01_03_1_0_0 (P : Prop) (h : P) : P := h
#print axioms q_01_03_1_0_0
noncomputable def q_01_03_1_0_1 (P : Prop) (h : P) : Prop := P
#print axioms q_01_03_1_0_1
noncomputable def q_01_03_1_0_2 (P : Prop) (h : P) : Bool := true
#print axioms q_01_03_1_0_2

-- q_01_03_1_1
noncomputable abbrev q_01_03_1_1_s1 (Q : Prop) (k : Q) : Bool := false
#print axioms q_01_03_1_1_s1
theorem q_01_03_1_1_0 (Q : Prop) (k : Q) : Q := k
#print axioms q_01_03_1_1_0
noncomputable def q_01_03_1_1_1 (Q : Prop) (k : Q) : Prop := Q
#print axioms q_01_03_1_1_1
noncomputable def q_01_03_1_1_2 (Q : Prop) (k : Q) : Bool := false
#print axioms q_01_03_1_1_2

-- q_01_03_choice_0
noncomputable abbrev q_01_03_choice_0_s1 (P : Prop) (h : P) (k : P) : Nat := 2
#print axioms q_01_03_choice_0_s1
noncomputable abbrev q_01_03_choice_0_s2 (P : Prop) (h : P) (k : P) : Bool := true
#print axioms q_01_03_choice_0_s2
noncomputable def q_01_03_choice_0_0 (P : Prop) (h : P) (k : P) : Nat := 2
#print axioms q_01_03_choice_0_0
theorem q_01_03_choice_0_1 (P : Prop) (h : P) (k : P) : P := h
#print axioms q_01_03_choice_0_1
noncomputable def q_01_03_choice_0_alt_0 (P : Prop) (h : P) (k : P) : Nat := 3
#print axioms q_01_03_choice_0_alt_0
theorem q_01_03_choice_0_alt_1 (P : Prop) (h : P) (k : P) : P := k
#print axioms q_01_03_choice_0_alt_1

-- q_01_03_choice_1
noncomputable abbrev q_01_03_choice_1_s1 (Q : Prop) (u : Q) (v : Q) : Nat := 7
#print axioms q_01_03_choice_1_s1
noncomputable abbrev q_01_03_choice_1_s2 (Q : Prop) (u : Q) (v : Q) : Bool := false
#print axioms q_01_03_choice_1_s2
noncomputable def q_01_03_choice_1_0 (Q : Prop) (u : Q) (v : Q) : Nat := 7
#print axioms q_01_03_choice_1_0
theorem q_01_03_choice_1_1 (Q : Prop) (u : Q) (v : Q) : Q := u
#print axioms q_01_03_choice_1_1
noncomputable def q_01_03_choice_1_alt_0 (Q : Prop) (u : Q) (v : Q) : Nat := 9
#print axioms q_01_03_choice_1_alt_0
theorem q_01_03_choice_1_alt_1 (Q : Prop) (u : Q) (v : Q) : Q := v
#print axioms q_01_03_choice_1_alt_1

-- q_01_04_1_0
noncomputable def q_01_04_1_0_0 (A B : Type) (f : A → B) (a : A) : B := f a
#print axioms q_01_04_1_0_0
theorem q_01_04_1_0_0_law1 (A B : Type) (f : A → B) (a : A) : q_01_04_1_0_0 A B f a = f a := rfl
#print axioms q_01_04_1_0_0_law1

-- q_01_04_1_1
noncomputable def q_01_04_1_1_0 (g : Nat → Bool) (n : Nat) : Bool := g n
#print axioms q_01_04_1_1_0
theorem q_01_04_1_1_0_law1 (g : Nat → Bool) (n : Nat) : q_01_04_1_1_0 g n = g n := rfl
#print axioms q_01_04_1_1_0_law1

-- q_01_04_1_2
noncomputable def q_01_04_1_2_0  : Nat := Nat.succ 4
#print axioms q_01_04_1_2_0
theorem q_01_04_1_2_0_law0  : q_01_04_1_2_0 = 5 := rfl
#print axioms q_01_04_1_2_0_law0
theorem q_01_04_1_2_0_law1  : q_01_04_1_2_0 = Nat.succ 4 := rfl
#print axioms q_01_04_1_2_0_law1

-- q_01_04_2_0
theorem q_01_04_2_0_0 (P Q : Prop) (hp : P) (h : P → Q) : Q := h hp
#print axioms q_01_04_2_0_0

-- q_01_04_2_1
theorem q_01_04_2_1_0 (A B : Prop) (ha : A) (k : A → B) : B := k ha
#print axioms q_01_04_2_1_0

-- q_01_04_routes_0
theorem q_01_04_routes_0_0 (P Q R : Prop) (f : P → Q) (b : R) (a : P) (g : R → Q) : Q := f a
#print axioms q_01_04_routes_0_0
theorem q_01_04_routes_0_alt_0 (P Q R : Prop) (f : P → Q) (b : R) (a : P) (g : R → Q) : Q := g b
#print axioms q_01_04_routes_0_alt_0

-- q_01_04_routes_1
theorem q_01_04_routes_1_0 (U V W : Prop) (f : U → V) (b : W) (a : U) (g : W → V) : V := f a
#print axioms q_01_04_routes_1_0
theorem q_01_04_routes_1_alt_0 (U V W : Prop) (f : U → V) (b : W) (a : U) (g : W → V) : V := g b
#print axioms q_01_04_routes_1_alt_0

-- q_01_05_1_0
noncomputable def q_01_05_1_0_0 (A B C : Type) (a : A) (f : A → B) (g : B → C) : C := g (f a)
#print axioms q_01_05_1_0_0
theorem q_01_05_1_0_0_law1 (A B C : Type) (a : A) (f : A → B) (g : B → C) : q_01_05_1_0_0 A B C a f g = g (f a) := rfl
#print axioms q_01_05_1_0_0_law1

-- q_01_05_1_1
noncomputable def q_01_05_1_1_0 (x : Nat) (f : Nat → Bool) (g : Bool → String) : String := g (f x)
#print axioms q_01_05_1_1_0
theorem q_01_05_1_1_0_law1 (x : Nat) (f : Nat → Bool) (g : Bool → String) : q_01_05_1_1_0 x f g = g (f x) := rfl
#print axioms q_01_05_1_1_0_law1

-- q_01_05_1_2
noncomputable def q_01_05_1_2_0  : Nat := Nat.succ (Nat.succ 4)
#print axioms q_01_05_1_2_0
theorem q_01_05_1_2_0_law0  : q_01_05_1_2_0 = 6 := rfl
#print axioms q_01_05_1_2_0_law0
theorem q_01_05_1_2_0_law1  : q_01_05_1_2_0 = Nat.succ (Nat.succ 4) := rfl
#print axioms q_01_05_1_2_0_law1

-- q_01_05_2_0
noncomputable def q_01_05_2_0_0 (A B C : Type) (f : A → B → C) (b : B) (a : A) : C := f a b
#print axioms q_01_05_2_0_0
theorem q_01_05_2_0_0_law1 (A B C : Type) (f : A → B → C) (b : B) (a : A) : q_01_05_2_0_0 A B C f b a = f a b := rfl
#print axioms q_01_05_2_0_0_law1
noncomputable def q_01_05_2_0_1 (A B C : Type) (f : A → B → C) (b : B) (a : A) : B → C := f a
#print axioms q_01_05_2_0_1
theorem q_01_05_2_0_1_law1 (A B C : Type) (f : A → B → C) (b : B) (a : A) : q_01_05_2_0_1 A B C f b a = f a := rfl
#print axioms q_01_05_2_0_1_law1

-- q_01_05_2_1
noncomputable def q_01_05_2_1_0 (k : Bool → Nat → String) (n : Nat) (b : Bool) : String := k b n
#print axioms q_01_05_2_1_0
theorem q_01_05_2_1_0_law1 (k : Bool → Nat → String) (n : Nat) (b : Bool) : q_01_05_2_1_0 k n b = k b n := rfl
#print axioms q_01_05_2_1_0_law1
noncomputable def q_01_05_2_1_1 (k : Bool → Nat → String) (n : Nat) (b : Bool) : Nat → String := k b
#print axioms q_01_05_2_1_1
theorem q_01_05_2_1_1_law1 (k : Bool → Nat → String) (n : Nat) (b : Bool) : q_01_05_2_1_1 k n b = k b := rfl
#print axioms q_01_05_2_1_1_law1

-- q_01_05_2_2
noncomputable def q_01_05_2_2_0  : Nat := Nat.sub 8 3
#print axioms q_01_05_2_2_0
theorem q_01_05_2_2_0_law0  : q_01_05_2_2_0 = 5 := rfl
#print axioms q_01_05_2_2_0_law0
theorem q_01_05_2_2_0_law1  : q_01_05_2_2_0 = Nat.sub 8 3 := rfl
#print axioms q_01_05_2_2_0_law1
noncomputable def q_01_05_2_2_1  : Nat → Nat := Nat.sub 8
#print axioms q_01_05_2_2_1
theorem q_01_05_2_2_1_law0  : q_01_05_2_2_1 2 = 6 := rfl
#print axioms q_01_05_2_2_1_law0
theorem q_01_05_2_2_1_law1  : q_01_05_2_2_1 = Nat.sub 8 := rfl
#print axioms q_01_05_2_2_1_law1

-- q_02_06_1_0
theorem q_02_06_1_0_0 (P Q R : Prop) (f : P → Q → R) (hp : P) (g : P → Q) : R := f hp (g hp)
#print axioms q_02_06_1_0_0

-- q_02_06_1_1
theorem q_02_06_1_1_0 (A B C : Prop) (k : A → B → C) (ha : A) (j : A → B) : C := k ha (j ha)
#print axioms q_02_06_1_1_0

-- q_02_01_1_0
noncomputable def q_02_01_1_0_0 (A : Type) : A → A := fun (x : A) => x
#print axioms q_02_01_1_0_0
theorem q_02_01_1_0_0_law1 (A : Type) : q_02_01_1_0_0 A = fun x => x := rfl
#print axioms q_02_01_1_0_0_law1

-- q_02_01_1_1
noncomputable def q_02_01_1_1_0  : Nat → Nat := fun (x : Nat) => x
#print axioms q_02_01_1_1_0
theorem q_02_01_1_1_0_law1  : q_02_01_1_1_0 = fun x => x := rfl
#print axioms q_02_01_1_1_0_law1

-- q_02_01_2_0
noncomputable def q_02_01_2_0_0 (A B : Type) (b : B) : A → B := fun (x : A) => b
#print axioms q_02_01_2_0_0
theorem q_02_01_2_0_0_law1 (A B : Type) (b : B) : q_02_01_2_0_0 A B b = fun _ => b := rfl
#print axioms q_02_01_2_0_0_law1

-- q_02_01_2_1
noncomputable def q_02_01_2_1_0 (s : String) : Nat → String := fun (x : Nat) => s
#print axioms q_02_01_2_1_0
theorem q_02_01_2_1_0_law1 (s : String) : q_02_01_2_1_0 s = fun _ => s := rfl
#print axioms q_02_01_2_1_0_law1

-- q_02_nested_1_0
theorem q_02_nested_1_0_0 (P Q : Prop) : P → Q → P := fun (h : P) => fun (h₂ : Q) => h
#print axioms q_02_nested_1_0_0

-- q_02_nested_1_1
theorem q_02_nested_1_1_0 (A B : Prop) : A → B → A := fun (h : A) => fun (h₂ : B) => h
#print axioms q_02_nested_1_1_0

-- q_02_nested_choose_0
theorem q_02_nested_choose_0_0 (P : Prop) : P → P → P := fun (h : P) => fun (h₂ : P) => h
#print axioms q_02_nested_choose_0_0
theorem q_02_nested_choose_0_alt_0 (P : Prop) : P → P → P := fun (h : P) => fun (h₂ : P) => h₂
#print axioms q_02_nested_choose_0_alt_0

-- q_02_nested_2_0
noncomputable def q_02_nested_2_0_0 (A : Type) : A → A → A := fun (x : A) => fun (x₂ : A) => x₂
#print axioms q_02_nested_2_0_0
theorem q_02_nested_2_0_0_law1 (A : Type) : q_02_nested_2_0_0 A = fun _ x => x := rfl
#print axioms q_02_nested_2_0_0_law1

-- q_02_nested_2_1
noncomputable def q_02_nested_2_1_0  : Nat → Nat → Nat := fun (x : Nat) => fun (x₂ : Nat) => x₂
#print axioms q_02_nested_2_1_0
theorem q_02_nested_2_1_0_law1  : q_02_nested_2_1_0 = fun _ x => x := rfl
#print axioms q_02_nested_2_1_0_law1

-- q_02_pass_id_1_0
noncomputable def q_02_pass_id_1_0_0 (A B : Type) (k : (A → A) → B) : B := k (fun (x : A) => x)
#print axioms q_02_pass_id_1_0_0
theorem q_02_pass_id_1_0_0_law1 (A B : Type) (k : (A → A) → B) : q_02_pass_id_1_0_0 A B k = k (fun x => x) := rfl
#print axioms q_02_pass_id_1_0_0_law1
noncomputable def q_02_pass_id_1_0_alt_0 (A B : Type) (k : (A → A) → B) : B := k (q_02_01_1_0_0 _)
#print axioms q_02_pass_id_1_0_alt_0
theorem q_02_pass_id_1_0_alt_0_law1 (A B : Type) (k : (A → A) → B) : q_02_pass_id_1_0_alt_0 A B k = k (fun x => x) := rfl
#print axioms q_02_pass_id_1_0_alt_0_law1

-- q_02_pass_id_1_1
noncomputable def q_02_pass_id_1_1_0 (X Y : Type) (k : (X → X) → Y) : Y := k (fun (x : X) => x)
#print axioms q_02_pass_id_1_1_0
theorem q_02_pass_id_1_1_0_law1 (X Y : Type) (k : (X → X) → Y) : q_02_pass_id_1_1_0 X Y k = k (fun x => x) := rfl
#print axioms q_02_pass_id_1_1_0_law1
noncomputable def q_02_pass_id_1_1_alt_0 (X Y : Type) (k : (X → X) → Y) : Y := k (q_02_01_1_0_0 _)
#print axioms q_02_pass_id_1_1_alt_0
theorem q_02_pass_id_1_1_alt_0_law1 (X Y : Type) (k : (X → X) → Y) : q_02_pass_id_1_1_alt_0 X Y k = k (fun x => x) := rfl
#print axioms q_02_pass_id_1_1_alt_0_law1

-- q_02_pass_id_1_2
noncomputable def q_02_pass_id_1_2_0  : Nat := Q.atSeven (fun (x : Nat) => x)
#print axioms q_02_pass_id_1_2_0
theorem q_02_pass_id_1_2_0_law0  : q_02_pass_id_1_2_0 = 7 := rfl
#print axioms q_02_pass_id_1_2_0_law0
theorem q_02_pass_id_1_2_0_law1  : q_02_pass_id_1_2_0 = Q.atSeven (fun x => x) := rfl
#print axioms q_02_pass_id_1_2_0_law1
noncomputable def q_02_pass_id_1_2_alt_0  : Nat := Q.atSeven (q_02_01_1_0_0 _)
#print axioms q_02_pass_id_1_2_alt_0
theorem q_02_pass_id_1_2_alt_0_law0  : q_02_pass_id_1_2_alt_0 = 7 := rfl
#print axioms q_02_pass_id_1_2_alt_0_law0
theorem q_02_pass_id_1_2_alt_0_law1  : q_02_pass_id_1_2_alt_0 = Q.atSeven (fun x => x) := rfl
#print axioms q_02_pass_id_1_2_alt_0_law1

-- q_02_pass_id_2_0
noncomputable def q_02_pass_id_2_0_0 (A B C : Type) (k : (A → B) → C) (b : B) : C := k (fun (x : A) => b)
#print axioms q_02_pass_id_2_0_0
theorem q_02_pass_id_2_0_0_law1 (A B C : Type) (k : (A → B) → C) (b : B) : q_02_pass_id_2_0_0 A B C k b = k (fun _ => b) := rfl
#print axioms q_02_pass_id_2_0_0_law1
noncomputable def q_02_pass_id_2_0_alt_0 (A B C : Type) (k : (A → B) → C) (b : B) : C := k (q_02_01_2_0_0 _ _ b)
#print axioms q_02_pass_id_2_0_alt_0
theorem q_02_pass_id_2_0_alt_0_law1 (A B C : Type) (k : (A → B) → C) (b : B) : q_02_pass_id_2_0_alt_0 A B C k b = k (fun _ => b) := rfl
#print axioms q_02_pass_id_2_0_alt_0_law1

-- q_02_pass_id_2_1
noncomputable def q_02_pass_id_2_1_0 (printJob : (Nat → String) → Bool) (s : String) : Bool := printJob (fun (x : Nat) => s)
#print axioms q_02_pass_id_2_1_0
theorem q_02_pass_id_2_1_0_law1 (printJob : (Nat → String) → Bool) (s : String) : q_02_pass_id_2_1_0 printJob s = printJob (fun _ => s) := rfl
#print axioms q_02_pass_id_2_1_0_law1
noncomputable def q_02_pass_id_2_1_alt_0 (printJob : (Nat → String) → Bool) (s : String) : Bool := printJob (q_02_01_2_0_0 _ _ s)
#print axioms q_02_pass_id_2_1_alt_0
theorem q_02_pass_id_2_1_alt_0_law1 (printJob : (Nat → String) → Bool) (s : String) : q_02_pass_id_2_1_alt_0 printJob s = printJob (fun _ => s) := rfl
#print axioms q_02_pass_id_2_1_alt_0_law1

-- q_02_pass_id_2_2
noncomputable def q_02_pass_id_2_2_0  : Nat := Q.atSeven (fun (x : Nat) => 12)
#print axioms q_02_pass_id_2_2_0
theorem q_02_pass_id_2_2_0_law0  : q_02_pass_id_2_2_0 = 12 := rfl
#print axioms q_02_pass_id_2_2_0_law0
theorem q_02_pass_id_2_2_0_law1  : q_02_pass_id_2_2_0 = Q.atSeven (fun _ => 12) := rfl
#print axioms q_02_pass_id_2_2_0_law1
noncomputable def q_02_pass_id_2_2_alt_0  : Nat := Q.atSeven (q_02_01_2_0_0 _ _ 12)
#print axioms q_02_pass_id_2_2_alt_0
theorem q_02_pass_id_2_2_alt_0_law0  : q_02_pass_id_2_2_alt_0 = 12 := rfl
#print axioms q_02_pass_id_2_2_alt_0_law0
theorem q_02_pass_id_2_2_alt_0_law1  : q_02_pass_id_2_2_alt_0 = Q.atSeven (fun _ => 12) := rfl
#print axioms q_02_pass_id_2_2_alt_0_law1

-- q_02_pass_id_fixed_0
noncomputable def q_02_pass_id_fixed_0_0 (A B C : Type) (a : A) (f : A → B) : C → B := fun (x : C) => f a
#print axioms q_02_pass_id_fixed_0_0
theorem q_02_pass_id_fixed_0_0_law1 (A B C : Type) (a : A) (f : A → B) : q_02_pass_id_fixed_0_0 A B C a f = fun _ => f a := rfl
#print axioms q_02_pass_id_fixed_0_0_law1
noncomputable def q_02_pass_id_fixed_0_alt_0 (A B C : Type) (a : A) (f : A → B) : C → B := q_02_01_2_0_0 _ _ (f a)
#print axioms q_02_pass_id_fixed_0_alt_0
theorem q_02_pass_id_fixed_0_alt_0_law1 (A B C : Type) (a : A) (f : A → B) : q_02_pass_id_fixed_0_alt_0 A B C a f = fun _ => f a := rfl
#print axioms q_02_pass_id_fixed_0_alt_0_law1

-- q_02_pass_id_fixed_1
noncomputable def q_02_pass_id_fixed_1_0 (n : Nat) (g : Nat → String) : Bool → String := fun (x : Bool) => g n
#print axioms q_02_pass_id_fixed_1_0
theorem q_02_pass_id_fixed_1_0_law1 (n : Nat) (g : Nat → String) : q_02_pass_id_fixed_1_0 n g = fun _ => g n := rfl
#print axioms q_02_pass_id_fixed_1_0_law1
noncomputable def q_02_pass_id_fixed_1_alt_0 (n : Nat) (g : Nat → String) : Bool → String := q_02_01_2_0_0 _ _ (g n)
#print axioms q_02_pass_id_fixed_1_alt_0
theorem q_02_pass_id_fixed_1_alt_0_law1 (n : Nat) (g : Nat → String) : q_02_pass_id_fixed_1_alt_0 n g = fun _ => g n := rfl
#print axioms q_02_pass_id_fixed_1_alt_0_law1

-- q_02_05_1_0
theorem q_02_05_1_0_0 (P Q R : Prop) (f : P → Q) (g : Q → R) : P → R := fun (h : P) => g (f h)
#print axioms q_02_05_1_0_0

-- q_02_05_1_1
theorem q_02_05_1_1_0 (A B C : Prop) (f : A → B) (g : B → C) : A → C := fun (h : A) => g (f h)
#print axioms q_02_05_1_1_0

-- q_02_05_consume_0
theorem q_02_05_consume_0_0 (P Q R S : Prop) (f : P → Q) (g : Q → R) (k : (P → R) → S) : S := k (fun (h : P) => g (f h))
#print axioms q_02_05_consume_0_0

-- q_02_05_consume_1
theorem q_02_05_consume_1_0 (A B C D : Prop) (f : A → B) (g : B → C) (k : (A → C) → D) : D := k (fun (h : A) => g (f h))
#print axioms q_02_05_consume_1_0

-- q_02_03_1_0
noncomputable def q_02_03_1_0_0 (A : Type) (f : A → A) (g : A → A) : A → A := fun (x : A) => g (f x)
#print axioms q_02_03_1_0_0
theorem q_02_03_1_0_0_law1 (A : Type) (f : A → A) (g : A → A) : q_02_03_1_0_0 A f g = fun x => g (f x) := rfl
#print axioms q_02_03_1_0_0_law1

-- q_02_03_1_1
noncomputable def q_02_03_1_1_0 (A B C : Type) (f : A → B) (g : B → C) : A → C := fun (x : A) => g (f x)
#print axioms q_02_03_1_1_0
theorem q_02_03_1_1_0_law1 (A B C : Type) (f : A → B) (g : B → C) : q_02_03_1_1_0 A B C f g = fun x => g (f x) := rfl
#print axioms q_02_03_1_1_0_law1

-- q_02_03_1_2
noncomputable def q_02_03_1_2_0 (f : Nat → Bool) (g : Bool → String) : Nat → String := fun (x : Nat) => g (f x)
#print axioms q_02_03_1_2_0
theorem q_02_03_1_2_0_law1 (f : Nat → Bool) (g : Bool → String) : q_02_03_1_2_0 f g = fun x => g (f x) := rfl
#print axioms q_02_03_1_2_0_law1

-- q_02_03_2_0
noncomputable def q_02_03_2_0_0 (A D : Type) (g : A → A) (k : (A → A) → D) (f : A → A) : D := k (fun (x : A) => g (f x))
#print axioms q_02_03_2_0_0
theorem q_02_03_2_0_0_law1 (A D : Type) (g : A → A) (k : (A → A) → D) (f : A → A) : q_02_03_2_0_0 A D g k f = k (fun x => g (f x)) := rfl
#print axioms q_02_03_2_0_0_law1

-- q_02_03_2_1
noncomputable def q_02_03_2_1_0 (X Y Z W : Type) (g : Y → Z) (k : (X → Z) → W) (f : X → Y) : W := k (fun (x : X) => g (f x))
#print axioms q_02_03_2_1_0
theorem q_02_03_2_1_0_law1 (X Y Z W : Type) (g : Y → Z) (k : (X → Z) → W) (f : X → Y) : q_02_03_2_1_0 X Y Z W g k f = k (fun x => g (f x)) := rfl
#print axioms q_02_03_2_1_0_law1

-- q_02_03_2_2
noncomputable def q_02_03_2_2_0  : Nat := Q.atSeven (fun (x : Nat) => Nat.succ (Nat.succ x))
#print axioms q_02_03_2_2_0
theorem q_02_03_2_2_0_law0  : q_02_03_2_2_0 = 9 := rfl
#print axioms q_02_03_2_2_0_law0
theorem q_02_03_2_2_0_law1  : q_02_03_2_2_0 = Q.atSeven (fun x => Nat.succ (Nat.succ x)) := rfl
#print axioms q_02_03_2_2_0_law1

-- q_02_two_modes_1_0
noncomputable def q_02_two_modes_1_0_0 (A B C D : Type) (c : C) (k : (A → A) → (B → C) → D) : D := k (fun (x : A) => x) (fun (x₂ : B) => c)
#print axioms q_02_two_modes_1_0_0
theorem q_02_two_modes_1_0_0_law1 (A B C D : Type) (c : C) (k : (A → A) → (B → C) → D) : q_02_two_modes_1_0_0 A B C D c k = k (fun x => x) (fun _ => c) := rfl
#print axioms q_02_two_modes_1_0_0_law1

-- q_02_two_modes_1_1
noncomputable def q_02_two_modes_1_1_0 (s : String) (setup : (Nat → Nat) → (Bool → String) → Nat) : Nat := setup (fun (x : Nat) => x) (fun (x₂ : Bool) => s)
#print axioms q_02_two_modes_1_1_0
theorem q_02_two_modes_1_1_0_law1 (s : String) (setup : (Nat → Nat) → (Bool → String) → Nat) : q_02_two_modes_1_1_0 s setup = setup (fun x => x) (fun _ => s) := rfl
#print axioms q_02_two_modes_1_1_0_law1

-- q_02_two_modes_1_2
noncomputable def q_02_two_modes_1_2_0  : Nat := Q.sumAt (fun (x : Nat) => x) (fun (x₂ : Nat) => 12)
#print axioms q_02_two_modes_1_2_0
theorem q_02_two_modes_1_2_0_law0  : q_02_two_modes_1_2_0 = 17 := rfl
#print axioms q_02_two_modes_1_2_0_law0
theorem q_02_two_modes_1_2_0_law1  : q_02_two_modes_1_2_0 = Q.sumAt (fun x => x) (fun _ => 12) := rfl
#print axioms q_02_two_modes_1_2_0_law1

-- q_03_01_1_0
theorem q_03_01_1_0_0 (P Q : Prop) (hq : Q) (hp : P) : P ∧ Q := And.intro hp hq
#print axioms q_03_01_1_0_0

-- q_03_01_1_1
theorem q_03_01_1_1_0 (A B : Prop) (hb : B) (ha : A) : A ∧ B := And.intro ha hb
#print axioms q_03_01_1_1_0

-- q_03_elim_1_0
theorem q_03_elim_1_0_0 (P Q R : Prop) (h : P ∧ Q) (k : P → Q → R) : R := And.rec k h
#print axioms q_03_elim_1_0_0

-- q_03_elim_1_1
theorem q_03_elim_1_1_0 (A B C : Prop) (h : A ∧ B) (k : A → B → C) : C := And.rec k h
#print axioms q_03_elim_1_1_0

-- q_04_03_reverse_2_0
theorem q_04_03_reverse_2_0_0 (P Q R : Prop) (hr : R) (hq : Q) (hp : P) : P ∧ (Q ∧ R) := And.intro hp (And.intro hq hr)
#print axioms q_04_03_reverse_2_0_0

-- q_04_03_reverse_2_1
theorem q_04_03_reverse_2_1_0 (A B C : Prop) (hc : C) (hb : B) (ha : A) : A ∧ (B ∧ C) := And.intro ha (And.intro hb hc)
#print axioms q_04_03_reverse_2_1_0

-- q_03_project_1_0
theorem q_03_project_1_0_0 (P Q : Prop) (h : P ∧ Q) : P := And.rec (fun (h₃ : P) => fun (h₂ : Q) => h₃) h
#print axioms q_03_project_1_0_0

-- q_03_project_1_1
theorem q_03_project_1_1_0 (A B : Prop) (h : A ∧ B) : A := And.rec (fun (h₃ : A) => fun (h₂ : B) => h₃) h
#print axioms q_03_project_1_1_0

-- q_03_project_right_0
theorem q_03_project_right_0_0 (P Q : Prop) (h : P ∧ Q) : Q := And.rec (fun (h₃ : P) => fun (h₂ : Q) => h₂) h
#print axioms q_03_project_right_0_0

-- q_03_project_right_1
theorem q_03_project_right_1_0 (A B : Prop) (h : A ∧ B) : B := And.rec (fun (h₃ : A) => fun (h₂ : B) => h₂) h
#print axioms q_03_project_right_1_0

-- q_03_02_1_0
theorem q_03_02_1_0_0 (P Q : Prop) (h : P ∧ Q) : Q := q_03_project_right_0_0 _ _ h
#print axioms q_03_02_1_0_0
theorem q_03_02_1_0_1 (P Q : Prop) (h : P ∧ Q) : P := q_03_project_1_0_0 _ _ h
#print axioms q_03_02_1_0_1

-- q_03_02_1_1
theorem q_03_02_1_1_0 (A B : Prop) (h : A ∧ B) : B := q_03_project_right_0_0 _ _ h
#print axioms q_03_02_1_1_0
theorem q_03_02_1_1_1 (A B : Prop) (h : A ∧ B) : A := q_03_project_1_0_0 _ _ h
#print axioms q_03_02_1_1_1

-- q_03_02_share_0
theorem q_03_02_share_0_0 (P Q R : Prop) (h : (P ∧ Q) ∧ R) : P ∧ R := And.intro (q_03_project_1_0_0 _ _ (q_03_project_1_0_0 _ _ h)) (q_03_project_right_0_0 _ _ h)
#print axioms q_03_02_share_0_0
theorem q_03_02_share_0_1 (P Q R : Prop) (h : (P ∧ Q) ∧ R) : Q ∧ R := And.intro (q_03_project_right_0_0 _ _ (q_03_project_1_0_0 _ _ h)) (q_03_project_right_0_0 _ _ h)
#print axioms q_03_02_share_0_1

-- q_03_03_1_0
theorem q_03_03_1_0_0 (P Q : Prop) : P ∧ Q → Q ∧ P := fun (h : P ∧ Q) => And.intro (q_03_project_right_0_0 _ _ h) (q_03_project_1_0_0 _ _ h)
#print axioms q_03_03_1_0_0

-- q_03_03_1_1
theorem q_03_03_1_1_0 (A B : Prop) : A ∧ B → B ∧ A := fun (h : A ∧ B) => And.intro (q_03_project_right_0_0 _ _ h) (q_03_project_1_0_0 _ _ h)
#print axioms q_03_03_1_1_0

-- q_03_04_1_0
theorem q_03_04_1_0_0 (P Q : Prop) (hq : Q) : P ∨ Q := Or.inr hq
#print axioms q_03_04_1_0_0

-- q_03_04_1_1
theorem q_03_04_1_1_0 (A B : Prop) (hb : B) : A ∨ B := Or.inr hb
#print axioms q_03_04_1_1_0

-- q_03_04_2_0
theorem q_03_04_2_0_0 (P Q R : Prop) (hp : P) (f : (P ∨ Q) → R) : R := f (Or.inl hp)
#print axioms q_03_04_2_0_0

-- q_03_04_2_1
theorem q_03_04_2_1_0 (A B C : Prop) (ha : A) (f : (A ∨ B) → C) : C := f (Or.inl ha)
#print axioms q_03_04_2_1_0

-- q_03_04_3_0
theorem q_03_04_3_0_0 (P Q R : Prop) (h : P ∧ Q) : Q ∨ R := Or.inl (q_03_project_right_0_0 _ _ h)
#print axioms q_03_04_3_0_0
theorem q_03_04_3_0_alt_0 (P Q R : Prop) (h : P ∧ Q) : Q ∨ R := Or.inl (q_03_project_1_0_0 _ _ (q_03_03_1_0_0 _ _ h))
#print axioms q_03_04_3_0_alt_0

-- q_03_04_3_1
theorem q_03_04_3_1_0 (A B C : Prop) (h : A ∧ B) : B ∨ C := Or.inl (q_03_project_right_0_0 _ _ h)
#print axioms q_03_04_3_1_0
theorem q_03_04_3_1_alt_0 (A B C : Prop) (h : A ∧ B) : B ∨ C := Or.inl (q_03_project_1_0_0 _ _ (q_03_03_1_0_0 _ _ h))
#print axioms q_03_04_3_1_alt_0

-- q_03_06_chain_0
theorem q_03_06_chain_0_0 (P Q R : Prop) : P ∧ ((Q → R) ∧ (P → Q)) → P ∧ R := fun (h : P ∧ (Q → R) ∧ (P → Q)) => And.intro (q_03_project_1_0_0 _ _ h) (q_03_project_1_0_0 _ _ (q_03_project_right_0_0 _ _ h) (q_03_project_right_0_0 _ _ (q_03_project_right_0_0 _ _ h) (q_03_project_1_0_0 _ _ h)))
#print axioms q_03_06_chain_0_0

-- q_03_cases_1_0
theorem q_03_cases_1_0_0 (P Q R : Prop) (f : P → R) (gq : Q → R) : P ∨ Q → R := (fun z₀ => Or.elim z₀ f gq)
#print axioms q_03_cases_1_0_0

-- q_03_cases_1_1
theorem q_03_cases_1_1_0 (U V W : Prop) (fn : U → W) (gq : V → W) : U ∨ V → W := (fun z₀ => Or.elim z₀ fn gq)
#print axioms q_03_cases_1_1_0

-- q_03_cases_2_0
theorem q_03_cases_2_0_0 (P Q R : Prop) (h : Q ∨ P) (f : P → R) (gq : Q → R) : R := (fun z₀ => Or.elim z₀ gq f) h
#print axioms q_03_cases_2_0_0

-- q_03_cases_2_1
theorem q_03_cases_2_1_0 (U V W : Prop) (h : V ∨ U) (fn : U → W) (gq : V → W) : W := (fun z₀ => Or.elim z₀ gq fn) h
#print axioms q_03_cases_2_1_0

-- q_03_false_1_0
theorem q_03_false_1_0_0 (P Q R : Prop) (h : P) : P ∧ True := And.intro h True.intro
#print axioms q_03_false_1_0_0

-- q_03_false_1_1
theorem q_03_false_1_1_0 (U V W : Prop) (h : U) : U ∧ True := And.intro h True.intro
#print axioms q_03_false_1_1_0

-- q_03_false_2_0
theorem q_03_false_2_0_0 (P Q R : Prop) : False → P := fun (h : False) => False.elim h
#print axioms q_03_false_2_0_0

-- q_03_false_2_1
theorem q_03_false_2_1_0 (U V W : Prop) : False → U := fun (h : False) => False.elim h
#print axioms q_03_false_2_1_0

-- q_03_neg_warmup_0
theorem q_03_neg_warmup_0_0 (P Q R : Prop) (hp : P) (hn : P → False) : False := hn hp
#print axioms q_03_neg_warmup_0_0

-- q_03_neg_warmup_1
theorem q_03_neg_warmup_1_0 (U V W : Prop) (hp : U) (hn : U → False) : False := hn hp
#print axioms q_03_neg_warmup_1_0

-- q_03_neg_explode_0
theorem q_03_neg_explode_0_0 (P Q R : Prop) (hp : P) (hn : P → False) : Q := False.elim (hn hp)
#print axioms q_03_neg_explode_0_0

-- q_03_neg_explode_1
theorem q_03_neg_explode_1_0 (U V W : Prop) (hp : U) (hn : U → False) : V := False.elim (hn hp)
#print axioms q_03_neg_explode_1_0

-- q_03_neg_1_0
theorem q_03_neg_1_0_0 (P Q R : Prop) (h : P ∧ (P → False)) : False := q_03_project_right_0_0 _ _ h (q_03_project_1_0_0 _ _ h)
#print axioms q_03_neg_1_0_0

-- q_03_neg_1_1
theorem q_03_neg_1_1_0 (U V W : Prop) (h : U ∧ (U → False)) : False := q_03_project_right_0_0 _ _ h (q_03_project_1_0_0 _ _ h)
#print axioms q_03_neg_1_1_0

-- q_03_contra_1_0
theorem q_03_contra_1_0_0 (P Q R : Prop) (f : P → Q) (nq : Q → False) : P → False := fun (h : P) => nq (f h)
#print axioms q_03_contra_1_0_0

-- q_03_contra_1_1
theorem q_03_contra_1_1_0 (U V W : Prop) (fn : U → V) (nq : V → False) : U → False := fun (h : U) => nq (fn h)
#print axioms q_03_contra_1_1_0

-- q_03_contra_conflict_0
theorem q_03_contra_conflict_0_0 (P Q R : Prop) (f : P → Q) (g : P → R) (h : R ∧ Q → False) : P → False := fun (h₂ : P) => h (And.intro (g h₂) (f h₂))
#print axioms q_03_contra_conflict_0_0

-- q_03_iff_warmup_0
theorem q_03_iff_warmup_0_0 (P : Prop) : P → P ∧ P := fun (h : P) => And.intro h h
#print axioms q_03_iff_warmup_0_0

-- q_03_iff_1_0
theorem q_03_iff_1_0_0 (P Q R : Prop) : (P ∧ P → P) ∧ (P → P ∧ P) := And.intro (fun (h : P ∧ P) => q_03_project_1_0_0 _ _ h) (fun (h₂ : P) => And.intro h₂ h₂)
#print axioms q_03_iff_1_0_0

-- q_03_iff_1_1
theorem q_03_iff_1_1_0 (U V W : Prop) : (U ∧ U → U) ∧ (U → U ∧ U) := And.intro (fun (h : U ∧ U) => q_03_project_1_0_0 _ _ h) (fun (h₂ : U) => And.intro h₂ h₂)
#print axioms q_03_iff_1_1_0

-- q_03_mirror_1_0
theorem q_03_mirror_1_0_0 (P : Prop) : P ∨ P → P := (fun z₀ => Or.elim z₀ (fun (h : P) => h) (fun (h₂ : P) => h₂))
#print axioms q_03_mirror_1_0_0

-- q_03_mirror_1_1
theorem q_03_mirror_1_1_0 (U : Prop) : U ∨ U → U := (fun z₀ => Or.elim z₀ (fun (h : U) => h) (fun (h₂ : U) => h₂))
#print axioms q_03_mirror_1_1_0

-- q_03_mirror_2_0
theorem q_03_mirror_2_0_0 (P Q : Prop) : P ∨ Q → Q ∨ P := (fun z₀ => Or.elim z₀ (fun (h : P) => Or.inr h) (fun (h₂ : Q) => Or.inl h₂))
#print axioms q_03_mirror_2_0_0

-- q_03_mirror_2_1
theorem q_03_mirror_2_1_0 (U V : Prop) : U ∨ V → V ∨ U := (fun z₀ => Or.elim z₀ (fun (h : U) => Or.inr h) (fun (h₂ : V) => Or.inl h₂))
#print axioms q_03_mirror_2_1_0

-- q_03_morgan_1_0
theorem q_03_morgan_1_0_0 (P Q R : Prop) (h : P ∨ Q → False) : (P → False) ∧ (Q → False) := And.intro (fun (h₂ : P) => h (Or.inl h₂)) (fun (h₃ : Q) => h (Or.inr h₃))
#print axioms q_03_morgan_1_0_0

-- q_03_morgan_1_1
theorem q_03_morgan_1_1_0 (U V W : Prop) (h : U ∨ V → False) : (U → False) ∧ (V → False) := And.intro (fun (h₂ : U) => h (Or.inl h₂)) (fun (h₃ : V) => h (Or.inr h₃))
#print axioms q_03_morgan_1_1_0

-- q_03_morgan_2_0
theorem q_03_morgan_2_0_0 (P Q R : Prop) (h : (P → False) ∧ (Q → False)) : P ∨ Q → False := (fun z₀ => Or.elim z₀ (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ h))
#print axioms q_03_morgan_2_0_0

-- q_03_morgan_2_1
theorem q_03_morgan_2_1_0 (U V W : Prop) (h : (U → False) ∧ (V → False)) : U ∨ V → False := (fun z₀ => Or.elim z₀ (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ h))
#print axioms q_03_morgan_2_1_0

-- q_04_01_1_0
theorem q_04_01_1_0_0 (P : Nat → Prop) (h : ∀ x : Nat, P x) (m : Nat) (n : Nat) : P n := h n
#print axioms q_04_01_1_0_0

-- q_04_01_1_1
theorem q_04_01_1_1_0 (P : Bool → Prop) (h : ∀ x : Bool, P x) (a : Bool) (b : Bool) : P b := h b
#print axioms q_04_01_1_1_0

-- q_04_02_1_0
theorem q_04_02_1_0_0 (P : Nat → Prop) (m : Nat) (n : Nat) (hn : P n) : ∃ x : Nat, P x := Exists.intro n hn
#print axioms q_04_02_1_0_0

-- q_04_02_1_1
theorem q_04_02_1_1_0 (P : Bool → Prop) (a : Bool) (b : Bool) (hb : P b) : ∃ x : Bool, P x := Exists.intro b hb
#print axioms q_04_02_1_1_0

-- q_04_03_1_0
theorem q_04_03_1_0_0  : ∀ x : Nat, x = x := fun (x : Nat) => Eq.refl x
#print axioms q_04_03_1_0_0

-- q_04_03_1_1
theorem q_04_03_1_1_0  : ∀ b : Bool, b = b := fun (x : Bool) => Eq.refl x
#print axioms q_04_03_1_1_0

-- q_04_03_2_0
theorem q_04_03_2_0_0 (A : Type) (R : A → A → Prop) (h : ∀ x : A, ∀ y : A, R x y) : ∀ y : A, ∀ x : A, R x y := fun (x : A) => fun (x₂ : A) => h x₂ x
#print axioms q_04_03_2_0_0

-- q_04_03_2_1
theorem q_04_03_2_1_0 (D : Type) (T : D → D → Prop) (h : ∀ u : D, ∀ v : D, T u v) : ∀ v : D, ∀ u : D, T u v := fun (x : D) => fun (x₂ : D) => h x₂ x
#print axioms q_04_03_2_1_0

-- q_04_06_1_0
theorem q_04_06_1_0_0  : ∀ x : Nat, ∃ y : Nat, x = y := fun (x : Nat) => Exists.intro x (Eq.refl x)
#print axioms q_04_06_1_0_0

-- q_04_06_1_1
theorem q_04_06_1_1_0  : ∀ a : Bool, ∃ b : Bool, a = b := fun (x : Bool) => Exists.intro x (Eq.refl x)
#print axioms q_04_06_1_1_0

-- q_04_06_dependent_0
theorem q_04_06_dependent_0_0 (A : Type) (P : A → Prop) (allP : ∀ z : A, P z) : ∀ x : A, ∃ y : A, x = y ∧ P y := fun (x : A) => Exists.intro x (And.intro (Eq.refl x) (allP x))
#print axioms q_04_06_dependent_0_0

-- q_04_open_1_0
theorem q_04_open_1_0_0 (A : Type) (P : A → Prop) (R : Prop) (e : ∃ x : A, P x) (rule : ∀ x : A, P x → R) : R := Exists.elim e rule
#print axioms q_04_open_1_0_0

-- q_04_open_1_1
theorem q_04_open_1_1_0 (D : Type) (U : D → Prop) (W : Prop) (e : ∃ u : D, U u) (rule : ∀ u : D, U u → W) : W := Exists.elim e rule
#print axioms q_04_open_1_1_0

-- q_04_none_1_0
theorem q_04_none_1_0_0 (A : Type) (P : A → Prop) (R : Prop) (h : (∃ x : A, P x) → False) : ∀ x : A, P x → False := fun (x : A) => fun (h₂ : P x) => h (Exists.intro x h₂)
#print axioms q_04_none_1_0_0

-- q_04_none_1_1
theorem q_04_none_1_1_0 (D : Type) (U : D → Prop) (W : Prop) (h : (∃ u : D, U u) → False) : ∀ u : D, U u → False := fun (x : D) => fun (h₂ : U x) => h (Exists.intro x h₂)
#print axioms q_04_none_1_1_0

-- q_04_none_2_0
theorem q_04_none_2_0_0 (A : Type) (P : A → Prop) (R : Prop) (h : ∀ x : A, P x → False) : (∃ x : A, P x) → False := fun (h₂ : ∃ x : A, P x) => Exists.elim h₂ h
#print axioms q_04_none_2_0_0

-- q_04_none_2_1
theorem q_04_none_2_1_0 (D : Type) (U : D → Prop) (W : Prop) (h : ∀ u : D, U u → False) : (∃ u : D, U u) → False := fun (h₂ : ∃ u : D, U u) => Exists.elim h₂ h
#print axioms q_04_none_2_1_0

-- q_04_carry_1_0
theorem q_04_carry_1_0_0 (A : Type) (P Q : A → Prop) (e : ∃ x : A, P x) (f : ∀ x : A, P x → Q x) : ∃ x : A, Q x := Exists.elim e (fun (x : A) => fun (h : P x) => Exists.intro x (f x h))
#print axioms q_04_carry_1_0_0

-- q_04_carry_1_1
theorem q_04_carry_1_1_0 (D : Type) (U V : D → Prop) (e : ∃ u : D, U u) (fn : ∀ u : D, U u → V u) : ∃ u : D, V u := Exists.elim e (fun (x : D) => fun (h : U x) => Exists.intro x (fn x h))
#print axioms q_04_carry_1_1_0

-- q_05_refl_1_0
theorem q_05_refl_1_0_0 (A : Type) (a : A) : a = a := Eq.refl a
#print axioms q_05_refl_1_0_0

-- q_05_refl_1_1
theorem q_05_refl_1_1_0 (A : Type) (b : A) : b = b := Eq.refl b
#print axioms q_05_refl_1_1_0

-- q_05_refl_2_0
theorem q_05_refl_2_0_0 (P : Prop) : P = P := Eq.refl P
#print axioms q_05_refl_2_0_0

-- q_05_refl_2_1
theorem q_05_refl_2_1_0 (Q : Prop) : Q = Q := Eq.refl Q
#print axioms q_05_refl_2_1_0

-- q_05_refl_3_0
theorem q_05_refl_3_0_0 (A B : Type) (a : A) (f : A → B) : f a = f a := Eq.refl (f a)
#print axioms q_05_refl_3_0_0

-- q_05_refl_3_1
theorem q_05_refl_3_1_0 (A B : Type) (b : A) (g : A → B) : g b = g b := Eq.refl (g b)
#print axioms q_05_refl_3_1_0

-- q_05_subst_1_0
theorem q_05_subst_1_0_0 (A : Type) (x y : A) (P : A → Prop) (h : x = y) (u : P x) : P y := Eq.rec (motive := fun w _ => P w) u h
#print axioms q_05_subst_1_0_0

-- q_05_subst_1_1
theorem q_05_subst_1_1_0 (A : Type) (a b : A) (S : A → Prop) (h : a = b) (u : S a) : S b := Eq.rec (motive := fun w _ => S w) u h
#print axioms q_05_subst_1_1_0

-- q_05_symm_1_0
theorem q_05_symm_1_0_0 (A : Type) (x : A) (y : A) (h : x = y) : y = x := Eq.rec (motive := fun w _ => w = x) (Eq.refl x) h
#print axioms q_05_symm_1_0_0

-- q_05_symm_1_1
theorem q_05_symm_1_1_0 (A : Type) (a : A) (b : A) (h : a = b) : b = a := Eq.rec (motive := fun w _ => w = a) (Eq.refl a) h
#print axioms q_05_symm_1_1_0

-- q_05_trans_1_0
theorem q_05_trans_1_0_0 (A : Type) (x y z : A) (h : x = y) (k : y = z) : x = z := Eq.rec (motive := fun w _ => x = w) h k
#print axioms q_05_trans_1_0_0

-- q_05_trans_1_1
theorem q_05_trans_1_1_0 (A : Type) (a b c : A) (h : a = b) (k : b = c) : a = c := Eq.rec (motive := fun w _ => a = w) h k
#print axioms q_05_trans_1_1_0

-- q_04_04_2_0
theorem q_04_04_2_0_0 (x y z : Nat) (h : x = y) (k : z = y) : x = z := q_05_trans_1_0_0 _ _ _ _ h (q_05_symm_1_0_0 _ _ _ k)
#print axioms q_04_04_2_0_0

-- q_04_04_2_1
theorem q_04_04_2_1_0 (a b c : Bool) (h : a = b) (k : c = b) : a = c := q_05_trans_1_0_0 _ _ _ _ h (q_05_symm_1_0_0 _ _ _ k)
#print axioms q_04_04_2_1_0

-- q_04_04_bridge_0
theorem q_04_04_bridge_0_0 (A : Type) (a b c d : A) (h : c = b) (k : d = c) (l : a = b) : a = d := q_05_trans_1_0_0 _ _ _ _ l (q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ k h))
#print axioms q_04_04_bridge_0_0
theorem q_04_04_bridge_0_1 (A : Type) (a b c d : A) (h : c = b) (k : d = c) (l : a = b) : d = b := q_05_trans_1_0_0 _ _ _ _ k h
#print axioms q_04_04_bridge_0_1

-- q_05_congr_1_0
theorem q_05_congr_1_0_0 (A B : Type) (y : A) (f : A → B) (x : A) (h : x = y) : f x = f y := Eq.rec (motive := fun w _ => f x = f w) (Eq.refl (f x)) h
#print axioms q_05_congr_1_0_0

-- q_05_congr_1_1
theorem q_05_congr_1_1_0 (A B : Type) (b : A) (g : A → B) (a : A) (h : a = b) : g a = g b := Eq.rec (motive := fun w _ => g a = g w) (Eq.refl (g a)) h
#print axioms q_05_congr_1_1_0

-- q_05_chain_1_0
theorem q_05_chain_1_0_0 (A B : Type) (x y z : A) (f : A → B) (h : x = y) (k : z = y) : f x = f z := q_05_congr_1_0_0 _ _ _ f _ (q_05_trans_1_0_0 _ _ _ _ h (q_05_symm_1_0_0 _ _ _ k))
#print axioms q_05_chain_1_0_0

-- q_05_chain_1_1
theorem q_05_chain_1_1_0 (A B : Type) (a b c : A) (g : A → B) (h : a = b) (k : c = b) : g a = g c := q_05_congr_1_0_0 _ _ _ g _ (q_05_trans_1_0_0 _ _ _ _ h (q_05_symm_1_0_0 _ _ _ k))
#print axioms q_05_chain_1_1_0

-- q_05_chain_agreement_0
theorem q_05_chain_agreement_0_0 (A B : Type) (a b c : A) (f : A → B) (g : A → B) (hab : a = b) (hcb : c = b) (agree : f b = g b) : f a = g c := q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ f _ hab) (q_05_trans_1_0_0 _ _ _ _ agree (q_05_symm_1_0_0 _ _ _ (q_05_congr_1_0_0 _ _ _ g _ hcb)))
#print axioms q_05_chain_agreement_0_0

-- q_05_def_1_0
theorem q_05_def_1_0_0 (A B : Type) (a : A) : id a = a := Eq.refl a
#print axioms q_05_def_1_0_0

-- q_05_def_1_1
theorem q_05_def_1_1_0 (D E : Type) (d : D) : id d = d := Eq.refl d
#print axioms q_05_def_1_1_0

-- q_05_def_2_0
theorem q_05_def_2_0_0 (A B : Type) (a : A) (b : A) (h : a = b) : id b = a := q_05_symm_1_0_0 _ _ _ h
#print axioms q_05_def_2_0_0

-- q_05_def_2_1
theorem q_05_def_2_1_0 (D E : Type) (d : D) (e : D) (h : d = e) : id e = d := q_05_symm_1_0_0 _ _ _ h
#print axioms q_05_def_2_1_0

-- q_05_places_1_0
theorem q_05_places_1_0_0 (A : Type) (R : A → A → Prop) (x y : A) (e : x = y) (h : R x x) : R y x := Eq.rec (motive := fun w _ => R w x) h e
#print axioms q_05_places_1_0_0

-- q_05_places_1_1
theorem q_05_places_1_1_0 (D : Type) (W : D → D → Prop) (u v : D) (e : u = v) (h : W u u) : W v u := Eq.rec (motive := fun w _ => W w u) h e
#print axioms q_05_places_1_1_0

-- q_05_places_2_0
theorem q_05_places_2_0_0 (A : Type) (R : A → A → Prop) (x y : A) (e : x = y) (h : R x x) : R x y ∧ R y x := And.intro (Eq.rec (motive := fun w _ => R x w) h e) (Eq.rec (motive := fun w _ => R w x) h e)
#print axioms q_05_places_2_0_0

-- q_05_places_2_1
theorem q_05_places_2_1_0 (D : Type) (W : D → D → Prop) (u v : D) (e : u = v) (h : W u u) : W u v ∧ W v u := And.intro (Eq.rec (motive := fun w _ => W u w) h e) (Eq.rec (motive := fun w _ => W w u) h e)
#print axioms q_05_places_2_1_0

-- q_05_counter_1_0
theorem q_05_counter_1_0_0  : (∃ y : Bool, ∀ x : Bool, x = y) → False := fun (h : ∃ y : Bool, ∀ x : Bool, x = y) => Exists.elim h (fun (x₂ : Bool) => fun (h₂ : ∀ x : Bool, x = x₂) => Bool.noConfusion (q_05_trans_1_0_0 _ _ _ _ (h₂ true) (q_05_symm_1_0_0 _ _ _ (h₂ false))))
#print axioms q_05_counter_1_0_0

-- q_05_counter_1_1
theorem q_05_counter_1_1_0  : (∃ v : Bool, ∀ u : Bool, u = v) → False := fun (h : ∃ v : Bool, ∀ u : Bool, u = v) => Exists.elim h (fun (x₂ : Bool) => fun (h₂ : ∀ u : Bool, u = x₂) => Bool.noConfusion (q_05_trans_1_0_0 _ _ _ _ (h₂ true) (q_05_symm_1_0_0 _ _ _ (h₂ false))))
#print axioms q_05_counter_1_1_0

-- q_08_conflict_1_0
theorem q_08_conflict_1_0_0 (P Q R : Prop) (nn : (P → False) → False) (np : P → False) : False := nn np
#print axioms q_08_conflict_1_0_0

-- q_08_conflict_1_1
theorem q_08_conflict_1_1_0 (U V W : Prop) (nn : (U → False) → False) (np : U → False) : False := nn np
#print axioms q_08_conflict_1_1_0

-- q_08_conflict_intro_0
theorem q_08_conflict_intro_0_0 (P Q R : Prop) (hp : P) : (P → False) → False := fun (h : P → False) => h hp
#print axioms q_08_conflict_intro_0_0

-- q_08_conflict_intro_1
theorem q_08_conflict_intro_1_0 (U V W : Prop) (hp : U) : (U → False) → False := fun (h : U → False) => h hp
#print axioms q_08_conflict_intro_1_0

-- q_08_branch_branches_0
theorem q_08_branch_branches_0_0 (P Q : Prop) (hnn : (P → False) → False) (hq : Q → P → False) (casesPQ : P ∨ Q) : P := (fun z₀ => Or.elim z₀ (fun (h : P) => h) (fun (h₂ : Q) => False.elim (hnn (hq h₂)))) casesPQ
#print axioms q_08_branch_branches_0_0

-- q_08_em_1_0
theorem q_08_em_1_0_0 (P Q R : Prop) : P ∨ (P → False) := Classical.em (P)
#print axioms q_08_em_1_0_0

-- q_08_em_1_1
theorem q_08_em_1_1_0 (U V W : Prop) : U ∨ (U → False) := Classical.em (U)
#print axioms q_08_em_1_1_0

-- q_08_em_cases_0
theorem q_08_em_cases_0_0 (P Q R : Prop) (f : P → Q) (g : (P → False) → Q) : Q := (fun z₀ => Or.elim z₀ f g) (Classical.em (P))
#print axioms q_08_em_cases_0_0

-- q_08_em_cases_1
theorem q_08_em_cases_1_0 (U V W : Prop) (fn : U → V) (g : (U → False) → V) : V := (fun z₀ => Or.elim z₀ fn g) (Classical.em (U))
#print axioms q_08_em_cases_1_0

-- q_08_dne_1_0
theorem q_08_dne_1_0_0 (P Q R : Prop) (nn : (P → False) → False) : P := (fun z₀ => Or.elim z₀ (fun (h : P) => h) (fun (h₂ : P → False) => False.elim (nn h₂))) (Classical.em (P))
#print axioms q_08_dne_1_0_0

-- q_08_dne_1_1
theorem q_08_dne_1_1_0 (U V W : Prop) (nn : (U → False) → False) : U := (fun z₀ => Or.elim z₀ (fun (h : U) => h) (fun (h₂ : U → False) => False.elim (nn h₂))) (Classical.em (U))
#print axioms q_08_dne_1_1_0

-- q_08_refute_1_0
theorem q_08_refute_1_0_0 (P Q R : Prop) (f : (P → False) → Q) (nq : Q → False) : P := (fun z₀ => Or.elim z₀ (fun (h : P) => h) (fun (h₂ : P → False) => False.elim (nq (f h₂)))) (Classical.em (P))
#print axioms q_08_refute_1_0_0
theorem q_08_refute_1_0_alt_0 (P Q R : Prop) (f : (P → False) → Q) (nq : Q → False) : P := q_08_dne_1_0_0 _ False False (q_03_contra_1_0_0 _ _ False f nq)
#print axioms q_08_refute_1_0_alt_0

-- q_08_refute_1_1
theorem q_08_refute_1_1_0 (U V W : Prop) (fn : (U → False) → V) (nq : V → False) : U := (fun z₀ => Or.elim z₀ (fun (h : U) => h) (fun (h₂ : U → False) => False.elim (nq (fn h₂)))) (Classical.em (U))
#print axioms q_08_refute_1_1_0
theorem q_08_refute_1_1_alt_0 (U V W : Prop) (fn : (U → False) → V) (nq : V → False) : U := q_08_dne_1_0_0 _ False False (q_03_contra_1_0_0 _ _ False fn nq)
#print axioms q_08_refute_1_1_alt_0

-- q_08_deny_1_0
theorem q_08_deny_1_0_0 (P Q R : Prop) (deny : (P ∨ (P → False)) → False) : P → False := fun (h : P) => deny (Or.inl h)
#print axioms q_08_deny_1_0_0

-- q_08_deny_1_1
theorem q_08_deny_1_1_0 (U V W : Prop) (deny : (U ∨ (U → False)) → False) : U → False := fun (h : U) => deny (Or.inl h)
#print axioms q_08_deny_1_1_0

-- q_08_deny_block_0
theorem q_08_deny_block_0_0 (P Q R : Prop) (deny : (P ∨ Q) → False) (rule : R → Q) : R → False := fun (h : R) => deny (Or.inr (rule h))
#print axioms q_08_deny_block_0_0

-- q_08_equivalence_1_0
theorem q_08_equivalence_1_0_0 (P Q R : Prop) : ((P ∨ (P → False)) → False) → False := fun (h : P ∨ (P → False) → False) => h (Or.inr (fun (h₂ : P) => h (Or.inl h₂)))
#print axioms q_08_equivalence_1_0_0

-- q_08_equivalence_1_1
theorem q_08_equivalence_1_1_0 (U V W : Prop) : ((U ∨ (U → False)) → False) → False := fun (h : U ∨ (U → False) → False) => h (Or.inr (fun (h₂ : U) => h (Or.inl h₂)))
#print axioms q_08_equivalence_1_1_0

-- q_08_morgan_1_0
theorem q_08_morgan_1_0_0 (P Q R : Prop) (h : P ∧ Q → False) : (P → False) ∨ (Q → False) := (fun z₀ => Or.elim z₀ (fun (h₂ : P) => Or.inr (fun (h₃ : Q) => h (And.intro h₂ h₃))) (fun (h₄ : P → False) => Or.inl h₄)) (Classical.em (P))
#print axioms q_08_morgan_1_0_0

-- q_08_morgan_1_1
theorem q_08_morgan_1_1_0 (U V W : Prop) (h : U ∧ V → False) : (U → False) ∨ (V → False) := (fun z₀ => Or.elim z₀ (fun (h₂ : U) => Or.inr (fun (h₃ : V) => h (And.intro h₂ h₃))) (fun (h₄ : U → False) => Or.inl h₄)) (Classical.em (U))
#print axioms q_08_morgan_1_1_0

-- q_09_member_subset_0
theorem q_09_member_subset_0_0 (A : Type) (S T U : A → Prop) (tu : ∀ x : A, T x → U x) (st : ∀ x : A, S x → T x) : ∀ x : A, S x → U x := fun (x : A) => fun (h : S x) => tu x (st x h)
#print axioms q_09_member_subset_0_0

-- q_09_meet_warmup_0
theorem q_09_meet_warmup_0_0 (A : Type) (S T : A → Prop) : ∀ x : A, S x ∧ T x → S x := fun (x : A) => fun (h : S x ∧ T x) => q_03_project_1_0_0 _ _ h
#print axioms q_09_meet_warmup_0_0

-- q_09_meet_distribute_0
theorem q_09_meet_distribute_0_0 (A : Type) (S T U : A → Prop) : ∀ x : A, (S x ∧ T x) ∨ (U x ∧ S x) → S x := fun (x : A) => fun (h : S x ∧ T x ∨ U x ∧ S x) => (fun z₀ => Or.elim z₀ (fun (h₂ : S x ∧ T x) => q_03_project_1_0_0 _ _ h₂) (fun (h₃ : U x ∧ S x) => q_03_project_right_0_0 _ _ h₃)) h
#print axioms q_09_meet_distribute_0_0

-- q_06_inj_1_0
theorem q_06_inj_1_0_0 (A : Type) : ∀ x : A, ∀ y : A, id x = id y → x = y := fun (x : A) => fun (x₂ : A) => fun (h : x = x₂) => h
#print axioms q_06_inj_1_0_0

-- q_06_inj_1_1
theorem q_06_inj_1_1_0 (D : Type) : ∀ u : D, ∀ v : D, id u = id v → u = v := fun (x : D) => fun (x₂ : D) => fun (h : x = x₂) => h
#print axioms q_06_inj_1_1_0

-- q_06_inj_onto_0
theorem q_06_inj_onto_0_0 (A : Type) : ∀ y : A, ∃ x : A, id x = y := fun (x : A) => Exists.intro x (Eq.refl x)
#print axioms q_06_inj_onto_0_0

-- q_06_inj_onto_1
theorem q_06_inj_onto_1_0 (D : Type) : ∀ v : D, ∃ u : D, id u = v := fun (x : D) => Exists.intro x (Eq.refl x)
#print axioms q_06_inj_onto_1_0

-- q_06_inj_cancel_0
theorem q_06_inj_cancel_0_0 (A B C : Type) (f : A → B) (g : B → C) (inj : ∀ x : A, ∀ y : A, g (f x) = g (f y) → x = y) : ∀ x : A, ∀ y : A, f x = f y → x = y := fun (x : A) => fun (x₂ : A) => fun (h : f x = f x₂) => inj x x₂ (q_05_congr_1_0_0 _ _ _ g _ h)
#print axioms q_06_inj_cancel_0_0

-- q_06_embed_1_0
theorem q_06_embed_1_0_0 (A B : Type) (f : A → B) (x y : A) (g : B → A) (e : f x = f y) (h : g (f x) = x) (k : g (f y) = y) : x = y := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ h) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ g _ e) k)
#print axioms q_06_embed_1_0_0

-- q_06_embed_1_1
theorem q_06_embed_1_1_0 (D E : Type) (fn : D → E) (u v : D) (g : E → D) (e : fn u = fn v) (h : g (fn u) = u) (k : g (fn v) = v) : u = v := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ h) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ g _ e) k)
#print axioms q_06_embed_1_1_0

-- q_09_relation_1_0
theorem q_09_relation_1_0_0 (A B : Type) (y z : A) (f : A → B) (x : A) (e : f x = f y) (k : f y = f z) : f x = f x := Eq.refl (f x)
#print axioms q_09_relation_1_0_0
theorem q_09_relation_1_0_1 (A B : Type) (y z : A) (f : A → B) (x : A) (e : f x = f y) (k : f y = f z) : f y = f x := q_05_symm_1_0_0 _ _ _ e
#print axioms q_09_relation_1_0_1
theorem q_09_relation_1_0_2 (A B : Type) (y z : A) (f : A → B) (x : A) (e : f x = f y) (k : f y = f z) : f x = f z := q_05_trans_1_0_0 _ _ _ _ e k
#print axioms q_09_relation_1_0_2

-- q_09_relation_1_1
theorem q_09_relation_1_1_0 (D E : Type) (v w : D) (fn : D → E) (u : D) (e : fn u = fn v) (k : fn v = fn w) : fn u = fn u := Eq.refl (fn u)
#print axioms q_09_relation_1_1_0
theorem q_09_relation_1_1_1 (D E : Type) (v w : D) (fn : D → E) (u : D) (e : fn u = fn v) (k : fn v = fn w) : fn v = fn u := q_05_symm_1_0_0 _ _ _ e
#print axioms q_09_relation_1_1_1
theorem q_09_relation_1_1_2 (D E : Type) (v w : D) (fn : D → E) (u : D) (e : fn u = fn v) (k : fn v = fn w) : fn u = fn w := q_05_trans_1_0_0 _ _ _ _ e k
#print axioms q_09_relation_1_1_2

-- q_09_quot_warmup_0
theorem q_09_quot_warmup_0_0 (A B : Type) (R : A → A → Prop) (f : A → B) (x y : A) (h : R x y) (rule : ∀ u : A, ∀ v : A, R u v → f v = f u) : f x = f y := q_05_symm_1_0_0 _ _ _ (rule x y h)
#print axioms q_09_quot_warmup_0_0

-- q_09_quot_1_0
theorem q_09_quot_1_0_0 (A B : Type) (R : A → A → Prop) (f : A → B) (h : ∀ x : A, ∀ y : A, R x y → f y = f x) : ∀ x : A, ∀ y : A, R x y → f x = f y := fun (x : A) => fun (x₂ : A) => fun (h₂ : R x x₂) => q_05_symm_1_0_0 _ _ _ (h x x₂ h₂)
#print axioms q_09_quot_1_0_0

-- q_09_quot_1_1
theorem q_09_quot_1_1_0 (D E : Type) (W : D → D → Prop) (fn : D → E) (h : ∀ u : D, ∀ v : D, W u v → fn v = fn u) : ∀ u : D, ∀ v : D, W u v → fn u = fn v := fun (x : D) => fun (x₂ : D) => fun (h₂ : W x x₂) => q_05_symm_1_0_0 _ _ _ (h x x₂ h₂)
#print axioms q_09_quot_1_1_0

-- q_09_quot_2_0
noncomputable def q_09_quot_2_0_0 (A B : Type) (R : A → A → Prop) (f : A → B) (ok : ∀ x : A, ∀ y : A, R x y → f x = f y) : Quot R → B := Quot.lift f ok
#print axioms q_09_quot_2_0_0
theorem q_09_quot_2_0_0_law1 (A B : Type) (R : A → A → Prop) (f : A → B) (ok : ∀ x : A, ∀ y : A, R x y → f x = f y) : ∀ x : A, q_09_quot_2_0_0 A B R f ok (Quot.mk R x) = f x := fun _ => rfl
#print axioms q_09_quot_2_0_0_law1

-- q_09_quot_2_1
noncomputable def q_09_quot_2_1_0 (D E : Type) (W : D → D → Prop) (fn : D → E) (ok : ∀ u : D, ∀ v : D, W u v → fn u = fn v) : Quot W → E := Quot.lift fn ok
#print axioms q_09_quot_2_1_0
theorem q_09_quot_2_1_0_law1 (D E : Type) (W : D → D → Prop) (fn : D → E) (ok : ∀ u : D, ∀ v : D, W u v → fn u = fn v) : ∀ x : D, q_09_quot_2_1_0 D E W fn ok (Quot.mk W x) = fn x := fun _ => rfl
#print axioms q_09_quot_2_1_0_law1

-- q_09_distinguish_1_0
theorem q_09_distinguish_1_0_0 (R : Bool → Bool → Prop) (r : R true false) : (∀ x : Bool, ∀ y : Bool, R x y → x = y) → False := fun (h : ∀ x : Bool, ∀ y : Bool, R x y → x = y) => Bool.noConfusion (h true false r)
#print axioms q_09_distinguish_1_0_0

-- q_09_final_1_0
theorem q_09_final_1_0_0 (A B : Type) (R : A → A → Prop) (f : A → B) (C : Type) (k : B → C) (h : ∀ x : A, ∀ y : A, R x y → f x = f y) : ∀ x : A, ∀ y : A, R x y → k (f x) = k (f y) := fun (x : A) => fun (x₂ : A) => fun (h₂ : R x x₂) => q_05_congr_1_0_0 _ _ _ k _ (h x x₂ h₂)
#print axioms q_09_final_1_0_0

-- q_09_final_1_1
theorem q_09_final_1_1_0 (D E : Type) (W : D → D → Prop) (fn : D → E) (F : Type) (k : E → F) (h : ∀ u : D, ∀ v : D, W u v → fn u = fn v) : ∀ u : D, ∀ v : D, W u v → k (fn u) = k (fn v) := fun (x : D) => fun (x₂ : D) => fun (h₂ : W x x₂) => q_05_congr_1_0_0 _ _ _ k _ (h x x₂ h₂)
#print axioms q_09_final_1_1_0

-- q_07_option_1_0
noncomputable def q_07_option_1_0_0 (A : Type) (a : A) : Option A := Option.some a
#print axioms q_07_option_1_0_0
theorem q_07_option_1_0_0_law1 (A : Type) (a : A) : q_07_option_1_0_0 A a = some a := rfl
#print axioms q_07_option_1_0_0_law1

-- q_07_option_1_1
noncomputable def q_07_option_1_1_0 (D : Type) (d : D) : Option D := Option.some d
#print axioms q_07_option_1_1_0
theorem q_07_option_1_1_0_law1 (D : Type) (d : D) : q_07_option_1_1_0 D d = some d := rfl
#print axioms q_07_option_1_1_0_law1

-- q_07_option_1_2
noncomputable def q_07_option_1_2_0  : Option Nat := Option.some 85
#print axioms q_07_option_1_2_0
theorem q_07_option_1_2_0_law1  : q_07_option_1_2_0 = some 85 := rfl
#print axioms q_07_option_1_2_0_law1

-- q_07_option_1_3
noncomputable def q_07_option_1_3_0  : Option Nat := Option.some 0
#print axioms q_07_option_1_3_0
theorem q_07_option_1_3_0_law1  : q_07_option_1_3_0 = some 0 := rfl
#print axioms q_07_option_1_3_0_law1

-- q_07_option_1_4
noncomputable def q_07_option_1_4_0  : Option Bool := Option.some true
#print axioms q_07_option_1_4_0
theorem q_07_option_1_4_0_law1  : q_07_option_1_4_0 = some true := rfl
#print axioms q_07_option_1_4_0_law1

-- q_07_option_1_5
noncomputable def q_07_option_1_5_0  : Option String := Option.some "Hello"
#print axioms q_07_option_1_5_0
theorem q_07_option_1_5_0_law1  : q_07_option_1_5_0 = some "Hello" := rfl
#print axioms q_07_option_1_5_0_law1

-- q_07_option_wrap_0
noncomputable def q_07_option_wrap_0_0 (A : Type) : A → Option A := fun (x : A) => Option.some x
#print axioms q_07_option_wrap_0_0
theorem q_07_option_wrap_0_0_law1 (A : Type) : q_07_option_wrap_0_0 A = fun x => some x := rfl
#print axioms q_07_option_wrap_0_0_law1

-- q_07_option_filled_0
theorem q_07_option_filled_0_0 (A : Type) (a : A) (u : Option A) (filled : u = Option.some a) : u = Option.none → False := fun (h : u = Option.none) => Option.some_ne_none a (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ filled) h)
#print axioms q_07_option_filled_0_0

-- q_07_fare_1_0
noncomputable def q_07_fare_1_0_0  : Nat := Bool.rec (motive := fun _ => Nat) 2 7 false
#print axioms q_07_fare_1_0_0
theorem q_07_fare_1_0_0_law0  : q_07_fare_1_0_0 = 2 := rfl
#print axioms q_07_fare_1_0_0_law0

-- q_07_fare_1_1
noncomputable def q_07_fare_1_1_0  : Nat := Bool.rec (motive := fun _ => Nat) 2 7 true
#print axioms q_07_fare_1_1_0
theorem q_07_fare_1_1_0_law0  : q_07_fare_1_1_0 = 7 := rfl
#print axioms q_07_fare_1_1_0_law0

-- q_07_fare_price_0
noncomputable def q_07_fare_price_0_0  : Bool → Nat := Bool.rec (motive := fun _ => Nat) 2 7
#print axioms q_07_fare_price_0_0
theorem q_07_fare_price_0_0_law1  : q_07_fare_price_0_0 false = 2 := rfl
#print axioms q_07_fare_price_0_0_law1
theorem q_07_fare_price_0_0_law2  : q_07_fare_price_0_0 true = 7 := rfl
#print axioms q_07_fare_price_0_0_law2

-- q_07_select_1_0
noncomputable def q_07_select_1_0_0  : Bool → Bool := Bool.rec (motive := fun _ => Bool) true false
#print axioms q_07_select_1_0_0
theorem q_07_select_1_0_0_law1  : q_07_select_1_0_0 true = false := rfl
#print axioms q_07_select_1_0_0_law1
theorem q_07_select_1_0_0_law2  : q_07_select_1_0_0 false = true := rfl
#print axioms q_07_select_1_0_0_law2

-- q_07_select_branches_0
noncomputable def q_07_select_branches_0_0 (A : Type) (a : A) (b : A) : Bool → A := Bool.rec (motive := fun _ => A) a b
#print axioms q_07_select_branches_0_0
theorem q_07_select_branches_0_0_law1 (A : Type) (a : A) (b : A) : q_07_select_branches_0_0 A a b false = a := rfl
#print axioms q_07_select_branches_0_0_law1
theorem q_07_select_branches_0_0_law2 (A : Type) (a : A) (b : A) : q_07_select_branches_0_0 A a b true = b := rfl
#print axioms q_07_select_branches_0_0_law2

-- q_07_select_branches_1
noncomputable def q_07_select_branches_1_0 (D : Type) (a : D) (b : D) : Bool → D := Bool.rec (motive := fun _ => D) a b
#print axioms q_07_select_branches_1_0
theorem q_07_select_branches_1_0_law1 (D : Type) (a : D) (b : D) : q_07_select_branches_1_0 D a b false = a := rfl
#print axioms q_07_select_branches_1_0_law1
theorem q_07_select_branches_1_0_law2 (D : Type) (a : D) (b : D) : q_07_select_branches_1_0 D a b true = b := rfl
#print axioms q_07_select_branches_1_0_law2

-- q_07_and_1_0
noncomputable def q_07_and_1_0_0  : Bool → Bool → Bool := fun (x : Bool) => Bool.rec (motive := fun _ => Bool) false x
#print axioms q_07_and_1_0_0
theorem q_07_and_1_0_0_law1  : q_07_and_1_0_0 false false = Bool.and false false := rfl
#print axioms q_07_and_1_0_0_law1
theorem q_07_and_1_0_0_law2  : q_07_and_1_0_0 false true = Bool.and false true := rfl
#print axioms q_07_and_1_0_0_law2
theorem q_07_and_1_0_0_law3  : q_07_and_1_0_0 true false = Bool.and true false := rfl
#print axioms q_07_and_1_0_0_law3
theorem q_07_and_1_0_0_law4  : q_07_and_1_0_0 true true = Bool.and true true := rfl
#print axioms q_07_and_1_0_0_law4

-- q_07_and_mask_0
noncomputable abbrev q_07_and_mask_0_s2  : q_07_and_1_0_0 false false = false := q_07_and_1_0_0_law1
#print axioms q_07_and_mask_0_s2
noncomputable abbrev q_07_and_mask_0_s3  : q_07_and_1_0_0 false true = false := q_07_and_1_0_0_law2
#print axioms q_07_and_mask_0_s3
noncomputable abbrev q_07_and_mask_0_s4  : q_07_and_1_0_0 true false = false := q_07_and_1_0_0_law3
#print axioms q_07_and_mask_0_s4
noncomputable abbrev q_07_and_mask_0_s5  : q_07_and_1_0_0 true true = true := q_07_and_1_0_0_law4
#print axioms q_07_and_mask_0_s5
theorem q_07_and_mask_0_0  : ∃ a : Bool, q_07_and_1_0_0 a false = q_07_and_1_0_0 a true := Exists.intro false (q_05_trans_1_0_0 _ _ _ _ ((show q_07_and_1_0_0 false false = false from q_07_and_1_0_0_law1)) (q_05_symm_1_0_0 _ _ _ ((show q_07_and_1_0_0 false true = false from q_07_and_1_0_0_law2))))
#print axioms q_07_and_mask_0_0

-- q_07_or_1_0
noncomputable def q_07_or_1_0_0  : Bool → Bool → Bool := fun (x : Bool) => fun (x₂ : Bool) => q_07_select_1_0_0 (q_07_and_1_0_0 (q_07_select_1_0_0 x) (q_07_select_1_0_0 x₂))
#print axioms q_07_or_1_0_0
theorem q_07_or_1_0_0_law1  : q_07_or_1_0_0 false false = Bool.or false false := rfl
#print axioms q_07_or_1_0_0_law1
theorem q_07_or_1_0_0_law2  : q_07_or_1_0_0 false true = Bool.or false true := rfl
#print axioms q_07_or_1_0_0_law2
theorem q_07_or_1_0_0_law3  : q_07_or_1_0_0 true false = Bool.or true false := rfl
#print axioms q_07_or_1_0_0_law3
theorem q_07_or_1_0_0_law4  : q_07_or_1_0_0 true true = Bool.or true true := rfl
#print axioms q_07_or_1_0_0_law4
noncomputable def q_07_or_1_0_alt_0  : Bool → Bool → Bool := fun (x : Bool) => Bool.rec (motive := fun _ => Bool) x true
#print axioms q_07_or_1_0_alt_0
theorem q_07_or_1_0_alt_0_law1  : q_07_or_1_0_alt_0 false false = Bool.or false false := rfl
#print axioms q_07_or_1_0_alt_0_law1
theorem q_07_or_1_0_alt_0_law2  : q_07_or_1_0_alt_0 false true = Bool.or false true := rfl
#print axioms q_07_or_1_0_alt_0_law2
theorem q_07_or_1_0_alt_0_law3  : q_07_or_1_0_alt_0 true false = Bool.or true false := rfl
#print axioms q_07_or_1_0_alt_0_law3
theorem q_07_or_1_0_alt_0_law4  : q_07_or_1_0_alt_0 true true = Bool.or true true := rfl
#print axioms q_07_or_1_0_alt_0_law4

-- q_07_twice_1_0
noncomputable abbrev q_07_twice_1_0_s0  : Bool.not false = true := q_07_select_1_0_0_law2
#print axioms q_07_twice_1_0_s0
noncomputable abbrev q_07_twice_1_0_s1  : Bool.not true = false := q_07_select_1_0_0_law1
#print axioms q_07_twice_1_0_s1
theorem q_07_twice_1_0_0  : ∀ b : Bool, Bool.not (Bool.not b) = b := Bool.rec (motive := fun b => Bool.not (Bool.not b) = b) (Eq.rec (motive := fun w _ => Bool.not w = false) ((show Bool.not true = false from q_07_select_1_0_0_law1)) (q_05_symm_1_0_0 _ _ _ ((show Bool.not false = true from q_07_select_1_0_0_law2)))) (Eq.rec (motive := fun w _ => Bool.not w = true) ((show Bool.not false = true from q_07_select_1_0_0_law2)) (q_05_symm_1_0_0 _ _ _ ((show Bool.not true = false from q_07_select_1_0_0_law1))))
#print axioms q_07_twice_1_0_0

-- q_07_toggle_1_0
noncomputable def q_07_toggle_1_0_0  : Nat := Bool.rec (motive := fun _ => Nat) 2 7 (q_07_or_1_0_0 false false)
#print axioms q_07_toggle_1_0_0
theorem q_07_toggle_1_0_0_law0  : q_07_toggle_1_0_0 = 2 := rfl
#print axioms q_07_toggle_1_0_0_law0

-- q_07_toggle_1_1
noncomputable def q_07_toggle_1_1_0  : Nat := Bool.rec (motive := fun _ => Nat) 2 7 (q_07_or_1_0_0 true false)
#print axioms q_07_toggle_1_1_0
theorem q_07_toggle_1_1_0_law0  : q_07_toggle_1_1_0 = 7 := rfl
#print axioms q_07_toggle_1_1_0_law0

-- q_07_toggle_1_2
noncomputable def q_07_toggle_1_2_0  : Nat := Bool.rec (motive := fun _ => Nat) 2 7 (q_07_or_1_0_0 false true)
#print axioms q_07_toggle_1_2_0
theorem q_07_toggle_1_2_0_law0  : q_07_toggle_1_2_0 = 7 := rfl
#print axioms q_07_toggle_1_2_0_law0

-- q_07_toggle_1_3
noncomputable def q_07_toggle_1_3_0  : Nat := Bool.rec (motive := fun _ => Nat) 2 7 (q_07_or_1_0_0 true true)
#print axioms q_07_toggle_1_3_0
theorem q_07_toggle_1_3_0_law0  : q_07_toggle_1_3_0 = 7 := rfl
#print axioms q_07_toggle_1_3_0_law0

-- q_07_toggle_price_0
theorem q_07_toggle_price_0_0 (b : Bool) (f : Bool → Nat) : f (Bool.not (Bool.not b)) = f b := q_05_congr_1_0_0 _ _ _ f _ (q_07_twice_1_0_0 b)
#print axioms q_07_toggle_price_0_0

-- q_07_rec_1_0
noncomputable def q_07_rec_1_0_0 (A : Type) (a : A) (step : Nat → A → A) : Nat → A := Nat.rec (motive := fun _ => A) a step
#print axioms q_07_rec_1_0_0
theorem q_07_rec_1_0_0_law1 (A : Type) (a : A) (step : Nat → A → A) : q_07_rec_1_0_0 A a step 0 = a := rfl
#print axioms q_07_rec_1_0_0_law1
theorem q_07_rec_1_0_0_law2 (A : Type) (a : A) (step : Nat → A → A) : ∀ n : Nat, q_07_rec_1_0_0 A a step (n+1) = step n (q_07_rec_1_0_0 A a step n) := fun _ => rfl
#print axioms q_07_rec_1_0_0_law2

-- q_07_rec_1_1
noncomputable def q_07_rec_1_1_0 (D : Type) (d : D) (step : Nat → D → D) : Nat → D := Nat.rec (motive := fun _ => D) d step
#print axioms q_07_rec_1_1_0
theorem q_07_rec_1_1_0_law1 (D : Type) (d : D) (step : Nat → D → D) : q_07_rec_1_1_0 D d step 0 = d := rfl
#print axioms q_07_rec_1_1_0_law1
theorem q_07_rec_1_1_0_law2 (D : Type) (d : D) (step : Nat → D → D) : ∀ n : Nat, q_07_rec_1_1_0 D d step (n+1) = step n (q_07_rec_1_1_0 D d step n) := fun _ => rfl
#print axioms q_07_rec_1_1_0_law2

-- q_07_rec_iterate_0
noncomputable def q_07_rec_iterate_0_0 (A : Type) (a : A) (f : A → A) : Nat → A := Nat.rec (motive := fun _ => A) a (fun (x : Nat) => fun (x₂ : A) => f x₂)
#print axioms q_07_rec_iterate_0_0
theorem q_07_rec_iterate_0_0_law1 (A : Type) (a : A) (f : A → A) : q_07_rec_iterate_0_0 A a f 0 = a := rfl
#print axioms q_07_rec_iterate_0_0_law1
theorem q_07_rec_iterate_0_0_law2 (A : Type) (a : A) (f : A → A) : ∀ n : Nat, q_07_rec_iterate_0_0 A a f (n+1) = f (q_07_rec_iterate_0_0 A a f n) := fun _ => rfl
#print axioms q_07_rec_iterate_0_0_law2

-- q_07_rec_iterate_1
noncomputable def q_07_rec_iterate_1_0 (D : Type) (d : D) (fn : D → D) : Nat → D := Nat.rec (motive := fun _ => D) d (fun (x : Nat) => fun (x₂ : D) => fn x₂)
#print axioms q_07_rec_iterate_1_0
theorem q_07_rec_iterate_1_0_law1 (D : Type) (d : D) (fn : D → D) : q_07_rec_iterate_1_0 D d fn 0 = d := rfl
#print axioms q_07_rec_iterate_1_0_law1
theorem q_07_rec_iterate_1_0_law2 (D : Type) (d : D) (fn : D → D) : ∀ n : Nat, q_07_rec_iterate_1_0 D d fn (n+1) = fn (q_07_rec_iterate_1_0 D d fn n) := fun _ => rfl
#print axioms q_07_rec_iterate_1_0_law2

-- q_07_induct_1_0
theorem q_07_induct_1_0_0 (P : Nat → Prop) (step : ∀ n : Nat, P n → P (Nat.succ n)) (base : P 0) : ∀ n : Nat, P n := Nat.rec (motive := P) base step
#print axioms q_07_induct_1_0_0

-- q_07_induct_1_1
theorem q_07_induct_1_1_0 (U : Nat → Prop) (step : ∀ m : Nat, U m → U (Nat.succ m)) (base : U 0) : ∀ m : Nat, U m := Nat.rec (motive := U) base step
#print axioms q_07_induct_1_1_0

-- q_07_invariant_1_0
theorem q_07_invariant_1_0_0 (P Q : Nat → Prop) (base : P 0) (step : ∀ n : Nat, Q n → P n → P (Nat.succ n)) (aux : ∀ n : Nat, Q n) : ∀ n : Nat, P n := Nat.rec (motive := P) base (fun (x : Nat) => step x (aux x))
#print axioms q_07_invariant_1_0_0

-- q_07_invariant_1_1
theorem q_07_invariant_1_1_0 (U V : Nat → Prop) (base : U 0) (step : ∀ m : Nat, V m → U m → U (Nat.succ m)) (aux : ∀ m : Nat, V m) : ∀ m : Nat, U m := Nat.rec (motive := U) base (fun (x : Nat) => step x (aux x))
#print axioms q_07_invariant_1_1_0

-- q_s2_1_step_1_0
theorem q_s2_1_step_1_0_0 (n : Nat) : Nat.succ n = Nat.succ n := Eq.refl (Nat.succ n)
#print axioms q_s2_1_step_1_0_0

-- q_s2_1_step_2_0
theorem q_s2_1_step_2_0_0 (n : Nat) (m : Nat) (e : n = m) : Nat.succ n = Nat.succ m := Eq.rec (motive := fun w _ => Nat.succ n = Nat.succ w) (Eq.refl (Nat.succ n)) e
#print axioms q_s2_1_step_2_0_0

-- q_s2_1_unit_1_0
noncomputable abbrev q_s2_1_unit_1_0_s0  : Nat := 0
#print axioms q_s2_1_unit_1_0_s0
noncomputable abbrev q_s2_1_unit_1_0_s1  : Nat := 1
#print axioms q_s2_1_unit_1_0_s1
noncomputable def q_s2_1_unit_1_0_0  : Nat := Nat.succ 0
#print axioms q_s2_1_unit_1_0_0
theorem q_s2_1_unit_1_0_0_law0  : q_s2_1_unit_1_0_0 = 1 := rfl
#print axioms q_s2_1_unit_1_0_0_law0

-- q_s2_1_unit_1_1
noncomputable abbrev q_s2_1_unit_1_1_s0  : Nat := 0
#print axioms q_s2_1_unit_1_1_s0
noncomputable abbrev q_s2_1_unit_1_1_s1  : Nat := 4
#print axioms q_s2_1_unit_1_1_s1
noncomputable def q_s2_1_unit_1_1_0  : Nat := Nat.succ 0
#print axioms q_s2_1_unit_1_1_0
theorem q_s2_1_unit_1_1_0_law0  : q_s2_1_unit_1_1_0 = 1 := rfl
#print axioms q_s2_1_unit_1_1_0_law0

-- q_s2_1_pred_1_0
noncomputable abbrev q_s2_1_pred_1_0_s0  : Nat := 0
#print axioms q_s2_1_pred_1_0_s0
noncomputable def q_s2_1_pred_1_0_0  : Nat → Nat := Nat.rec (motive := fun _ => Nat) 0 (fun (x : Nat) => fun (x₂ : Nat) => x)
#print axioms q_s2_1_pred_1_0_0
theorem q_s2_1_pred_1_0_0_law1  : q_s2_1_pred_1_0_0 0 = 0 := rfl
#print axioms q_s2_1_pred_1_0_0_law1
theorem q_s2_1_pred_1_0_0_law2  : ∀ n : Nat, q_s2_1_pred_1_0_0 (n+1) = n := fun _ => rfl
#print axioms q_s2_1_pred_1_0_0_law2

-- q_s2_1_stride_1_0
noncomputable abbrev q_s2_1_stride_1_0_s0  : Nat → Nat := Nat.succ
#print axioms q_s2_1_stride_1_0_s0
noncomputable abbrev q_s2_1_stride_1_0_s1  : Nat := 0
#print axioms q_s2_1_stride_1_0_s1
noncomputable def q_s2_1_stride_1_0_0  : Nat := q_07_rec_iterate_0_0 _ q_s2_1_unit_1_0_0 (q_02_03_1_1_0 _ _ _ Nat.succ Nat.succ) 0
#print axioms q_s2_1_stride_1_0_0
theorem q_s2_1_stride_1_0_0_law0  : q_s2_1_stride_1_0_0 = 1 := rfl
#print axioms q_s2_1_stride_1_0_0_law0

-- q_s2_1_stride_1_1
noncomputable abbrev q_s2_1_stride_1_1_s0  : Nat → Nat := Nat.succ
#print axioms q_s2_1_stride_1_1_s0
noncomputable abbrev q_s2_1_stride_1_1_s1  : Nat := 1
#print axioms q_s2_1_stride_1_1_s1
noncomputable def q_s2_1_stride_1_1_0  : Nat := q_07_rec_iterate_0_0 _ q_s2_1_unit_1_0_0 (q_02_03_1_1_0 _ _ _ Nat.succ Nat.succ) 1
#print axioms q_s2_1_stride_1_1_0
theorem q_s2_1_stride_1_1_0_law0  : q_s2_1_stride_1_1_0 = 3 := rfl
#print axioms q_s2_1_stride_1_1_0_law0

-- q_s2_1_stride_1_2
noncomputable abbrev q_s2_1_stride_1_2_s0  : Nat → Nat := Nat.succ
#print axioms q_s2_1_stride_1_2_s0
noncomputable abbrev q_s2_1_stride_1_2_s1  : Nat := 3
#print axioms q_s2_1_stride_1_2_s1
noncomputable def q_s2_1_stride_1_2_0  : Nat := q_07_rec_iterate_0_0 _ q_s2_1_unit_1_0_0 (q_02_03_1_1_0 _ _ _ Nat.succ Nat.succ) 3
#print axioms q_s2_1_stride_1_2_0
theorem q_s2_1_stride_1_2_0_law0  : q_s2_1_stride_1_2_0 = 7 := rfl
#print axioms q_s2_1_stride_1_2_0_law0

-- q_s2_1_stride_1_3
noncomputable abbrev q_s2_1_stride_1_3_s0  : Nat → Nat := Nat.succ
#print axioms q_s2_1_stride_1_3_s0
noncomputable abbrev q_s2_1_stride_1_3_s1  : Nat := 5
#print axioms q_s2_1_stride_1_3_s1
noncomputable def q_s2_1_stride_1_3_0  : Nat := q_07_rec_iterate_0_0 _ q_s2_1_unit_1_0_0 (q_02_03_1_1_0 _ _ _ Nat.succ Nat.succ) 5
#print axioms q_s2_1_stride_1_3_0
theorem q_s2_1_stride_1_3_0_law0  : q_s2_1_stride_1_3_0 = 11 := rfl
#print axioms q_s2_1_stride_1_3_0_law0

-- q_s2_1_stride_back_0
noncomputable abbrev q_s2_1_stride_back_0_s0  : Nat := 0
#print axioms q_s2_1_stride_back_0_s0
noncomputable def q_s2_1_stride_back_0_0  : Nat := q_s2_1_pred_1_0_0 0
#print axioms q_s2_1_stride_back_0_0
theorem q_s2_1_stride_back_0_0_law0  : q_s2_1_stride_back_0_0 = 0 := rfl
#print axioms q_s2_1_stride_back_0_0_law0

-- q_s2_1_stride_back_1
noncomputable abbrev q_s2_1_stride_back_1_s0  : Nat := 1
#print axioms q_s2_1_stride_back_1_s0
noncomputable def q_s2_1_stride_back_1_0  : Nat := q_s2_1_pred_1_0_0 1
#print axioms q_s2_1_stride_back_1_0
theorem q_s2_1_stride_back_1_0_law0  : q_s2_1_stride_back_1_0 = 0 := rfl
#print axioms q_s2_1_stride_back_1_0_law0

-- q_s2_1_stride_back_2
noncomputable abbrev q_s2_1_stride_back_2_s0  : Nat := 4
#print axioms q_s2_1_stride_back_2_s0
noncomputable def q_s2_1_stride_back_2_0  : Nat := q_s2_1_pred_1_0_0 4
#print axioms q_s2_1_stride_back_2_0
theorem q_s2_1_stride_back_2_0_law0  : q_s2_1_stride_back_2_0 = 3 := rfl
#print axioms q_s2_1_stride_back_2_0_law0

-- q_s2_1_stride_back_3
noncomputable abbrev q_s2_1_stride_back_3_s0  : Nat := 9
#print axioms q_s2_1_stride_back_3_s0
noncomputable def q_s2_1_stride_back_3_0  : Nat := q_s2_1_pred_1_0_0 9
#print axioms q_s2_1_stride_back_3_0
theorem q_s2_1_stride_back_3_0_law0  : q_s2_1_stride_back_3_0 = 8 := rfl
#print axioms q_s2_1_stride_back_3_0_law0

-- q_s2_1_back_2_0
noncomputable abbrev q_s2_1_back_2_0_s3 (n : Nat) (m : Nat) (e : m = Nat.succ n) : Nat.pred (Nat.succ n) = n := q_s2_1_pred_1_0_0_law2 n
#print axioms q_s2_1_back_2_0_s3
theorem q_s2_1_back_2_0_0 (n : Nat) (m : Nat) (e : m = Nat.succ n) : Nat.pred m = n := Eq.rec (motive := fun w _ => Nat.pred w = n) ((show Nat.pred (Nat.succ n) = n from q_s2_1_pred_1_0_0_law2 n)) (q_05_symm_1_0_0 _ _ _ e)
#print axioms q_s2_1_back_2_0_0

-- q_s2_1_back_boundary_0
noncomputable abbrev q_s2_1_back_boundary_0_s0  : Nat := 0
#print axioms q_s2_1_back_boundary_0_s0
noncomputable abbrev q_s2_1_back_boundary_0_s1  : Nat := 1
#print axioms q_s2_1_back_boundary_0_s1
noncomputable abbrev q_s2_1_back_boundary_0_s2  : Nat.pred 0 = 0 := q_s2_1_pred_1_0_0_law1
#print axioms q_s2_1_back_boundary_0_s2
noncomputable abbrev q_s2_1_back_boundary_0_s3  : Nat.succ 0 = 0 → False := Nat.succ_ne_zero 0
#print axioms q_s2_1_back_boundary_0_s3
theorem q_s2_1_back_boundary_0_0  : ∃ n : Nat, Nat.succ (Nat.pred n) = n → False := Exists.intro 0 (fun (h : Nat.succ (Nat.pred 0) = 0) => Nat.succ_ne_zero 0 (Eq.rec (motive := fun w _ => Nat.succ w = 0) h ((show Nat.pred 0 = 0 from q_s2_1_pred_1_0_0_law1))))
#print axioms q_s2_1_back_boundary_0_0

-- q_s2_1_zero_1_0
noncomputable abbrev q_s2_1_zero_1_0_s0 (n : Nat) : Nat.succ n = 0 → False := Nat.succ_ne_zero n
#print axioms q_s2_1_zero_1_0_s0
theorem q_s2_1_zero_1_0_0 (n : Nat) : 0 = Nat.succ n → False := fun (h : 0 = Nat.succ n) => Nat.succ_ne_zero n (q_05_symm_1_0_0 _ _ _ h)
#print axioms q_s2_1_zero_1_0_0

-- q_s2_1_zero_injective_0
noncomputable abbrev q_s2_1_zero_injective_0_s1 (a b : Nat) (h : Nat.succ a = Nat.succ b) : Nat → Nat := Nat.pred
#print axioms q_s2_1_zero_injective_0_s1
noncomputable abbrev q_s2_1_zero_injective_0_s2 (a b : Nat) (h : Nat.succ a = Nat.succ b) : Nat.pred (Nat.succ a) = a := q_s2_1_pred_1_0_0_law2 a
#print axioms q_s2_1_zero_injective_0_s2
noncomputable abbrev q_s2_1_zero_injective_0_s3 (a b : Nat) (h : Nat.succ a = Nat.succ b) : Nat.pred (Nat.succ b) = b := q_s2_1_pred_1_0_0_law2 b
#print axioms q_s2_1_zero_injective_0_s3
theorem q_s2_1_zero_injective_0_0 (a b : Nat) (h : Nat.succ a = Nat.succ b) : a = b := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ ((show Nat.pred (Nat.succ a) = a from q_s2_1_pred_1_0_0_law2 a))) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ Nat.pred _ h) ((show Nat.pred (Nat.succ b) = b from q_s2_1_pred_1_0_0_law2 b)))
#print axioms q_s2_1_zero_injective_0_0

-- q_s2_1_all_warmup_0
theorem q_s2_1_all_warmup_0_0 (P Q : Nat → Prop) (n : Nat) (now : P n) (first : ∀ n : Nat, P n → Q n) (last : ∀ n : Nat, Q n → P (Nat.succ n)) : P (Nat.succ n) := last n (first n now)
#print axioms q_s2_1_all_warmup_0_0

-- q_s2_1_all_1_0
theorem q_s2_1_all_1_0_0 (P Q : Nat → Prop) (base : P 0) (first : ∀ n : Nat, P n → Q n) (last : ∀ n : Nat, Q n → P (Nat.succ n)) : ∀ n : Nat, P n := Nat.rec (motive := P) base (fun (x : Nat) => fun (h : P x) => last x (first x h))
#print axioms q_s2_1_all_1_0_0

-- q_s2_1_gap_induct_0
theorem q_s2_1_gap_induct_0_0 (P : Nat → Prop) (start : P 0) (nextP : P (Nat.succ 0)) (jump : ∀ n : Nat, P n → P (Nat.succ (Nat.succ n))) : ∀ n : Nat, P n := fun (x : Nat) => q_03_project_1_0_0 _ _ (Nat.rec (motive := (fun n : Nat => P n ∧ P (Nat.succ n))) (And.intro start nextP) (fun (x₂ : Nat) => fun (h : P x₂ ∧ P (Nat.succ x₂)) => And.intro (q_03_project_right_0_0 _ _ h) (jump x₂ (q_03_project_1_0_0 _ _ h))) x)
#print axioms q_s2_1_gap_induct_0_0

-- q_s2_2_count_1_0
noncomputable def q_s2_2_count_1_0_0 (a : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat) a (fun (x : Nat) => fun (x₂ : Nat) => Nat.succ x₂)
#print axioms q_s2_2_count_1_0_0
theorem q_s2_2_count_1_0_0_law1 (a : Nat) : ∀ n : Nat, q_s2_2_count_1_0_0 a n = a + n := fun n => by induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
#print axioms q_s2_2_count_1_0_0_law1
theorem q_s2_2_count_1_0_0_law2 (a : Nat) : a + 0 = a := Eq.symm (q_s2_2_count_1_0_0_law1 a 0)
#print axioms q_s2_2_count_1_0_0_law2
theorem q_s2_2_count_1_0_0_law3 (a : Nat) : ∀ n : Nat, a + Nat.succ n = Nat.succ (a + n) := fun n => Eq.trans (Eq.symm (q_s2_2_count_1_0_0_law1 a (n+1))) (congrArg Nat.succ (q_s2_2_count_1_0_0_law1 a n))
#print axioms q_s2_2_count_1_0_0_law3
noncomputable def q_s2_2_count_1_0_alt_0 (a : Nat) : Nat → Nat := q_07_rec_iterate_0_0 _ a (fun (x : Nat) => Nat.succ x)
#print axioms q_s2_2_count_1_0_alt_0
theorem q_s2_2_count_1_0_alt_0_law1 (a : Nat) : ∀ n : Nat, q_s2_2_count_1_0_alt_0 a n = a + n := fun n => by induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
#print axioms q_s2_2_count_1_0_alt_0_law1
theorem q_s2_2_count_1_0_alt_0_law2 (a : Nat) : a + 0 = a := Eq.symm (q_s2_2_count_1_0_alt_0_law1 a 0)
#print axioms q_s2_2_count_1_0_alt_0_law2
theorem q_s2_2_count_1_0_alt_0_law3 (a : Nat) : ∀ n : Nat, a + Nat.succ n = Nat.succ (a + n) := fun n => Eq.trans (Eq.symm (q_s2_2_count_1_0_alt_0_law1 a (n+1))) (congrArg Nat.succ (q_s2_2_count_1_0_alt_0_law1 a n))
#print axioms q_s2_2_count_1_0_alt_0_law3

-- q_s2_2_add_1_0
noncomputable abbrev q_s2_2_add_1_0_s0 (n : Nat) : 0 + n = n := Nat.zero_add n
#print axioms q_s2_2_add_1_0_s0
noncomputable abbrev q_s2_2_add_1_0_s1 (n : Nat) : n + 0 = n := q_s2_2_count_1_0_0_law2 n
#print axioms q_s2_2_add_1_0_s1
theorem q_s2_2_add_1_0_0 (n : Nat) : 0 + n = n + 0 := q_05_trans_1_0_0 _ _ _ _ (Nat.zero_add n) (q_05_symm_1_0_0 _ _ _ ((show n + 0 = n from q_s2_2_count_1_0_0_law2 n)))
#print axioms q_s2_2_add_1_0_0

-- q_s2_2_add_zeros_0
noncomputable abbrev q_s2_2_add_zeros_0_s2 (a b c : Nat) (ab : 0 + a = b + 0) (bc : 0 + b = c + 0) : 0 + b = b + 0 := q_s2_2_add_1_0_0 b
#print axioms q_s2_2_add_zeros_0_s2
noncomputable abbrev q_s2_2_add_zeros_0_s3 (a b c : Nat) (ab : 0 + a = b + 0) (bc : 0 + b = c + 0) : 0 + a = a := Nat.zero_add a
#print axioms q_s2_2_add_zeros_0_s3
noncomputable abbrev q_s2_2_add_zeros_0_s4 (a b c : Nat) (ab : 0 + a = b + 0) (bc : 0 + b = c + 0) : c + 0 = c := q_s2_2_count_1_0_0_law2 c
#print axioms q_s2_2_add_zeros_0_s4
theorem q_s2_2_add_zeros_0_0 (a b c : Nat) (ab : 0 + a = b + 0) (bc : 0 + b = c + 0) : a = c := q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Nat.zero_add a)) ab) (q_05_symm_1_0_0 _ _ _ (q_s2_2_add_1_0_0 b))) bc) ((show c + 0 = c from q_s2_2_count_1_0_0_law2 c))
#print axioms q_s2_2_add_zeros_0_0

-- q_s2_2_comm_1_0
noncomputable abbrev q_s2_2_comm_1_0_s1 (a b : Nat) (ih : a + b = b + a) : Nat → Nat := Nat.succ
#print axioms q_s2_2_comm_1_0_s1
noncomputable abbrev q_s2_2_comm_1_0_s2 (a b : Nat) (ih : a + b = b + a) : a + Nat.succ b = Nat.succ (a + b) := q_s2_2_count_1_0_0_law3 a b
#print axioms q_s2_2_comm_1_0_s2
noncomputable abbrev q_s2_2_comm_1_0_s3 (a b : Nat) (ih : a + b = b + a) : Nat.succ b + a = Nat.succ (b + a) := Nat.succ_add b a
#print axioms q_s2_2_comm_1_0_s3
theorem q_s2_2_comm_1_0_0 (a b : Nat) (ih : a + b = b + a) : a + Nat.succ b = Nat.succ b + a := q_05_trans_1_0_0 _ _ _ _ ((show a + Nat.succ b = Nat.succ (a + b) from q_s2_2_count_1_0_0_law3 a b)) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ Nat.succ _ ih) (q_05_symm_1_0_0 _ _ _ (Nat.succ_add b a)))
#print axioms q_s2_2_comm_1_0_0

-- q_s2_2_comm_all_0
noncomputable abbrev q_s2_2_comm_all_0_s0 (a : Nat) : 0 + a = a + 0 := q_s2_2_add_1_0_0 a
#print axioms q_s2_2_comm_all_0_s0
noncomputable abbrev q_s2_2_comm_all_0_s1 (a : Nat) : Q.Step a := q_s2_2_comm_1_0_0 a
#print axioms q_s2_2_comm_all_0_s1
noncomputable abbrev q_s2_2_comm_all_0_s2 (a : Nat) : a + 0 = 0 + a → Q.Step a → ∀ b : Nat, a + b = b + a := Q.sumInd a
#print axioms q_s2_2_comm_all_0_s2
theorem q_s2_2_comm_all_0_0 (a : Nat) : ∀ b : Nat, a + b = b + a := Q.sumInd a (q_05_symm_1_0_0 _ _ _ (q_s2_2_add_1_0_0 a)) (q_s2_2_comm_1_0_0 a)
#print axioms q_s2_2_comm_all_0_0

-- q_s2_2_assoc_reverse_0
noncomputable abbrev q_s2_2_assoc_reverse_0_s0 (a b c : Nat) : c + b + a = c + (b + a) := Nat.add_assoc c b a
#print axioms q_s2_2_assoc_reverse_0_s0
noncomputable abbrev q_s2_2_assoc_reverse_0_s1 (a b c : Nat) : a + b = b + a := q_s2_2_comm_all_0_0 a b
#print axioms q_s2_2_assoc_reverse_0_s1
noncomputable abbrev q_s2_2_assoc_reverse_0_s2 (a b c : Nat) : c + (a + b) = a + b + c := q_s2_2_comm_all_0_0 c (a+b)
#print axioms q_s2_2_assoc_reverse_0_s2
theorem q_s2_2_assoc_reverse_0_0 (a b c : Nat) : a + b + c = c + b + a := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => c + w = a + b + c) (q_s2_2_comm_all_0_0 c (a+b)) (q_s2_2_comm_all_0_0 a b))) (q_05_symm_1_0_0 _ _ _ (Nat.add_assoc c b a))
#print axioms q_s2_2_assoc_reverse_0_0

-- q_s2_2_addEq_1_0
noncomputable abbrev q_s2_2_addEq_1_0_s2 (A : Type) [Add A] (a b c d : A) (h : a = b) (k : c = d) : A := a + c
#print axioms q_s2_2_addEq_1_0_s2
theorem q_s2_2_addEq_1_0_0 (A : Type) [Add A] (a b c d : A) (h : a = b) (k : c = d) : a + c = b + d := Eq.rec (motive := fun w _ => a + c = b + w) (Eq.rec (motive := fun w _ => a + c = w + c) (Eq.refl (a + c)) h) k
#print axioms q_s2_2_addEq_1_0_0

-- q_s2_2_cancel_both_0
noncomputable abbrev q_s2_2_cancel_both_0_s2 (a b c d : Nat) (h : b + a = d) (k : c + a = d) : a + b = b + a := q_s2_2_comm_all_0_0 a b
#print axioms q_s2_2_cancel_both_0_s2
noncomputable abbrev q_s2_2_cancel_both_0_s3 (a b c d : Nat) (h : b + a = d) (k : c + a = d) : a + c = c + a := q_s2_2_comm_all_0_0 a c
#print axioms q_s2_2_cancel_both_0_s3
noncomputable abbrev q_s2_2_cancel_both_0_s4 (a b c d : Nat) (h : b + a = d) (k : c + a = d) : a + b = a + c → b = c := Nat.add_left_cancel
#print axioms q_s2_2_cancel_both_0_s4
theorem q_s2_2_cancel_both_0_0 (a b c d : Nat) (h : b + a = d) (k : c + a = d) : c = b := q_05_symm_1_0_0 _ _ _ (Nat.add_left_cancel (q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_s2_2_comm_all_0_0 a b) h) (q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_s2_2_comm_all_0_0 a c) k))))
#print axioms q_s2_2_cancel_both_0_0

-- q_s2_2_sub_1_0
noncomputable abbrev q_s2_2_sub_1_0_s1 (a b : Nat) (h : a ≤ b) : a ≤ b → a - b = 0 := Nat.sub_eq_zero_of_le
#print axioms q_s2_2_sub_1_0_s1
noncomputable abbrev q_s2_2_sub_1_0_s2 (a b : Nat) (h : a ≤ b) : b - b = 0 := Nat.sub_self b
#print axioms q_s2_2_sub_1_0_s2
theorem q_s2_2_sub_1_0_0 (a b : Nat) (h : a ≤ b) : a - b = b - b := q_05_trans_1_0_0 _ _ _ _ (Nat.sub_eq_zero_of_le h) (q_05_symm_1_0_0 _ _ _ (Nat.sub_self b))
#print axioms q_s2_2_sub_1_0_0

-- q_s2_2_sub_2_0
noncomputable abbrev q_s2_2_sub_2_0_s0 (a b : Nat) (e : a = b) : b + a - a = b := Nat.add_sub_cancel b a
#print axioms q_s2_2_sub_2_0_s0
noncomputable abbrev q_s2_2_sub_2_0_s1 (a b : Nat) (e : a = b) : a + b - b = a := Nat.add_sub_cancel a b
#print axioms q_s2_2_sub_2_0_s1
theorem q_s2_2_sub_2_0_0 (a b : Nat) (e : a = b) : b + a - a = a + b - b := q_05_trans_1_0_0 _ _ _ _ (Nat.add_sub_cancel b a) (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ e) (q_05_symm_1_0_0 _ _ _ (Nat.add_sub_cancel a b)))
#print axioms q_s2_2_sub_2_0_0

-- q_s2_2_mul_1_0
noncomputable abbrev q_s2_2_mul_1_0_s1 (a : Nat) : Nat := 0
#print axioms q_s2_2_mul_1_0_s1
noncomputable def q_s2_2_mul_1_0_0 (a : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat) 0 (fun (x : Nat) => fun (x₂ : Nat) => q_s2_2_count_1_0_0 x₂ a)
#print axioms q_s2_2_mul_1_0_0
theorem q_s2_2_mul_1_0_0_law1 (a : Nat) : q_s2_2_mul_1_0_0 a 0 = 0 := rfl
#print axioms q_s2_2_mul_1_0_0_law1
theorem q_s2_2_mul_1_0_0_law2 (a : Nat) : ∀ n : Nat, q_s2_2_mul_1_0_0 a (n+1) = q_s2_2_mul_1_0_0 a n + a := fun n => q_s2_2_count_1_0_0_law1 (q_s2_2_mul_1_0_0 a n) a
#print axioms q_s2_2_mul_1_0_0_law2
theorem q_s2_2_mul_1_0_0_law3 (a : Nat) : ∀ n : Nat, q_s2_2_mul_1_0_0 a n = a * n := fun n => by induction n with
  | zero => rfl
  | succ n ih => exact Eq.trans (q_s2_2_mul_1_0_0_law2 a n) (congrArg (fun v => v + a) ih)
#print axioms q_s2_2_mul_1_0_0_law3
theorem q_s2_2_mul_1_0_0_law4 (a : Nat) : ∀ n : Nat, a * (n+1) = a * n + a := fun n => Eq.trans (Eq.symm (q_s2_2_mul_1_0_0_law3 a (n+1))) (Eq.trans (q_s2_2_mul_1_0_0_law2 a n) (congrArg (fun v => v + a) (q_s2_2_mul_1_0_0_law3 a n)))
#print axioms q_s2_2_mul_1_0_0_law4
noncomputable def q_s2_2_mul_1_0_alt_0 (a : Nat) : Nat → Nat := q_07_rec_iterate_0_0 _ 0 (fun (x : Nat) => q_s2_2_count_1_0_0 x a)
#print axioms q_s2_2_mul_1_0_alt_0
theorem q_s2_2_mul_1_0_alt_0_law1 (a : Nat) : q_s2_2_mul_1_0_alt_0 a 0 = 0 := rfl
#print axioms q_s2_2_mul_1_0_alt_0_law1
theorem q_s2_2_mul_1_0_alt_0_law2 (a : Nat) : ∀ n : Nat, q_s2_2_mul_1_0_alt_0 a (n+1) = q_s2_2_mul_1_0_alt_0 a n + a := fun n => q_s2_2_count_1_0_0_law1 (q_s2_2_mul_1_0_alt_0 a n) a
#print axioms q_s2_2_mul_1_0_alt_0_law2
theorem q_s2_2_mul_1_0_alt_0_law3 (a : Nat) : ∀ n : Nat, q_s2_2_mul_1_0_alt_0 a n = a * n := fun n => by induction n with
  | zero => rfl
  | succ n ih => exact Eq.trans (q_s2_2_mul_1_0_alt_0_law2 a n) (congrArg (fun v => v + a) ih)
#print axioms q_s2_2_mul_1_0_alt_0_law3
theorem q_s2_2_mul_1_0_alt_0_law4 (a : Nat) : ∀ n : Nat, a * (n+1) = a * n + a := fun n => Eq.trans (Eq.symm (q_s2_2_mul_1_0_alt_0_law3 a (n+1))) (Eq.trans (q_s2_2_mul_1_0_alt_0_law2 a n) (congrArg (fun v => v + a) (q_s2_2_mul_1_0_alt_0_law3 a n)))
#print axioms q_s2_2_mul_1_0_alt_0_law4

-- q_s2_2_product_1_0
noncomputable abbrev q_s2_2_product_1_0_s0 (a : Nat) : 1 * a = a * 1 := Nat.mul_comm 1 a
#print axioms q_s2_2_product_1_0_s0
noncomputable abbrev q_s2_2_product_1_0_s1 (a : Nat) : a * 1 = a := Eq.trans (q_s2_2_mul_1_0_0_law4 a 0) (q_s2_2_add_1_0_0 a)
#print axioms q_s2_2_product_1_0_s1
theorem q_s2_2_product_1_0_0 (a : Nat) : a = 1 * a := q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (Nat.mul_comm 1 a) (Eq.trans (q_s2_2_mul_1_0_0_law4 a 0) (q_s2_2_add_1_0_0 a)))
#print axioms q_s2_2_product_1_0_0

-- q_s2_2_product_split_0
noncomputable abbrev q_s2_2_product_split_0_s0 (a b c : Nat) : (b + c) * a = a * (b + c) := Nat.mul_comm (b+c) a
#print axioms q_s2_2_product_split_0_s0
noncomputable abbrev q_s2_2_product_split_0_s1 (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c
#print axioms q_s2_2_product_split_0_s1
noncomputable abbrev q_s2_2_product_split_0_s2 (a b c : Nat) : a * b + a * c = a * c + a * b := q_s2_2_comm_all_0_0 (a*b) (a*c)
#print axioms q_s2_2_product_split_0_s2
theorem q_s2_2_product_split_0_0 (a b c : Nat) : a * c + a * b = (b + c) * a := q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (Nat.mul_comm (b+c) a) (q_05_trans_1_0_0 _ _ _ _ (Nat.mul_add a b c) (q_s2_2_comm_all_0_0 (a*b) (a*c))))
#print axioms q_s2_2_product_split_0_0

-- q_s2_2_mulEq_1_0
noncomputable abbrev q_s2_2_mulEq_1_0_s2 (A : Type) [Mul A] (a b c d : A) (h : a = b) (k : c = d) : A := a * c
#print axioms q_s2_2_mulEq_1_0_s2
theorem q_s2_2_mulEq_1_0_0 (A : Type) [Mul A] (a b c d : A) (h : a = b) (k : c = d) : a * c = b * d := Eq.rec (motive := fun w _ => a * c = b * w) (Eq.rec (motive := fun w _ => a * c = w * c) (Eq.refl (a * c)) h) k
#print axioms q_s2_2_mulEq_1_0_0

-- q_s2_2_mulEq_triple_0
noncomputable abbrev q_s2_2_mulEq_triple_0_s3 (A : Type) [Mul A] (a b c d e f : A) (h : a = b) (k : d = c) (l : f = e) : a = b → c = d → a * c = b * d := q_s2_2_mulEq_1_0_0 A a b c d
#print axioms q_s2_2_mulEq_triple_0_s3
noncomputable abbrev q_s2_2_mulEq_triple_0_s4 (A : Type) [Mul A] (a b c d e f : A) (h : a = b) (k : d = c) (l : f = e) : a * c = b * d → e = f → a * c * e = b * d * f := q_s2_2_mulEq_1_0_0 A (a * c) (b * d) e f
#print axioms q_s2_2_mulEq_triple_0_s4
theorem q_s2_2_mulEq_triple_0_0 (A : Type) [Mul A] (a b c d e f : A) (h : a = b) (k : d = c) (l : f = e) : a * c * e = b * d * f := q_s2_2_mulEq_1_0_0 A (a * c) (b * d) e f (q_s2_2_mulEq_1_0_0 A a b c d h (q_05_symm_1_0_0 _ _ _ k)) (q_05_symm_1_0_0 _ _ _ l)
#print axioms q_s2_2_mulEq_triple_0_0

-- q_s2_2_div_1_0
noncomputable abbrev q_s2_2_div_1_0_s1 (a b c : Nat) (h : 0 < a ∧ a * c = a * b) : 0 < a → a * b = a * c → b = c := Nat.mul_left_cancel
#print axioms q_s2_2_div_1_0_s1
theorem q_s2_2_div_1_0_0 (a b c : Nat) (h : 0 < a ∧ a * c = a * b) : b = c := Nat.mul_left_cancel (q_03_project_1_0_0 _ _ h) (q_05_symm_1_0_0 _ _ _ (q_03_project_right_0_0 _ _ h))
#print axioms q_s2_2_div_1_0_0

-- q_s2_2_power_1_0
noncomputable def q_s2_2_power_1_0_0 (a : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat) q_s2_1_unit_1_0_0 (fun (x : Nat) => fun (x₂ : Nat) => q_s2_2_mul_1_0_0 x₂ a)
#print axioms q_s2_2_power_1_0_0
theorem q_s2_2_power_1_0_0_law1 (a : Nat) : q_s2_2_power_1_0_0 a 0 = 1 := rfl
#print axioms q_s2_2_power_1_0_0_law1
theorem q_s2_2_power_1_0_0_law2 (a : Nat) : ∀ n : Nat, q_s2_2_power_1_0_0 a (n+1) = q_s2_2_power_1_0_0 a n * a := fun n => q_s2_2_mul_1_0_0_law3 (q_s2_2_power_1_0_0 a n) a
#print axioms q_s2_2_power_1_0_0_law2
theorem q_s2_2_power_1_0_0_law3 (a : Nat) : ∀ n : Nat, q_s2_2_power_1_0_0 a n = a ^ n := fun n => by induction n with
  | zero => rfl
  | succ n ih => exact Eq.trans (q_s2_2_power_1_0_0_law2 a n) (congrArg (fun v => v * a) ih)
#print axioms q_s2_2_power_1_0_0_law3
theorem q_s2_2_power_1_0_0_law4 (a : Nat) : ∀ n : Nat, a ^ (n+1) = a ^ n * a := fun n => Eq.trans (Eq.symm (q_s2_2_power_1_0_0_law3 a (n+1))) (Eq.trans (q_s2_2_power_1_0_0_law2 a n) (congrArg (fun v => v * a) (q_s2_2_power_1_0_0_law3 a n)))
#print axioms q_s2_2_power_1_0_0_law4
noncomputable def q_s2_2_power_1_0_alt_0 (a : Nat) : Nat → Nat := q_07_rec_iterate_0_0 _ q_s2_1_unit_1_0_0 (fun (x : Nat) => q_s2_2_mul_1_0_0 x a)
#print axioms q_s2_2_power_1_0_alt_0
theorem q_s2_2_power_1_0_alt_0_law1 (a : Nat) : q_s2_2_power_1_0_alt_0 a 0 = 1 := rfl
#print axioms q_s2_2_power_1_0_alt_0_law1
theorem q_s2_2_power_1_0_alt_0_law2 (a : Nat) : ∀ n : Nat, q_s2_2_power_1_0_alt_0 a (n+1) = q_s2_2_power_1_0_alt_0 a n * a := fun n => q_s2_2_mul_1_0_0_law3 (q_s2_2_power_1_0_alt_0 a n) a
#print axioms q_s2_2_power_1_0_alt_0_law2
theorem q_s2_2_power_1_0_alt_0_law3 (a : Nat) : ∀ n : Nat, q_s2_2_power_1_0_alt_0 a n = a ^ n := fun n => by induction n with
  | zero => rfl
  | succ n ih => exact Eq.trans (q_s2_2_power_1_0_alt_0_law2 a n) (congrArg (fun v => v * a) ih)
#print axioms q_s2_2_power_1_0_alt_0_law3
theorem q_s2_2_power_1_0_alt_0_law4 (a : Nat) : ∀ n : Nat, a ^ (n+1) = a ^ n * a := fun n => Eq.trans (Eq.symm (q_s2_2_power_1_0_alt_0_law3 a (n+1))) (Eq.trans (q_s2_2_power_1_0_alt_0_law2 a n) (congrArg (fun v => v * a) (q_s2_2_power_1_0_alt_0_law3 a n)))
#print axioms q_s2_2_power_1_0_alt_0_law4

-- q_s2_2_machine_1_0
noncomputable abbrev q_s2_2_machine_1_0_s0  : Nat := 2
#print axioms q_s2_2_machine_1_0_s0
noncomputable abbrev q_s2_2_machine_1_0_s1  : Nat := 3
#print axioms q_s2_2_machine_1_0_s1
noncomputable def q_s2_2_machine_1_0_0  : Nat := q_s2_2_count_1_0_0 (q_s2_2_power_1_0_0 2 3) q_s2_1_unit_1_0_0
#print axioms q_s2_2_machine_1_0_0
theorem q_s2_2_machine_1_0_0_law0  : q_s2_2_machine_1_0_0 = 9 := rfl
#print axioms q_s2_2_machine_1_0_0_law0

-- q_s2_2_machine_1_1
noncomputable abbrev q_s2_2_machine_1_1_s0  : Nat := 3
#print axioms q_s2_2_machine_1_1_s0
noncomputable abbrev q_s2_2_machine_1_1_s1  : Nat := 2
#print axioms q_s2_2_machine_1_1_s1
noncomputable def q_s2_2_machine_1_1_0  : Nat := q_s2_2_count_1_0_0 (q_s2_2_power_1_0_0 3 2) q_s2_1_unit_1_0_0
#print axioms q_s2_2_machine_1_1_0
theorem q_s2_2_machine_1_1_0_law0  : q_s2_2_machine_1_1_0 = 10 := rfl
#print axioms q_s2_2_machine_1_1_0_law0

-- q_s2_2_machine_1_2
noncomputable abbrev q_s2_2_machine_1_2_s0  : Nat := 4
#print axioms q_s2_2_machine_1_2_s0
noncomputable abbrev q_s2_2_machine_1_2_s1  : Nat := 0
#print axioms q_s2_2_machine_1_2_s1
noncomputable def q_s2_2_machine_1_2_0  : Nat := q_s2_2_count_1_0_0 (q_s2_2_power_1_0_0 4 0) q_s2_1_unit_1_0_0
#print axioms q_s2_2_machine_1_2_0
theorem q_s2_2_machine_1_2_0_law0  : q_s2_2_machine_1_2_0 = 2 := rfl
#print axioms q_s2_2_machine_1_2_0_law0

-- q_s2_2_machine_1_3
noncomputable abbrev q_s2_2_machine_1_3_s0  : Nat := 0
#print axioms q_s2_2_machine_1_3_s0
noncomputable abbrev q_s2_2_machine_1_3_s1  : Nat := 0
#print axioms q_s2_2_machine_1_3_s1
noncomputable def q_s2_2_machine_1_3_0  : Nat := q_s2_2_count_1_0_0 (q_s2_2_power_1_0_0 0 0) q_s2_1_unit_1_0_0
#print axioms q_s2_2_machine_1_3_0
theorem q_s2_2_machine_1_3_0_law0  : q_s2_2_machine_1_3_0 = 2 := rfl
#print axioms q_s2_2_machine_1_3_0_law0

-- q_s2_2_machine_1_4
noncomputable abbrev q_s2_2_machine_1_4_s0  : Nat := 0
#print axioms q_s2_2_machine_1_4_s0
noncomputable abbrev q_s2_2_machine_1_4_s1  : Nat := 2
#print axioms q_s2_2_machine_1_4_s1
noncomputable def q_s2_2_machine_1_4_0  : Nat := q_s2_2_count_1_0_0 (q_s2_2_power_1_0_0 0 2) q_s2_1_unit_1_0_0
#print axioms q_s2_2_machine_1_4_0
theorem q_s2_2_machine_1_4_0_law0  : q_s2_2_machine_1_4_0 = 1 := rfl
#print axioms q_s2_2_machine_1_4_0_law0

-- q_s2_2_machine_exchange_0
theorem q_s2_2_machine_exchange_0_0 (a : Nat) (n : Nat) : a ^ n + 1 = 1 + a ^ n := q_s2_2_comm_all_0_0 ((a ^ n)) q_s2_1_unit_1_0_0
#print axioms q_s2_2_machine_exchange_0_0

-- q_s2_2_pow_1_0
noncomputable abbrev q_s2_2_pow_1_0_s0 (a b : Nat) : a ^ Nat.succ b = a ^ b * a := q_s2_2_power_1_0_0_law4 a b
#print axioms q_s2_2_pow_1_0_s0
noncomputable abbrev q_s2_2_pow_1_0_s1 (a b : Nat) : a ^ b * a = a * a ^ b := Nat.mul_comm (a^b) a
#print axioms q_s2_2_pow_1_0_s1
theorem q_s2_2_pow_1_0_0 (a b : Nat) : a * a ^ b = a ^ Nat.succ b := q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ ((show a ^ Nat.succ b = a ^ b * a from q_s2_2_power_1_0_0_law4 a b)) (Nat.mul_comm (a^b) a))
#print axioms q_s2_2_pow_1_0_0

-- q_s2_2_pow_2_0
noncomputable abbrev q_s2_2_pow_2_0_s0 (a b : Nat) : a ^ (b + 1 + 1) = a ^ (b + 1) * a := q_s2_2_power_1_0_0_law4 a (b+1)
#print axioms q_s2_2_pow_2_0_s0
noncomputable abbrev q_s2_2_pow_2_0_s1 (a b : Nat) : a ^ (b + 1) = a ^ b * a := q_s2_2_power_1_0_0_law4 a b
#print axioms q_s2_2_pow_2_0_s1
noncomputable abbrev q_s2_2_pow_2_0_s2 (a b : Nat) : a ^ b * a * a = a ^ b * (a * a) := Nat.mul_assoc (a^b) a a
#print axioms q_s2_2_pow_2_0_s2
theorem q_s2_2_pow_2_0_0 (a b : Nat) : a ^ (b + 1 + 1) = a ^ b * (a * a) := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => a ^ (b + 1 + 1) = w * a) ((show a ^ (b + 1 + 1) = a ^ (b + 1) * a from q_s2_2_power_1_0_0_law4 a (b+1))) ((show a ^ (b + 1) = a ^ b * a from q_s2_2_power_1_0_0_law4 a b))) (Nat.mul_assoc (a^b) a a)
#print axioms q_s2_2_pow_2_0_0

-- q_s2_2_frame_1_0
noncomputable abbrev q_s2_2_frame_1_0_s2 (a b c d x y : Nat) (h : a = x) (k : y = d) : Nat := (a + b) * (c + d)
#print axioms q_s2_2_frame_1_0_s2
noncomputable abbrev q_s2_2_frame_1_0_s3 (a b c d x y : Nat) (h : a = x) (k : y = d) : Nat := b
#print axioms q_s2_2_frame_1_0_s3
noncomputable abbrev q_s2_2_frame_1_0_s4 (a b c d x y : Nat) (h : a = x) (k : y = d) : Nat := c
#print axioms q_s2_2_frame_1_0_s4
theorem q_s2_2_frame_1_0_0 (a b c d x y : Nat) (h : a = x) (k : y = d) : (a + b) * (c + d) = (x + b) * (c + y) := Eq.rec (motive := fun w _ => (a + b) * (c + d) = (x + b) * (c + w)) (Eq.rec (motive := fun w _ => (a + b) * (c + d) = (w + b) * (c + d)) (Eq.refl ((a + b) * (c + d))) h) (q_05_symm_1_0_0 _ _ _ k)
#print axioms q_s2_2_frame_1_0_0
theorem q_s2_2_frame_1_0_alt_0 (a b c d x y : Nat) (h : a = x) (k : y = d) : (a + b) * (c + d) = (x + b) * (c + y) := q_s2_2_mulEq_1_0_0 _ _ _ _ _ (q_s2_2_addEq_1_0_0 _ _ _ _ _ h (Eq.refl b)) (q_s2_2_addEq_1_0_0 _ _ _ _ _ (Eq.refl c) (q_05_symm_1_0_0 _ _ _ k))
#print axioms q_s2_2_frame_1_0_alt_0

-- q_s2_3_minimum_1_0
noncomputable abbrev q_s2_3_minimum_1_0_s2 (A : Type) [LinearOrder A] (a b : A) (h : a ≤ b) (k : b ≤ a) : a ≤ b → min a b = a := Q.toMin a b
#print axioms q_s2_3_minimum_1_0_s2
noncomputable abbrev q_s2_3_minimum_1_0_s3 (A : Type) [LinearOrder A] (a b : A) (h : a ≤ b) (k : b ≤ a) : b ≤ a → min b a = b := Q.toMin b a
#print axioms q_s2_3_minimum_1_0_s3
noncomputable abbrev q_s2_3_minimum_1_0_s4 (A : Type) [LinearOrder A] (a b : A) (h : a ≤ b) (k : b ≤ a) : min a b = min b a := min_comm a b
#print axioms q_s2_3_minimum_1_0_s4
theorem q_s2_3_minimum_1_0_0 (A : Type) [LinearOrder A] (a b : A) (h : a ≤ b) (k : b ≤ a) : a = b := q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Q.toMin a b h)) (min_comm a b)) (Q.toMin b a k)
#print axioms q_s2_3_minimum_1_0_0

-- q_s2_3_minimum_chain_0
noncomputable abbrev q_s2_3_minimum_chain_0_s2 (A : Type) [LinearOrder A] (a b c : A) (h : a ≤ b) (k : b ≤ c) : a ≤ b → min a b = a := Q.toMin a b
#print axioms q_s2_3_minimum_chain_0_s2
noncomputable abbrev q_s2_3_minimum_chain_0_s3 (A : Type) [LinearOrder A] (a b c : A) (h : a ≤ b) (k : b ≤ c) : b ≤ c → min b c = b := Q.toMin b c
#print axioms q_s2_3_minimum_chain_0_s3
noncomputable abbrev q_s2_3_minimum_chain_0_s4 (A : Type) [LinearOrder A] (a b c : A) (h : a ≤ b) (k : b ≤ c) : min (min a b) c = min a (min b c) := min_assoc a b c
#print axioms q_s2_3_minimum_chain_0_s4
noncomputable abbrev q_s2_3_minimum_chain_0_s5 (A : Type) [LinearOrder A] (a b c : A) (h : a ≤ b) (k : b ≤ c) : min a c = a → a ≤ c := Q.fromMin a c
#print axioms q_s2_3_minimum_chain_0_s5
theorem q_s2_3_minimum_chain_0_0 (A : Type) [LinearOrder A] (a b c : A) (h : a ≤ b) (k : b ≤ c) : a ≤ c := Q.fromMin a c (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => min a c = min a w) (Eq.rec (motive := fun w _ => min w c = min a (min b c)) (min_assoc a b c) (Q.toMin a b h)) (Q.toMin b c k)) (Q.toMin a b h))
#print axioms q_s2_3_minimum_chain_0_0

-- q_s2_3_chain_1_0
theorem q_s2_3_chain_1_0_0 (a b c : Nat) (h : b ≤ c) (k : a ≤ b) : a ≤ c := q_s2_3_minimum_chain_0_0 _ _ _ _ k h
#print axioms q_s2_3_chain_1_0_0

-- q_s2_3_chain_2_0
theorem q_s2_3_chain_2_0_0 (a b c d : Nat) (h : a ≤ b ∧ c ≤ d) (k : b ≤ c) : a ≤ d := q_s2_3_minimum_chain_0_0 _ _ _ _ (q_03_project_1_0_0 _ _ h) (q_s2_3_minimum_chain_0_0 _ _ _ _ k (q_03_project_right_0_0 _ _ h))
#print axioms q_s2_3_chain_2_0_0

-- q_s2_3_chain_cycle_0
theorem q_s2_3_chain_cycle_0_0 (a b c : Nat) (h : a ≤ b) (k : b ≤ c) (l : c ≤ a) : b = a := q_s2_3_minimum_1_0_0 _ _ _ (q_s2_3_minimum_chain_0_0 _ _ _ _ k l) h
#print axioms q_s2_3_chain_cycle_0_0

-- q_s2_3_move_closed_0
noncomputable abbrev q_s2_3_move_closed_0_s3 (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (ca : d + c ≤ d + a) : a ≤ b → d + a ≤ d + b := Q.move d
#print axioms q_s2_3_move_closed_0_s3
noncomputable abbrev q_s2_3_move_closed_0_s4 (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (ca : d + c ≤ d + a) : b ≤ c → d + b ≤ d + c := Q.move d
#print axioms q_s2_3_move_closed_0_s4
theorem q_s2_3_move_closed_0_0 (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (ca : d + c ≤ d + a) : d + b = d + a := q_s2_3_minimum_1_0_0 _ _ _ (q_s2_3_minimum_chain_0_0 _ _ _ _ (Q.move d bc) ca) (Q.move d ab)
#print axioms q_s2_3_move_closed_0_0

-- q_s2_3_order_1_0
noncomputable abbrev q_s2_3_order_1_0_s0 (a b : Nat) (f : a ≤ b → a = b) (g : b ≤ a → b = a) : a ≤ b ∨ b ≤ a := Nat.le_total a b
#print axioms q_s2_3_order_1_0_s0
theorem q_s2_3_order_1_0_0 (a b : Nat) (f : a ≤ b → a = b) (g : b ≤ a → b = a) : a = b := (fun z₀ => Or.elim z₀ f (fun (h : b ≤ a) => q_05_symm_1_0_0 _ _ _ (g h))) (Nat.le_total a b)
#print axioms q_s2_3_order_1_0_0

-- q_s2_3_strict_1_0
noncomputable abbrev q_s2_3_strict_1_0_s1 (a b c : Nat) (h : a ≤ b ∧ b ≤ c) : c < a → a ≤ c → False := Nat.not_le_of_lt
#print axioms q_s2_3_strict_1_0_s1
theorem q_s2_3_strict_1_0_0 (a b c : Nat) (h : a ≤ b ∧ b ≤ c) : c < a → False := fun (h₂ : c < a) => Nat.not_le_of_lt h₂ (q_s2_3_minimum_chain_0_0 _ _ _ _ (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ h))
#print axioms q_s2_3_strict_1_0_0

-- q_s2_3_min_warmup_0
noncomputable abbrev q_s2_3_min_warmup_0_s2 (P : Nat → Prop) (e : ∃ n : Nat, P n) (down : Q.Falls P) : Q.Falls P → (∃ n : Nat, P n) → False := Q.descent P
#print axioms q_s2_3_min_warmup_0_s2
theorem q_s2_3_min_warmup_0_0 (P : Nat → Prop) (e : ∃ n : Nat, P n) (down : Q.Falls P) : False := Q.descent P down e
#print axioms q_s2_3_min_warmup_0_0

-- q_s2_3_min_1_0
noncomputable abbrev q_s2_3_min_1_0_s1 (P : Nat → Prop) (e : ∃ n : Nat, P n) : (Q.Least P → False) → Q.Falls P := Q.smaller P
#print axioms q_s2_3_min_1_0_s1
noncomputable abbrev q_s2_3_min_1_0_s2 (P : Nat → Prop) (e : ∃ n : Nat, P n) : Q.Falls P → (∃ n : Nat, P n) → False := Q.descent P
#print axioms q_s2_3_min_1_0_s2
theorem q_s2_3_min_1_0_0 (P : Nat → Prop) (e : ∃ n : Nat, P n) : Q.Least P := (fun z₀ => Or.elim z₀ (fun (h : Q.Least P) => h) (fun (h₂ : Q.Least P → False) => False.elim (Q.descent P (Q.smaller P h₂) e))) (Classical.em (Q.Least P))
#print axioms q_s2_3_min_1_0_0

-- q_s2_4_sign_1_0
noncomputable abbrev q_s2_4_sign_1_0_s0 (n : Nat) : Int.negSucc n = -Int.ofNat (Nat.succ n) := Q.sign n
#print axioms q_s2_4_sign_1_0_s0
theorem q_s2_4_sign_1_0_0 (n : Nat) : -Int.ofNat (Nat.succ n) = Int.negSucc n := q_05_symm_1_0_0 _ _ _ (Q.sign n)
#print axioms q_s2_4_sign_1_0_0

-- q_s2_4_sign_2_0
noncomputable abbrev q_s2_4_sign_2_0_s1 (a b : Int) (h : -a = -b) : Int.neg (-a) = a := Int.neg_neg a
#print axioms q_s2_4_sign_2_0_s1
noncomputable abbrev q_s2_4_sign_2_0_s2 (a b : Int) (h : -a = -b) : Int.neg (-b) = b := Int.neg_neg b
#print axioms q_s2_4_sign_2_0_s2
noncomputable abbrev q_s2_4_sign_2_0_s3 (a b : Int) (h : -a = -b) : Int → Int := Int.neg
#print axioms q_s2_4_sign_2_0_s3
theorem q_s2_4_sign_2_0_0 (a b : Int) (h : -a = -b) : a = b := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Int.neg_neg a)) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ Int.neg _ h) (Int.neg_neg b))
#print axioms q_s2_4_sign_2_0_0

-- q_s2_4_difference_inverse_0
noncomputable abbrev q_s2_4_difference_inverse_0_s0 (a : Int) : a + -a = 0 := Q.opposite a
#print axioms q_s2_4_difference_inverse_0_s0
noncomputable abbrev q_s2_4_difference_inverse_0_s1 (a : Int) : -a + a = a + -a := Int.add_comm (-a) a
#print axioms q_s2_4_difference_inverse_0_s1
theorem q_s2_4_difference_inverse_0_0 (a : Int) : -a + a = 0 := q_05_trans_1_0_0 _ _ _ _ (Int.add_comm (-a) a) (Q.opposite a)
#print axioms q_s2_4_difference_inverse_0_0

-- q_s2_4_difference_1_0
noncomputable abbrev q_s2_4_difference_1_0_s0 (a b : Int) : a - b = a + -b := Int.sub_eq_add_neg
#print axioms q_s2_4_difference_1_0_s0
noncomputable abbrev q_s2_4_difference_1_0_s1 (a b : Int) : a + -b = -b + a := Int.add_comm a (-b)
#print axioms q_s2_4_difference_1_0_s1
theorem q_s2_4_difference_1_0_0 (a b : Int) : -b + a = a - b := q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ Int.sub_eq_add_neg (Int.add_comm a (-b)))
#print axioms q_s2_4_difference_1_0_0

-- q_s2_4_difference_recover_0
noncomputable abbrev q_s2_4_difference_recover_0_s1 (a b c : Int) (e : a - b = c) : a - b + b = a := Int.sub_add_cancel a b
#print axioms q_s2_4_difference_recover_0_s1
noncomputable abbrev q_s2_4_difference_recover_0_s2 (a b c : Int) (e : a - b = c) : c + b = b + c := Int.add_comm c b
#print axioms q_s2_4_difference_recover_0_s2
noncomputable abbrev q_s2_4_difference_recover_0_s3 (a b c : Int) (e : a - b = c) : b + c - c = b := Int.add_sub_cancel b c
#print axioms q_s2_4_difference_recover_0_s3
theorem q_s2_4_difference_recover_0_0 (a b c : Int) (e : a - b = c) : a - c = b := Eq.rec (motive := fun w _ => w - c = b) (Int.add_sub_cancel b c) (q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => w + b = a) (Int.sub_add_cancel a b) e)) (Int.add_comm c b)))
#print axioms q_s2_4_difference_recover_0_0

-- q_s2_4_times_1_0
noncomputable abbrev q_s2_4_times_1_0_s0 (a b c : Int) (h : c = -b) : a * -b = -(a * b) := Int.mul_neg a b
#print axioms q_s2_4_times_1_0_s0
noncomputable abbrev q_s2_4_times_1_0_s1 (a b c : Int) (h : c = -b) : -a * b = -(a * b) := Int.neg_mul a b
#print axioms q_s2_4_times_1_0_s1
theorem q_s2_4_times_1_0_0 (a b c : Int) (h : c = -b) : -a * b = a * c := Eq.rec (motive := fun w _ => -a * b = a * w) (q_05_trans_1_0_0 _ _ _ _ (Int.neg_mul a b) (q_05_symm_1_0_0 _ _ _ (Int.mul_neg a b))) (q_05_symm_1_0_0 _ _ _ h)
#print axioms q_s2_4_times_1_0_0

-- q_s2_4_abs_common_0
noncomputable abbrev q_s2_4_abs_common_0_s0 (a b : Int) : b - a = -(a - b) := Q.subFlip a b
#print axioms q_s2_4_abs_common_0_s0
noncomputable abbrev q_s2_4_abs_common_0_s1 (a b : Int) : Int → Nat := Int.natAbs
#print axioms q_s2_4_abs_common_0_s1
noncomputable abbrev q_s2_4_abs_common_0_s2 (a b : Int) : Int.natAbs (-(a - b)) = Int.natAbs (a - b) := Int.natAbs_neg (a-b)
#print axioms q_s2_4_abs_common_0_s2
noncomputable abbrev q_s2_4_abs_common_0_s3 (a b : Int) : Nat := Int.natAbs (a - b)
#print axioms q_s2_4_abs_common_0_s3
theorem q_s2_4_abs_common_0_0 (a b : Int) : ∃ r : Nat, Int.natAbs (b - a) = r ∧ Int.natAbs (a - b) = r := Exists.intro (Int.natAbs (a - b)) (And.intro (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ Int.natAbs _ (Q.subFlip a b)) (Int.natAbs_neg (a-b))) (Eq.refl (Int.natAbs (a - b))))
#print axioms q_s2_4_abs_common_0_0

-- q_s2_4_square_1_0
noncomputable abbrev q_s2_4_square_1_0_s1 (a b : Int) (h : a * a = b * b) : Int → Nat := Int.natAbs
#print axioms q_s2_4_square_1_0_s1
noncomputable abbrev q_s2_4_square_1_0_s2 (a b : Int) (h : a * a = b * b) : Int.natAbs (a * a) = Int.natAbs a * Int.natAbs a := Int.natAbs_mul a a
#print axioms q_s2_4_square_1_0_s2
noncomputable abbrev q_s2_4_square_1_0_s3 (a b : Int) (h : a * a = b * b) : Int.natAbs (b * b) = Int.natAbs b * Int.natAbs b := Int.natAbs_mul b b
#print axioms q_s2_4_square_1_0_s3
theorem q_s2_4_square_1_0_0 (a b : Int) (h : a * a = b * b) : Int.natAbs a * Int.natAbs a = Int.natAbs b * Int.natAbs b := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Int.natAbs_mul a a)) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ Int.natAbs _ h) (Int.natAbs_mul b b))
#print axioms q_s2_4_square_1_0_0

-- q_s2_5_fraction_1_0
noncomputable abbrev q_s2_5_fraction_1_0_s3 (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0) (h : c * b = a * d) : b ≠ 0 ∧ d ≠ 0 → a * d = c * b → Rat.divInt a b = Rat.divInt c d := Q.cross a b c d
#print axioms q_s2_5_fraction_1_0_s3
theorem q_s2_5_fraction_1_0_0 (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0) (h : c * b = a * d) : Rat.divInt a b = Rat.divInt c d := Q.cross a b c d (And.intro hb hd) (q_05_symm_1_0_0 _ _ _ h)
#print axioms q_s2_5_fraction_1_0_0

-- q_s2_5_inverse_1_0
noncomputable abbrev q_s2_5_inverse_1_0_s0 (a : Rat) : a ≠ 0 → a * a⁻¹ = 1 := Rat.mul_inv_cancel a
#print axioms q_s2_5_inverse_1_0_s0
noncomputable abbrev q_s2_5_inverse_1_0_s1 (a : Rat) : a⁻¹ * a = a * a⁻¹ := Rat.mul_comm (a⁻¹) a
#print axioms q_s2_5_inverse_1_0_s1
theorem q_s2_5_inverse_1_0_0 (a : Rat) : a ≠ 0 → a⁻¹ * a = 1 := fun (h : a ≠ 0) => q_05_trans_1_0_0 _ _ _ _ (Rat.mul_comm (a⁻¹) a) (Rat.mul_inv_cancel a h)
#print axioms q_s2_5_inverse_1_0_0

-- q_s2_5_inverse_divide_0
noncomputable abbrev q_s2_5_inverse_divide_0_s0 (a : Rat) : a / a = a * a⁻¹ := Rat.div_def a a
#print axioms q_s2_5_inverse_divide_0_s0
noncomputable abbrev q_s2_5_inverse_divide_0_s1 (a : Rat) : a * a⁻¹ = a⁻¹ * a := Rat.mul_comm a (a⁻¹)
#print axioms q_s2_5_inverse_divide_0_s1
noncomputable abbrev q_s2_5_inverse_divide_0_s2 (a : Rat) : a ≠ 0 → a⁻¹ * a = 1 := q_s2_5_inverse_1_0_0 a
#print axioms q_s2_5_inverse_divide_0_s2
theorem q_s2_5_inverse_divide_0_0 (a : Rat) : a ≠ 0 → a / a = 1 := fun (h : a ≠ 0) => q_05_trans_1_0_0 _ _ _ _ (Rat.div_def a a) (q_05_trans_1_0_0 _ _ _ _ (Rat.mul_comm a (a⁻¹)) (q_s2_5_inverse_1_0_0 a h))
#print axioms q_s2_5_inverse_divide_0_0

-- q_s2_5_sum_double_0
noncomputable abbrev q_s2_5_sum_double_0_s0 (a b : Rat) : (a + b) * 2 = a * 2 + b * 2 := Rat.add_mul a b 2
#print axioms q_s2_5_sum_double_0_s0
noncomputable abbrev q_s2_5_sum_double_0_s1 (a b : Rat) : b * 2 = b + b := Q.two b
#print axioms q_s2_5_sum_double_0_s1
noncomputable abbrev q_s2_5_sum_double_0_s2 (a b : Rat) : (a + b) * 2 = a + b + (a + b) := Q.two (a+b)
#print axioms q_s2_5_sum_double_0_s2
noncomputable abbrev q_s2_5_sum_double_0_s3 (a b : Rat) : a * 2 = a + a := Q.two a
#print axioms q_s2_5_sum_double_0_s3
theorem q_s2_5_sum_double_0_0 (a b : Rat) : a + a + (b + b) = a + b + (a + b) := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => (a + b) * 2 = a + a + w) (Eq.rec (motive := fun w _ => (a + b) * 2 = w + b * 2) (Rat.add_mul a b 2) (Q.two a)) (Q.two b))) (Q.two (a+b))
#print axioms q_s2_5_sum_double_0_0

-- q_s2_5_field_structure_0
noncomputable abbrev q_s2_5_field_structure_0_s0  : Q.AddLaws := Q.ratAdd
#print axioms q_s2_5_field_structure_0_s0
noncomputable abbrev q_s2_5_field_structure_0_s1  : Q.MulLaws := Q.ratMul
#print axioms q_s2_5_field_structure_0_s1
noncomputable abbrev q_s2_5_field_structure_0_s2  : Q.Distrib := Rat.mul_add
#print axioms q_s2_5_field_structure_0_s2
noncomputable abbrev q_s2_5_field_structure_0_s3  : Q.AddLaws ∧ (Q.MulLaws ∧ Q.Distrib) → Q.RingLaws := Q.pack
#print axioms q_s2_5_field_structure_0_s3
noncomputable abbrev q_s2_5_field_structure_0_s4  : Q.Inverses := q_s2_5_inverse_1_0_0
#print axioms q_s2_5_field_structure_0_s4
noncomputable abbrev q_s2_5_field_structure_0_s5  : (0 : Rat) ≠ 1 := Q.distinct
#print axioms q_s2_5_field_structure_0_s5
noncomputable abbrev q_s2_5_field_structure_0_s6  : Q.RingLaws → Q.Inverses → ((0 : Rat) ≠ 1) → Q.FieldLaws := Q.makeField
#print axioms q_s2_5_field_structure_0_s6
theorem q_s2_5_field_structure_0_0  : Q.RingLaws := Q.pack (And.intro Q.ratAdd (And.intro Q.ratMul Rat.mul_add))
#print axioms q_s2_5_field_structure_0_0
theorem q_s2_5_field_structure_0_1  : Q.FieldLaws := Q.makeField (Q.pack (And.intro Q.ratAdd (And.intro Q.ratMul Rat.mul_add))) q_s2_5_inverse_1_0_0 Q.distinct
#print axioms q_s2_5_field_structure_0_1

-- q_s2_5_dense_1_0
noncomputable abbrev q_s2_5_dense_1_0_s1 (a b : Rat) (h : a < b) : a < b → a + a < a + b := Q.ratMoveL a b
#print axioms q_s2_5_dense_1_0_s1
noncomputable abbrev q_s2_5_dense_1_0_s2 (a b : Rat) (h : a < b) : a + a < a + b → a < mid a b := Q.low a b
#print axioms q_s2_5_dense_1_0_s2
noncomputable abbrev q_s2_5_dense_1_0_s3 (a b : Rat) (h : a < b) : a < b → a + b < b + b := Q.ratMoveR a b
#print axioms q_s2_5_dense_1_0_s3
noncomputable abbrev q_s2_5_dense_1_0_s4 (a b : Rat) (h : a < b) : a + b < b + b → mid a b < b := Q.high a b
#print axioms q_s2_5_dense_1_0_s4
theorem q_s2_5_dense_1_0_0 (a b : Rat) (h : a < b) : a < mid a b := Q.low a b (Q.ratMoveL a b h)
#print axioms q_s2_5_dense_1_0_0
theorem q_s2_5_dense_1_0_1 (a b : Rat) (h : a < b) : mid a b < b := Q.high a b (Q.ratMoveR a b h)
#print axioms q_s2_5_dense_1_0_1

-- q_s2_5_dense_3_0
noncomputable abbrev q_s2_5_dense_3_0_s1 (a b : Rat) (h : a < b) : Rat := mid a b
#print axioms q_s2_5_dense_3_0_s1
noncomputable abbrev q_s2_5_dense_3_0_s2 (a b : Rat) (h : a < b) : a < b → a < mid a b := q_s2_5_dense_1_0_0 a b
#print axioms q_s2_5_dense_3_0_s2
noncomputable abbrev q_s2_5_dense_3_0_s3 (a b : Rat) (h : a < b) : a < b → mid a b < b := q_s2_5_dense_1_0_1 a b
#print axioms q_s2_5_dense_3_0_s3
theorem q_s2_5_dense_3_0_0 (a b : Rat) (h : a < b) : ∃ x : Rat, a < x ∧ x < b := Exists.intro (mid a b) (And.intro (q_s2_5_dense_1_0_0 a b h) (q_s2_5_dense_1_0_1 a b h))
#print axioms q_s2_5_dense_3_0_0

-- q_s2_5_unique_1_0
noncomputable abbrev q_s2_5_unique_1_0_s2 (a b c : Rat) (h : b * a = 1) (k : a * c = 1) : b * 1 = b := Rat.mul_one b
#print axioms q_s2_5_unique_1_0_s2
noncomputable abbrev q_s2_5_unique_1_0_s3 (a b c : Rat) (h : b * a = 1) (k : a * c = 1) : 1 * c = c := Rat.one_mul c
#print axioms q_s2_5_unique_1_0_s3
noncomputable abbrev q_s2_5_unique_1_0_s4 (a b c : Rat) (h : b * a = 1) (k : a * c = 1) : b * a * c = b * (a * c) := Rat.mul_assoc b a c
#print axioms q_s2_5_unique_1_0_s4
theorem q_s2_5_unique_1_0_0 (a b c : Rat) (h : b * a = 1) (k : a * c = 1) : b = c := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Rat.mul_one b)) (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => 1 * c = b * w) (Eq.rec (motive := fun w _ => w * c = b * (a * c)) (Rat.mul_assoc b a c) h) k)) (Rat.one_mul c))
#print axioms q_s2_5_unique_1_0_0

-- q_s2_6_list_1_0
noncomputable abbrev q_s2_6_list_1_0_s2 (A : Type) (P : List A → Prop) (step : Q.ConsStep P) (e : P []) (head : A) (tail : List A) (ih : P tail) : P [] → Q.ConsStep P → ∀ xs : List A, P xs := Q.lists P
#print axioms q_s2_6_list_1_0_s2
noncomputable abbrev q_s2_6_list_1_0_s6 (A : Type) (P : List A → Prop) (step : Q.ConsStep P) (e : P []) (head : A) (tail : List A) (ih : P tail) : Q.ConsStep P → P tail → P (List.cons head tail) := Q.consAt P head tail
#print axioms q_s2_6_list_1_0_s6
theorem q_s2_6_list_1_0_0 (A : Type) (P : List A → Prop) (step : Q.ConsStep P) (e : P []) (head : A) (tail : List A) (ih : P tail) : P (List.cons head tail) := Q.consAt P head tail step ih
#print axioms q_s2_6_list_1_0_0
theorem q_s2_6_list_1_0_1 (A : Type) (P : List A → Prop) (step : Q.ConsStep P) (e : P []) (head : A) (tail : List A) (ih : P tail) : ∀ xs : List A, P xs := Q.lists P e step
#print axioms q_s2_6_list_1_0_1

-- q_s2_6_prefix_1_0
noncomputable abbrev q_s2_6_prefix_1_0_s1 (P : Nat → Prop) (step : ∀ n : Nat, Q.Before P n → P n) : ∀ n : Nat, Q.Before P n → P n → Q.Before P (Nat.succ n) := Q.extendBefore P
#print axioms q_s2_6_prefix_1_0_s1
theorem q_s2_6_prefix_1_0_0 (P : Nat → Prop) (step : ∀ n : Nat, Q.Before P n → P n) : ∀ n : Nat, Q.Before P n → Q.Before P (Nat.succ n) := fun (x : Nat) => fun (h : Q.Before P x) => Q.extendBefore P x h (step x h)
#print axioms q_s2_6_prefix_1_0_0

-- q_s2_6_prefix_all_0
noncomputable abbrev q_s2_6_prefix_all_0_s1 (P : Nat → Prop) (step : ∀ n : Nat, Q.Before P n → P n) : Q.Before P 0 := Q.emptyBefore P
#print axioms q_s2_6_prefix_all_0_s1
noncomputable abbrev q_s2_6_prefix_all_0_s2 (P : Nat → Prop) (step : ∀ n : Nat, Q.Before P n → P n) : (∀ n : Nat, Q.Before P n → P n) → ∀ n : Nat, Q.Before P n → Q.Before P (Nat.succ n) := q_s2_6_prefix_1_0_0 P
#print axioms q_s2_6_prefix_all_0_s2
theorem q_s2_6_prefix_all_0_0 (P : Nat → Prop) (step : ∀ n : Nat, Q.Before P n → P n) : ∀ n : Nat, P n := fun (x : Nat) => step x (Nat.rec (motive := Q.Before P) (Q.emptyBefore P) (q_s2_6_prefix_1_0_0 P step) x)
#print axioms q_s2_6_prefix_all_0_0

-- q_s2_6_strong_2_0
noncomputable abbrev q_s2_6_strong_2_0_s1 (P : Nat → Prop) (m n : Nat) (hist : ∀ j : Nat, j < n → P j) (h : m < n) : Nat := m
#print axioms q_s2_6_strong_2_0_s1
theorem q_s2_6_strong_2_0_0 (P : Nat → Prop) (m n : Nat) (hist : ∀ j : Nat, j < n → P j) (h : m < n) : P m := hist m h
#print axioms q_s2_6_strong_2_0_0

-- q_s2_6_strong_step_0
theorem q_s2_6_strong_step_0_0 (P R : Nat → Prop) (collect : ∀ n : Nat, (∀ m : Nat, m < n → P m) → R n) (finishStep : ∀ n : Nat, R n → P n) : ∀ n : Nat, P n := q_s2_6_prefix_all_0_0 _ (fun (x : Nat) => fun (h : ∀ m : Nat, m < x → P m) => finishStep x (collect x h))
#print axioms q_s2_6_strong_step_0_0

-- q_s2_6_half_1_0
noncomputable abbrev q_s2_6_half_1_0_s0 (n : Nat) : 0 < n → 1 < 2 → n / 2 < n := Nat.div_lt_self
#print axioms q_s2_6_half_1_0_s0
noncomputable abbrev q_s2_6_half_1_0_s1 (n : Nat) : 1 < 2 := (by decide : 1 < 2)
#print axioms q_s2_6_half_1_0_s1
theorem q_s2_6_half_1_0_0 (n : Nat) : 0 < n → n / 2 < n := fun (h : 0 < n) => Nat.div_lt_self h ((by decide : 1 < 2))
#print axioms q_s2_6_half_1_0_0

-- q_s2_6_half_twice_0
noncomputable abbrev q_s2_6_half_twice_0_s0 (n : Nat) : 0 < n → n / 2 < n := q_s2_6_half_1_0_0 n
#print axioms q_s2_6_half_twice_0_s0
noncomputable abbrev q_s2_6_half_twice_0_s1 (n : Nat) : n / 2 / 2 ≤ n / 2 := Nat.div_le_self (n/2) 2
#print axioms q_s2_6_half_twice_0_s1
noncomputable abbrev q_s2_6_half_twice_0_s2 (n : Nat) : n / 2 / 2 ≤ n / 2 → n / 2 < n → n / 2 / 2 < n := Nat.lt_of_le_of_lt
#print axioms q_s2_6_half_twice_0_s2
theorem q_s2_6_half_twice_0_0 (n : Nat) : 0 < n → n / 2 / 2 < n := fun (h : 0 < n) => Nat.lt_of_le_of_lt (Nat.div_le_self (n/2) 2) (q_s2_6_half_1_0_0 n h)
#print axioms q_s2_6_half_twice_0_0

-- q_s2_6_fix_1_0
noncomputable abbrev q_s2_6_fix_1_0_s0  : Q.Shrinks := q_s2_6_half_1_0_0
#print axioms q_s2_6_fix_1_0_s0
noncomputable abbrev q_s2_6_fix_1_0_s1  : Q.Shrinks → Q.Body := Q.bitsBody
#print axioms q_s2_6_fix_1_0_s1
noncomputable abbrev q_s2_6_fix_1_0_s2  : Q.Body → Nat → Nat := Q.run
#print axioms q_s2_6_fix_1_0_s2
noncomputable def q_s2_6_fix_1_0_0  : Nat → Nat := Q.run (Q.bitsBody q_s2_6_half_1_0_0)
#print axioms q_s2_6_fix_1_0_0
theorem q_s2_6_fix_1_0_0_law1  : Q.BitSpec q_s2_6_fix_1_0_0 := Q.bitsOK q_s2_6_half_1_0_0
#print axioms q_s2_6_fix_1_0_0_law1

-- q_s2_6_fix_value_0
noncomputable abbrev q_s2_6_fix_value_0_s0  : Nat → Nat := q_s2_6_fix_1_0_0
#print axioms q_s2_6_fix_value_0_s0
noncomputable abbrev q_s2_6_fix_value_0_s1  : Q.Shrinks → Q.BitSpec q_s2_6_fix_1_0_0 := Q.bitsOK
#print axioms q_s2_6_fix_value_0_s1
noncomputable abbrev q_s2_6_fix_value_0_s2  : Q.Shrinks := q_s2_6_half_1_0_0
#print axioms q_s2_6_fix_value_0_s2
noncomputable abbrev q_s2_6_fix_value_0_s3  : Q.BitSpec q_s2_6_fix_1_0_0 → q_s2_6_fix_1_0_0 0 = 0 := fun h => h.1
#print axioms q_s2_6_fix_value_0_s3
noncomputable abbrev q_s2_6_fix_value_0_s4  : Q.BitSpec q_s2_6_fix_1_0_0 → q_s2_6_fix_1_0_0 1 = Nat.succ (q_s2_6_fix_1_0_0 0) := fun h => h.2 1 (by decide)
#print axioms q_s2_6_fix_value_0_s4
noncomputable abbrev q_s2_6_fix_value_0_s5  : Nat.succ 0 = 1 := rfl
#print axioms q_s2_6_fix_value_0_s5
theorem q_s2_6_fix_value_0_0  : ∃ f : Nat → Nat, Q.BitSpec f ∧ f 1 = 1 := Exists.intro q_s2_6_fix_1_0_0 (And.intro (Q.bitsOK q_s2_6_half_1_0_0) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => q_s2_6_fix_1_0_0 1 = Nat.succ w) ((show Q.BitSpec q_s2_6_fix_1_0_0 → q_s2_6_fix_1_0_0 1 = Nat.succ (q_s2_6_fix_1_0_0 0) from fun h => h.2 1 (by decide)) (Q.bitsOK q_s2_6_half_1_0_0)) ((show Q.BitSpec q_s2_6_fix_1_0_0 → q_s2_6_fix_1_0_0 0 = 0 from fun h => h.1) (Q.bitsOK q_s2_6_half_1_0_0))) rfl))
#print axioms q_s2_6_fix_value_0_0

-- q_s2_6_parity_1_0
noncomputable abbrev q_s2_6_parity_1_0_s1 (a b : Nat) (h : a * a = 2 * (b * b)) : Nat → Nat := Q.mod2
#print axioms q_s2_6_parity_1_0_s1
noncomputable abbrev q_s2_6_parity_1_0_s2 (a b : Nat) (h : a * a = 2 * (b * b)) : Q.mod2 (a * a) = a % 2 := Q.modTwo a
#print axioms q_s2_6_parity_1_0_s2
noncomputable abbrev q_s2_6_parity_1_0_s3 (a b : Nat) (h : a * a = 2 * (b * b)) : Q.mod2 (2 * (b * b)) = 0 := Q.evenDouble b
#print axioms q_s2_6_parity_1_0_s3
theorem q_s2_6_parity_1_0_0 (a b : Nat) (h : a * a = 2 * (b * b)) : a % 2 = 0 := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Q.modTwo a)) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ Q.mod2 _ h) (Q.evenDouble b))
#print axioms q_s2_6_parity_1_0_0

-- q_s2_6_shrink_warmup_0
theorem q_s2_6_shrink_warmup_0_0 (n : Nat) (k : Nat) (lt : k < n) (newRoot : Q.Root k) : ∃ m : Nat, m < n ∧ Q.Root m := Exists.intro k (And.intro lt newRoot)
#print axioms q_s2_6_shrink_warmup_0_0

-- q_s2_6_shrink_1_0
noncomputable abbrev q_s2_6_shrink_1_0_s0  : Q.EvenRule := q_s2_6_parity_1_0_0
#print axioms q_s2_6_shrink_1_0_s0
noncomputable abbrev q_s2_6_shrink_1_0_s1  : ∀ n : Nat, Q.Root n → Q.EvenRule → Q.Smaller n := Q.reduceAt
#print axioms q_s2_6_shrink_1_0_s1
theorem q_s2_6_shrink_1_0_0  : ∀ n : Nat, Q.Root n → Q.Smaller n := fun (x : Nat) => fun (h : Q.Root x) => Q.reduceAt x h q_s2_6_parity_1_0_0
#print axioms q_s2_6_shrink_1_0_0

-- q_s2_6_min_1_0
noncomputable abbrev q_s2_6_min_1_0_s0  : (∃ n : Nat, Q.Root n) → Q.Least Q.Root := q_s2_3_min_1_0_0 Q.Root
#print axioms q_s2_6_min_1_0_s0
noncomputable abbrev q_s2_6_min_1_0_s1  : Q.Falls Q.Root := q_s2_6_shrink_1_0_0
#print axioms q_s2_6_min_1_0_s1
noncomputable abbrev q_s2_6_min_1_0_s2  : Q.Least Q.Root → Q.Falls Q.Root → False := Q.conflict Q.Root
#print axioms q_s2_6_min_1_0_s2
theorem q_s2_6_min_1_0_0  : (∃ n : Nat, Q.Root n) → False := fun (h : ∃ n : Nat, Q.Root n) => Q.conflict Q.Root (q_s2_3_min_1_0_0 Q.Root h) q_s2_6_shrink_1_0_0
#print axioms q_s2_6_min_1_0_0

-- q_s2_6_sqrt_1_0
noncomputable abbrev q_s2_6_sqrt_1_0_s0 (q : Rat) : 0 < q.den := Q.denPos q
#print axioms q_s2_6_sqrt_1_0_s0
noncomputable abbrev q_s2_6_sqrt_1_0_s1 (q : Rat) : q * q = 2 → q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := Q.clearDen q
#print axioms q_s2_6_sqrt_1_0_s1
noncomputable abbrev q_s2_6_sqrt_1_0_s2 (q : Rat) : 0 < q.den → q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) → Q.Root q.den := Q.asRoot q.num.natAbs q.den
#print axioms q_s2_6_sqrt_1_0_s2
theorem q_s2_6_sqrt_1_0_0 (q : Rat) : q * q = 2 → Q.Root q.den := fun (h : q * q = 2) => Q.asRoot q.num.natAbs q.den (Q.denPos q) (Q.clearDen q h)
#print axioms q_s2_6_sqrt_1_0_0

-- q_s2_6_sqrt_2_0
noncomputable abbrev q_s2_6_sqrt_2_0_s0 (q : Rat) : Nat := q.den
#print axioms q_s2_6_sqrt_2_0_s0
noncomputable abbrev q_s2_6_sqrt_2_0_s1 (q : Rat) : q * q = 2 → Q.Root q.den := q_s2_6_sqrt_1_0_0 q
#print axioms q_s2_6_sqrt_2_0_s1
noncomputable abbrev q_s2_6_sqrt_2_0_s2 (q : Rat) : (∃ n : Nat, Q.Root n) → False := q_s2_6_min_1_0_0
#print axioms q_s2_6_sqrt_2_0_s2
theorem q_s2_6_sqrt_2_0_0 (q : Rat) : q * q = 2 → False := fun (h : q * q = 2) => q_s2_6_min_1_0_0 (Exists.intro q.den (q_s2_6_sqrt_1_0_0 q h))
#print axioms q_s2_6_sqrt_2_0_0

-- q_s3_1_witness_1_0
noncomputable abbrev q_s3_1_witness_1_0_s0  : Nat := 6
#print axioms q_s3_1_witness_1_0_s0
theorem q_s3_1_witness_1_0_trial_s0  : 42 = 6 * 6 → False := by decide
#print axioms q_s3_1_witness_1_0_trial_s0
noncomputable abbrev q_s3_1_witness_1_0_s1  : Nat := 8
#print axioms q_s3_1_witness_1_0_s1
theorem q_s3_1_witness_1_0_trial_s1  : 42 = 6 * 8 → False := by decide
#print axioms q_s3_1_witness_1_0_trial_s1
noncomputable abbrev q_s3_1_witness_1_0_s2  : Nat := 7
#print axioms q_s3_1_witness_1_0_s2
theorem q_s3_1_witness_1_0_trial_s2  : 42 = 6 * 7 := by decide
#print axioms q_s3_1_witness_1_0_trial_s2
theorem q_s3_1_witness_1_0_0  : ∃ k : Nat, 42 = 6 * k := Exists.intro 7 ((show 42 = 6 * 7 from by decide))
#print axioms q_s3_1_witness_1_0_0

-- q_s3_1_witness_2_0
noncomputable abbrev q_s3_1_witness_2_0_s2 (a b c u v : Nat) (hu : b = a * u) (hv : c = b * v) : Nat := u * v
#print axioms q_s3_1_witness_2_0_s2
noncomputable abbrev q_s3_1_witness_2_0_s3 (a b c u v : Nat) (hu : b = a * u) (hv : c = b * v) : a * u * v = a * (u * v) := Nat.mul_assoc a u v
#print axioms q_s3_1_witness_2_0_s3
theorem q_s3_1_witness_2_0_0 (a b c u v : Nat) (hu : b = a * u) (hv : c = b * v) : ∃ k : Nat, c = a * k := Exists.intro (u * v) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => c = w * v) hv hu) (Nat.mul_assoc a u v))
#print axioms q_s3_1_witness_2_0_0

-- q_s3_1_bounds_chain_0
noncomputable abbrev q_s3_1_bounds_chain_0_s2 (a b d m : Nat) (hd : d ∣ a ∧ d ∣ b) (hm : a ∣ m ∧ b ∣ m) : a ∣ m → b ∣ m → Nat.lcm a b ∣ m := Nat.lcm_dvd
#print axioms q_s3_1_bounds_chain_0_s2
noncomputable abbrev q_s3_1_bounds_chain_0_s3 (a b d m : Nat) (hd : d ∣ a ∧ d ∣ b) (hm : a ∣ m ∧ b ∣ m) : d ∣ a → d ∣ b → d ∣ Nat.gcd a b := Nat.dvd_gcd
#print axioms q_s3_1_bounds_chain_0_s3
noncomputable abbrev q_s3_1_bounds_chain_0_s4 (a b d m : Nat) (hd : d ∣ a ∧ d ∣ b) (hm : a ∣ m ∧ b ∣ m) : d ∣ a → a ∣ m → d ∣ m := Nat.dvd_trans
#print axioms q_s3_1_bounds_chain_0_s4
theorem q_s3_1_bounds_chain_0_0 (a b d m : Nat) (hd : d ∣ a ∧ d ∣ b) (hm : a ∣ m ∧ b ∣ m) : d ∣ Nat.gcd a b := And.rec Nat.dvd_gcd hd
#print axioms q_s3_1_bounds_chain_0_0
theorem q_s3_1_bounds_chain_0_1 (a b d m : Nat) (hd : d ∣ a ∧ d ∣ b) (hm : a ∣ m ∧ b ∣ m) : Nat.lcm a b ∣ m := And.rec Nat.lcm_dvd hm
#print axioms q_s3_1_bounds_chain_0_1
theorem q_s3_1_bounds_chain_0_2 (a b d m : Nat) (hd : d ∣ a ∧ d ∣ b) (hm : a ∣ m ∧ b ∣ m) : d ∣ m := Nat.dvd_trans (q_03_project_1_0_0 _ _ hd) (q_03_project_1_0_0 _ _ hm)
#print axioms q_s3_1_bounds_chain_0_2

-- q_s3_1_euclid_1_0
noncomputable abbrev q_s3_1_euclid_1_0_s0  : Nat.gcd 6 24 = 6 := rfl
#print axioms q_s3_1_euclid_1_0_s0
noncomputable abbrev q_s3_1_euclid_1_0_s1  : Nat.gcd 30 84 = Nat.gcd 24 30 := Nat.gcd_rec 30 84
#print axioms q_s3_1_euclid_1_0_s1
noncomputable abbrev q_s3_1_euclid_1_0_s2  : Nat.gcd 6 24 = Nat.gcd 24 30 := (Nat.gcd_rec 24 30).symm
#print axioms q_s3_1_euclid_1_0_s2
theorem q_s3_1_euclid_1_0_0  : Nat.gcd 30 84 = 6 := q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (Nat.gcd_rec 30 84) (q_05_symm_1_0_0 _ _ _ ((Nat.gcd_rec 24 30).symm))) rfl
#print axioms q_s3_1_euclid_1_0_0

-- q_s3_1_euclid_2_0
noncomputable abbrev q_s3_1_euclid_2_0_s0  : Nat := 4
#print axioms q_s3_1_euclid_2_0_s0
theorem q_s3_1_euclid_2_0_trial_s0  : 30 * 4 = 84 + 6 → False := by decide
#print axioms q_s3_1_euclid_2_0_trial_s0
noncomputable abbrev q_s3_1_euclid_2_0_s1  : Nat := 3
#print axioms q_s3_1_euclid_2_0_s1
theorem q_s3_1_euclid_2_0_trial_s1  : 30 * 3 = 84 + 6 := by decide
#print axioms q_s3_1_euclid_2_0_trial_s1
noncomputable abbrev q_s3_1_euclid_2_0_s2  : Nat := 2
#print axioms q_s3_1_euclid_2_0_s2
theorem q_s3_1_euclid_2_0_trial_s2  : 30 * 2 = 84 + 6 → False := by decide
#print axioms q_s3_1_euclid_2_0_trial_s2
noncomputable abbrev q_s3_1_euclid_2_0_s3  : Nat.gcd 30 84 = 6 := q_s3_1_euclid_1_0_0
#print axioms q_s3_1_euclid_2_0_s3
theorem q_s3_1_euclid_2_0_0  : ∃ k : Nat, 30 * k = 84 + Nat.gcd 30 84 := Exists.intro 3 (Eq.rec (motive := fun w _ => 30 * 3 = 84 + w) ((show 30 * 3 = 84 + 6 from by decide)) (q_05_symm_1_0_0 _ _ _ q_s3_1_euclid_1_0_0))
#print axioms q_s3_1_euclid_2_0_0

-- q_s3_1_cancel_1_0
noncomputable abbrev q_s3_1_cancel_1_0_s0  : Nat := 6
#print axioms q_s3_1_cancel_1_0_s0
theorem q_s3_1_cancel_1_0_trial_s0  : 6 ∣ 4 * 6 ∧ 6 ∣ 6 := by decide
#print axioms q_s3_1_cancel_1_0_trial_s0
noncomputable abbrev q_s3_1_cancel_1_0_s1  : Nat := 2
#print axioms q_s3_1_cancel_1_0_s1
theorem q_s3_1_cancel_1_0_trial_s1  : 6 ∣ 4 * 2 → False := by decide
#print axioms q_s3_1_cancel_1_0_trial_s1
noncomputable abbrev q_s3_1_cancel_1_0_s2  : Nat := 3
#print axioms q_s3_1_cancel_1_0_s2
theorem q_s3_1_cancel_1_0_trial_s2  : 6 ∣ 4 * 3 ∧ (6 ∣ 3 → False) := by decide
#print axioms q_s3_1_cancel_1_0_trial_s2
theorem q_s3_1_cancel_1_0_0  : (∀ n : Nat, 6 ∣ 4 * n → 6 ∣ n) → False := fun (h : ∀ n : Nat, 6 ∣ 4 * n → 6 ∣ n) => q_03_project_right_0_0 _ _ ((show 6 ∣ 4 * 3 ∧ (6 ∣ 3 → False) from by decide)) (h 3 (q_03_project_1_0_0 _ _ ((show 6 ∣ 4 * 3 ∧ (6 ∣ 3 → False) from by decide))))
#print axioms q_s3_1_cancel_1_0_0

-- q_s3_1_cancel_2_0
noncomputable abbrev q_s3_1_cancel_2_0_s1 (d a b : Nat) (h : Nat.gcd d a = 1) : Nat.gcd d a = 1 → Nat.Coprime d a := fun h => h
#print axioms q_s3_1_cancel_2_0_s1
noncomputable abbrev q_s3_1_cancel_2_0_s2 (d a b : Nat) (h : Nat.gcd d a = 1) : Nat.Coprime d a → d ∣ a * b → d ∣ b := Nat.Coprime.dvd_of_dvd_mul_left
#print axioms q_s3_1_cancel_2_0_s2
noncomputable abbrev q_s3_1_cancel_2_0_s3 (d a b : Nat) (h : Nat.gcd d a = 1) : Nat.Coprime d b → d ∣ a * b → d ∣ a := Nat.Coprime.dvd_of_dvd_mul_right
#print axioms q_s3_1_cancel_2_0_s3
theorem q_s3_1_cancel_2_0_0 (d a b : Nat) (h : Nat.gcd d a = 1) : d ∣ a * b → d ∣ b := Nat.Coprime.dvd_of_dvd_mul_left ((show Nat.gcd d a = 1 → Nat.Coprime d a from fun h => h) h)
#print axioms q_s3_1_cancel_2_0_0

-- q_s3_2_factor_1_0
noncomputable abbrev q_s3_2_factor_1_0_s0  : Nat := 1
#print axioms q_s3_2_factor_1_0_s0
theorem q_s3_2_factor_1_0_trial_s0  : 1 ∣ 21 ∧ (Nat.Prime 1 → False) := by decide
#print axioms q_s3_2_factor_1_0_trial_s0
noncomputable abbrev q_s3_2_factor_1_0_s1  : Nat := 3
#print axioms q_s3_2_factor_1_0_s1
theorem q_s3_2_factor_1_0_trial_s1  : Nat.Prime 3 ∧ 3 ∣ 21 := by decide
#print axioms q_s3_2_factor_1_0_trial_s1
noncomputable abbrev q_s3_2_factor_1_0_s2  : Nat := 21
#print axioms q_s3_2_factor_1_0_s2
theorem q_s3_2_factor_1_0_trial_s2  : 21 ∣ 21 ∧ (Nat.Prime 21 → False) := by decide
#print axioms q_s3_2_factor_1_0_trial_s2
noncomputable abbrev q_s3_2_factor_1_0_s3  : Nat := 7
#print axioms q_s3_2_factor_1_0_s3
theorem q_s3_2_factor_1_0_trial_s3  : Nat.Prime 7 ∧ 7 ∣ 21 := by decide
#print axioms q_s3_2_factor_1_0_trial_s3
theorem q_s3_2_factor_1_0_0  : ∃ p : Nat, Nat.Prime p ∧ p ∣ 21 := Exists.intro 3 ((show Nat.Prime 3 ∧ 3 ∣ 21 from by decide))
#print axioms q_s3_2_factor_1_0_0
theorem q_s3_2_factor_1_0_alt_0  : ∃ p : Nat, Nat.Prime p ∧ p ∣ 21 := Exists.intro 7 ((show Nat.Prime 7 ∧ 7 ∣ 21 from by decide))
#print axioms q_s3_2_factor_1_0_alt_0

-- q_s3_2_factor_distinct_0
noncomputable abbrev q_s3_2_factor_distinct_0_s0  : Nat := 1
#print axioms q_s3_2_factor_distinct_0_s0
theorem q_s3_2_factor_distinct_0_trial_s0  : 1 ∣ 21 ∧ (Nat.Prime 1 → False) := by decide
#print axioms q_s3_2_factor_distinct_0_trial_s0
noncomputable abbrev q_s3_2_factor_distinct_0_s1  : Nat := 3
#print axioms q_s3_2_factor_distinct_0_s1
theorem q_s3_2_factor_distinct_0_trial_s1  : Nat.Prime 3 ∧ 3 ∣ 21 := by decide
#print axioms q_s3_2_factor_distinct_0_trial_s1
noncomputable abbrev q_s3_2_factor_distinct_0_s2  : Nat := 21
#print axioms q_s3_2_factor_distinct_0_s2
theorem q_s3_2_factor_distinct_0_trial_s2  : 21 ∣ 21 ∧ (Nat.Prime 21 → False) := by decide
#print axioms q_s3_2_factor_distinct_0_trial_s2
noncomputable abbrev q_s3_2_factor_distinct_0_s3  : Nat := 7
#print axioms q_s3_2_factor_distinct_0_s3
theorem q_s3_2_factor_distinct_0_trial_s3  : Nat.Prime 7 ∧ 7 ∣ 21 := by decide
#print axioms q_s3_2_factor_distinct_0_trial_s3
noncomputable abbrev q_s3_2_factor_distinct_0_s4  : 3 = 7 → False := by decide
#print axioms q_s3_2_factor_distinct_0_s4
theorem q_s3_2_factor_distinct_0_0  : (∀ p : Nat, Nat.Prime p ∧ p ∣ 21 → ∀ q : Nat, Nat.Prime q ∧ q ∣ 21 → p = q) → False := fun (h : ∀ p : Nat, Nat.Prime p ∧ p ∣ 21 → (∀ q : Nat, Nat.Prime q ∧ q ∣ 21 → p = q)) => (show 3 = 7 → False from by decide) (h 3 ((show Nat.Prime 3 ∧ 3 ∣ 21 from by decide)) 7 ((show Nat.Prime 7 ∧ 7 ∣ 21 from by decide)))
#print axioms q_s3_2_factor_distinct_0_0

-- q_s3_2_test_1_0
noncomputable abbrev q_s3_2_test_1_0_s1 (n a b : Nat) (prod : a * b = n) : Nat.sqrt n < a → Nat.sqrt n < b → n < a * b := Q.bigFactors n a b
#print axioms q_s3_2_test_1_0_s1
noncomputable abbrev q_s3_2_test_1_0_s2 (n a b : Nat) (prod : a * b = n) : n < n → False := Nat.lt_irrefl n
#print axioms q_s3_2_test_1_0_s2
theorem q_s3_2_test_1_0_0 (n a b : Nat) (prod : a * b = n) : (Nat.sqrt n < a ∧ Nat.sqrt n < b) → False := fun (h : Nat.sqrt n < a ∧ Nat.sqrt n < b) => Nat.lt_irrefl n (Eq.rec (motive := fun w _ => n < w) (And.rec (Q.bigFactors n a b) h) prod)
#print axioms q_s3_2_test_1_0_0

-- q_s3_2_test_2_0
noncomputable abbrev q_s3_2_test_2_0_s0  : 2 ≤ 29 ∧ Q.NoSmall 29 → Nat.Prime 29 := Nat.prime_def_le_sqrt.mpr
#print axioms q_s3_2_test_2_0_s0
noncomputable abbrev q_s3_2_test_2_0_s1  : 2 ≤ 29 := by decide
#print axioms q_s3_2_test_2_0_s1
noncomputable abbrev q_s3_2_test_2_0_s2  : Q.NoSmall 29 := by unfold Q.NoSmall; intro m h k; rw [show Nat.sqrt 29 = 5 from Nat.sqrt_add_eq 5 (show 4 ≤ 5 + 5 by decide)] at k; interval_cases m <;> decide
#print axioms q_s3_2_test_2_0_s2
theorem q_s3_2_test_2_0_0  : Nat.Prime 29 := Nat.prime_def_le_sqrt.mpr (And.intro ((show 2 ≤ 29 from by decide)) ((show Q.NoSmall 29 from by unfold Q.NoSmall; intro m h k; rw [show Nat.sqrt 29 = 5 from Nat.sqrt_add_eq 5 (show 4 ≤ 5 + 5 by decide)] at k; interval_cases m <;> decide)))
#print axioms q_s3_2_test_2_0_0

-- q_s3_2_factorial_1_0
noncomputable abbrev q_s3_2_factorial_1_0_s1 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : p ∣ Nat.factorial n → p ∣ Nat.factorial n + 1 → p ∣ 1 := fun h => (Nat.dvd_add_iff_right h).mpr
#print axioms q_s3_2_factorial_1_0_s1
noncomputable abbrev q_s3_2_factorial_1_0_s2 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : Nat.Prime p → p ∣ 1 → False := Nat.Prime.not_dvd_one
#print axioms q_s3_2_factorial_1_0_s2
theorem q_s3_2_factorial_1_0_0 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : p ∣ Nat.factorial n → False := fun (h : p ∣ Nat.factorial n) => Nat.Prime.not_dvd_one (q_03_project_1_0_0 _ _ hp) ((show p ∣ Nat.factorial n → p ∣ Nat.factorial n + 1 → p ∣ 1 from fun h => (Nat.dvd_add_iff_right h).mpr) h (q_03_project_right_0_0 _ _ hp))
#print axioms q_s3_2_factorial_1_0_0

-- q_s3_2_factorial_2_0
noncomputable abbrev q_s3_2_factorial_2_0_s1 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : Nat.Prime p ∧ p ∣ Nat.factorial n + 1 → p ∣ Nat.factorial n → False := q_s3_2_factorial_1_0_0 n p
#print axioms q_s3_2_factorial_2_0_s1
noncomputable abbrev q_s3_2_factorial_2_0_s2 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : Nat.Prime p → 0 < p := Nat.Prime.pos
#print axioms q_s3_2_factorial_2_0_s2
noncomputable abbrev q_s3_2_factorial_2_0_s3 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : 0 < p → p ≤ n → p ∣ Nat.factorial n := Nat.dvd_factorial
#print axioms q_s3_2_factorial_2_0_s3
noncomputable abbrev q_s3_2_factorial_2_0_s4 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : (p ≤ n → False) → n < p := Nat.lt_of_not_ge
#print axioms q_s3_2_factorial_2_0_s4
theorem q_s3_2_factorial_2_0_0 (n p : Nat) (hp : Nat.Prime p ∧ p ∣ Nat.factorial n + 1) : n < p := Nat.lt_of_not_ge (fun (h : p ≤ n) => q_s3_2_factorial_1_0_0 n p hp (Nat.dvd_factorial (Nat.Prime.pos (q_03_project_1_0_0 _ _ hp)) h))
#print axioms q_s3_2_factorial_2_0_0

-- q_s3_2_infinitude_1_0
noncomputable abbrev q_s3_2_infinitude_1_0_s0 (n : Nat) : 1 < Nat.factorial n + 1 := Nat.succ_lt_succ (Nat.factorial_pos n)
#print axioms q_s3_2_infinitude_1_0_s0
noncomputable abbrev q_s3_2_infinitude_1_0_s1 (n : Nat) : 1 < Nat.factorial n + 1 → (∃ p : Nat, Nat.Prime p ∧ p ∣ Nat.factorial n + 1) := fun h => Nat.exists_prime_and_dvd (ne_of_gt h)
#print axioms q_s3_2_infinitude_1_0_s1
noncomputable abbrev q_s3_2_infinitude_1_0_s2 (n : Nat) : ∀ p : Nat, Nat.Prime p ∧ p ∣ Nat.factorial n + 1 → n < p := q_s3_2_factorial_2_0_0 n
#print axioms q_s3_2_infinitude_1_0_s2
theorem q_s3_2_infinitude_1_0_0 (n : Nat) : ∃ p : Nat, Nat.Prime p ∧ n < p := Exists.elim ((show 1 < Nat.factorial n + 1 → (∃ p : Nat, Nat.Prime p ∧ p ∣ Nat.factorial n + 1) from fun h => Nat.exists_prime_and_dvd (ne_of_gt h)) (Nat.succ_lt_succ (Nat.factorial_pos n))) (fun (x : Nat) => fun (h : Nat.Prime x ∧ x ∣ Nat.factorial n + 1) => Exists.intro x (And.intro (q_03_project_1_0_0 _ _ h) (q_s3_2_factorial_2_0_0 n x h)))
#print axioms q_s3_2_infinitude_1_0_0

-- q_s3_3_multiset_1_0
noncomputable abbrev q_s3_3_multiset_1_0_s0  : Q.Count 12 2 = 2 := by rw [show 12 = 2 * (2 * 3) by decide, Q.countMul _ _ _ (by decide) (by decide), Q.countMul _ _ _ (by decide) (by decide), Q.count2, Q.count3]
#print axioms q_s3_3_multiset_1_0_s0
noncomputable abbrev q_s3_3_multiset_1_0_s1  : Q.Count 18 2 = 1 := by rw [show 18 = 2 * (3 * 3) by decide, Q.countMul _ _ _ (by decide) (by decide), Q.countMul _ _ _ (by decide) (by decide), Q.count2, Q.count3]
#print axioms q_s3_3_multiset_1_0_s1
noncomputable abbrev q_s3_3_multiset_1_0_s2  : Q.Count (12 * 18) 2 = Q.Count 12 2 + Q.Count 18 2 := Q.countMul 12 18 2 (by decide) (by decide)
#print axioms q_s3_3_multiset_1_0_s2
noncomputable abbrev q_s3_3_multiset_1_0_s3  : 2 + 1 = 3 := rfl
#print axioms q_s3_3_multiset_1_0_s3
theorem q_s3_3_multiset_1_0_0  : Q.Count (12 * 18) 2 = 3 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.Count (12 * 18) 2 = 2 + w) (Eq.rec (motive := fun w _ => Q.Count (12 * 18) 2 = w + Q.Count 18 2) (Q.countMul 12 18 2 (by decide) (by decide)) ((show Q.Count 12 2 = 2 from by rw [show 12 = 2 * (2 * 3) by decide, Q.countMul _ _ _ (by decide) (by decide), Q.countMul _ _ _ (by decide) (by decide), Q.count2, Q.count3]))) ((show Q.Count 18 2 = 1 from by rw [show 18 = 2 * (3 * 3) by decide, Q.countMul _ _ _ (by decide) (by decide), Q.countMul _ _ _ (by decide) (by decide), Q.count2, Q.count3]))) rfl
#print axioms q_s3_3_multiset_1_0_0

-- q_s3_3_exist_product_0
noncomputable abbrev q_s3_3_exist_product_0_s0 (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : List Nat := Nat.primeFactorsList (a * b)
#print axioms q_s3_3_exist_product_0_s0
noncomputable abbrev q_s3_3_exist_product_0_s3 (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : a ≠ 0 → b ≠ 0 → a * b ≠ 0 := Nat.mul_ne_zero
#print axioms q_s3_3_exist_product_0_s3
noncomputable abbrev q_s3_3_exist_product_0_s4 (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 → List.prod (Nat.primeFactorsList (a * b)) = a * b := Nat.prod_primeFactorsList
#print axioms q_s3_3_exist_product_0_s4
noncomputable abbrev q_s3_3_exist_product_0_s5 (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : Q.AllPrime (Nat.primeFactorsList (a * b)) := Q.allPrime (a * b)
#print axioms q_s3_3_exist_product_0_s5
theorem q_s3_3_exist_product_0_0 (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ l : List Nat, List.prod l = a * b ∧ Q.AllPrime l := Exists.intro (Nat.primeFactorsList (a * b)) (And.intro (Nat.prod_primeFactorsList (Nat.mul_ne_zero ha hb)) (Q.allPrime (a * b)))
#print axioms q_s3_3_exist_product_0_0

-- q_s3_3_unique_1_0
noncomputable abbrev q_s3_3_unique_1_0_s2 (n : Nat) (u v : List Nat) (hu : Q.Factors n u) (hv : Q.Factors n v) : Q.Factors n u → List.Perm u (Nat.primeFactorsList n) := Q.permCanon n u
#print axioms q_s3_3_unique_1_0_s2
noncomputable abbrev q_s3_3_unique_1_0_s3 (n : Nat) (u v : List Nat) (hu : Q.Factors n u) (hv : Q.Factors n v) : Q.Factors n v → List.Perm v (Nat.primeFactorsList n) := Q.permCanon n v
#print axioms q_s3_3_unique_1_0_s3
noncomputable abbrev q_s3_3_unique_1_0_s4 (n : Nat) (u v : List Nat) (hu : Q.Factors n u) (hv : Q.Factors n v) : List.Perm v (Nat.primeFactorsList n) → List.Perm (Nat.primeFactorsList n) v := List.Perm.symm
#print axioms q_s3_3_unique_1_0_s4
noncomputable abbrev q_s3_3_unique_1_0_s5 (n : Nat) (u v : List Nat) (hu : Q.Factors n u) (hv : Q.Factors n v) : List.Perm u (Nat.primeFactorsList n) → List.Perm (Nat.primeFactorsList n) v → List.Perm u v := List.Perm.trans
#print axioms q_s3_3_unique_1_0_s5
theorem q_s3_3_unique_1_0_0 (n : Nat) (u v : List Nat) (hu : Q.Factors n u) (hv : Q.Factors n v) : List.Perm u v := List.Perm.trans (Q.permCanon n u hu) (List.Perm.symm (Q.permCanon n v hv))
#print axioms q_s3_3_unique_1_0_0

-- q_s3_4_remainder_1_0
noncomputable abbrev q_s3_4_remainder_1_0_s0  : 17 % 5 = 2 % 5 := rfl
#print axioms q_s3_4_remainder_1_0_s0
noncomputable abbrev q_s3_4_remainder_1_0_s1  : 3 % 5 = 13 % 5 := rfl
#print axioms q_s3_4_remainder_1_0_s1
noncomputable abbrev q_s3_4_remainder_1_0_s2  : 17 % 5 = 2 % 5 → 13 % 5 = 3 % 5 → 17 * 13 % 5 = 2 * 3 % 5 := Nat.ModEq.mul (n := 5) (a := 17) (b := 2) (c := 13) (d := 3)
#print axioms q_s3_4_remainder_1_0_s2
noncomputable abbrev q_s3_4_remainder_1_0_s3  : 2 * 3 % 5 = 1 := rfl
#print axioms q_s3_4_remainder_1_0_s3
theorem q_s3_4_remainder_1_0_0  : 17 * 13 % 5 = 1 := q_05_trans_1_0_0 _ _ _ _ (Nat.ModEq.mul (n := 5) (a := 17) (b := 2) (c := 13) (d := 3) rfl (q_05_symm_1_0_0 _ _ _ rfl)) rfl
#print axioms q_s3_4_remainder_1_0_0

-- q_s3_4_inverse_1_0
noncomputable abbrev q_s3_4_inverse_1_0_s0  : Nat := 2
#print axioms q_s3_4_inverse_1_0_s0
theorem q_s3_4_inverse_1_0_trial_s0  : 3 * 2 % 7 = 6 := by decide
#print axioms q_s3_4_inverse_1_0_trial_s0
noncomputable abbrev q_s3_4_inverse_1_0_s1  : Nat := 5
#print axioms q_s3_4_inverse_1_0_s1
theorem q_s3_4_inverse_1_0_trial_s1  : 3 * 5 % 7 = 1 := by decide
#print axioms q_s3_4_inverse_1_0_trial_s1
noncomputable abbrev q_s3_4_inverse_1_0_s2  : Nat := 3
#print axioms q_s3_4_inverse_1_0_s2
theorem q_s3_4_inverse_1_0_trial_s2  : 3 * 3 % 7 = 2 := by decide
#print axioms q_s3_4_inverse_1_0_trial_s2
noncomputable abbrev q_s3_4_inverse_1_0_s3  : ∀ x : Nat, 3 * x % 7 = 1 → Nat.Coprime 3 7 := fun x h => Nat.coprime_of_mul_modEq_one x (n := 7) h
#print axioms q_s3_4_inverse_1_0_s3
theorem q_s3_4_inverse_1_0_0  : ∃ x : Nat, 3 * x % 7 = 1 := Exists.intro 5 ((show 3 * 5 % 7 = 1 from by decide))
#print axioms q_s3_4_inverse_1_0_0
theorem q_s3_4_inverse_1_0_1  : Nat.Coprime 3 7 := (show ∀ x : Nat, 3 * x % 7 = 1 → Nat.Coprime 3 7 from fun x h => Nat.coprime_of_mul_modEq_one x (n := 7) h) 5 ((show 3 * 5 % 7 = 1 from by decide))
#print axioms q_s3_4_inverse_1_0_1

-- q_s3_4_totient_1_0
noncomputable abbrev q_s3_4_totient_1_0_s2 (a p : Nat) (hp : Nat.Prime p) (ha : Nat.Coprime a p) : Nat.Coprime a p → a ^ Nat.totient p % p = 1 % p := Nat.ModEq.pow_totient
#print axioms q_s3_4_totient_1_0_s2
noncomputable abbrev q_s3_4_totient_1_0_s3 (a p : Nat) (hp : Nat.Prime p) (ha : Nat.Coprime a p) : Nat.Prime p → Nat.totient p = p - 1 := Nat.totient_prime
#print axioms q_s3_4_totient_1_0_s3
noncomputable abbrev q_s3_4_totient_1_0_s4 (a p : Nat) (hp : Nat.Prime p) (ha : Nat.Coprime a p) : Nat.Prime p → 1 % p = 1 := fun h => Nat.mod_eq_of_lt h.one_lt
#print axioms q_s3_4_totient_1_0_s4
theorem q_s3_4_totient_1_0_0 (a p : Nat) (hp : Nat.Prime p) (ha : Nat.Coprime a p) : a ^ (p - 1) % p = 1 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => a ^ w % p = 1 % p) (Nat.ModEq.pow_totient ha) (Nat.totient_prime hp)) ((show Nat.Prime p → 1 % p = 1 from fun h => Nat.mod_eq_of_lt h.one_lt) hp)
#print axioms q_s3_4_totient_1_0_0

-- q_s3_4_crt_1_0
noncomputable abbrev q_s3_4_crt_1_0_s0  : Nat := 5
#print axioms q_s3_4_crt_1_0_s0
theorem q_s3_4_crt_1_0_trial_s0  : 5 % 3 = 2 ∧ 5 % 5 = 0 := by decide
#print axioms q_s3_4_crt_1_0_trial_s0
noncomputable abbrev q_s3_4_crt_1_0_s1  : Nat := 13
#print axioms q_s3_4_crt_1_0_s1
theorem q_s3_4_crt_1_0_trial_s1  : 13 % 3 = 1 ∧ 13 % 5 = 3 := by decide
#print axioms q_s3_4_crt_1_0_trial_s1
noncomputable abbrev q_s3_4_crt_1_0_s2  : Nat := 8
#print axioms q_s3_4_crt_1_0_s2
theorem q_s3_4_crt_1_0_trial_s2  : 8 % 3 = 2 ∧ 8 % 5 = 3 := by decide
#print axioms q_s3_4_crt_1_0_trial_s2
theorem q_s3_4_crt_1_0_0  : ∃ t : Nat, t % 3 = 2 ∧ t % 5 = 3 := Exists.intro 8 ((show 8 % 3 = 2 ∧ 8 % 5 = 3 from by decide))
#print axioms q_s3_4_crt_1_0_0

-- q_s3_4_crt_2_0
noncomputable abbrev q_s3_4_crt_2_0_s3 (m n a b x y : Nat) (h : Nat.Coprime m n) (hx : x % m = a % m ∧ x % n = b % n) (hy : y % m = a % m ∧ y % n = b % n) : Nat.Coprime m n → x % m = y % m ∧ x % n = y % n → x % (m * n) = y % (m * n) := fun h => (Nat.modEq_and_modEq_iff_modEq_mul (a := x) (b := y) h).mp
#print axioms q_s3_4_crt_2_0_s3
noncomputable abbrev q_s3_4_crt_2_0_s4 (m n a b x y : Nat) (h : Nat.Coprime m n) (hx : x % m = a % m ∧ x % n = b % n) (hy : y % m = a % m ∧ y % n = b % n) : Nat.Coprime m n → (∃ t : Nat, t % m = a % m ∧ t % n = b % n) := Q.crt m n a b
#print axioms q_s3_4_crt_2_0_s4
theorem q_s3_4_crt_2_0_0 (m n a b x y : Nat) (h : Nat.Coprime m n) (hx : x % m = a % m ∧ x % n = b % n) (hy : y % m = a % m ∧ y % n = b % n) : ∃ t : Nat, t % m = a % m ∧ t % n = b % n := Q.crt m n a b h
#print axioms q_s3_4_crt_2_0_0
theorem q_s3_4_crt_2_0_1 (m n a b x y : Nat) (h : Nat.Coprime m n) (hx : x % m = a % m ∧ x % n = b % n) (hy : y % m = a % m ∧ y % n = b % n) : x % (m * n) = y % (m * n) := (show Nat.Coprime m n → x % m = y % m ∧ x % n = y % n → x % (m * n) = y % (m * n) from fun h => (Nat.modEq_and_modEq_iff_modEq_mul (a := x) (b := y) h).mp) h (And.intro (q_05_trans_1_0_0 _ _ _ _ (q_03_project_1_0_0 _ _ hx) (q_05_symm_1_0_0 _ _ _ (q_03_project_1_0_0 _ _ hy))) (q_05_trans_1_0_0 _ _ _ _ (q_03_project_right_0_0 _ _ hx) (q_05_symm_1_0_0 _ _ _ (q_03_project_right_0_0 _ _ hy))))
#print axioms q_s3_4_crt_2_0_1

-- q_s3_5_linear_1_0
noncomputable abbrev q_s3_5_linear_1_0_s0  : Int := 2
#print axioms q_s3_5_linear_1_0_s0
noncomputable abbrev q_s3_5_linear_1_0_s1  : Int := 1
#print axioms q_s3_5_linear_1_0_s1
theorem q_s3_5_linear_1_0_trial_s1  : (15 : Int) * 1 = 3 + 21 * 2 → False := by decide
#print axioms q_s3_5_linear_1_0_trial_s1
noncomputable abbrev q_s3_5_linear_1_0_s2  : Int := 3
#print axioms q_s3_5_linear_1_0_s2
theorem q_s3_5_linear_1_0_trial_s2  : (15 : Int) * 3 = 3 + 21 * 2 := by decide
#print axioms q_s3_5_linear_1_0_trial_s2
theorem q_s3_5_linear_1_0_0  : ∃ x : Int, ∃ y : Int, (15 : Int) * x = 3 + 21 * y := Exists.intro 3 (Exists.intro 2 ((show (15 : Int) * 3 = 3 + 21 * 2 from by decide)))
#print axioms q_s3_5_linear_1_0_0

-- q_s3_5_linear_2_0
noncomputable abbrev q_s3_5_linear_2_0_s0 (x y : Int) : 3 ∣ 15 * x := dvd_mul_of_dvd_left (by norm_num : (3 : Int) ∣ 15) x
#print axioms q_s3_5_linear_2_0_s0
noncomputable abbrev q_s3_5_linear_2_0_s1 (x y : Int) : 3 ∣ 21 * y := dvd_mul_of_dvd_left (by norm_num : (3 : Int) ∣ 21) y
#print axioms q_s3_5_linear_2_0_s1
noncomputable abbrev q_s3_5_linear_2_0_s2 (x y : Int) : 3 ∣ 15 * x → 3 ∣ 21 * y → 3 ∣ 15 * x - 21 * y := dvd_sub
#print axioms q_s3_5_linear_2_0_s2
noncomputable abbrev q_s3_5_linear_2_0_s3 (x y : Int) : 3 ∣ (4 : Int) → False := by decide
#print axioms q_s3_5_linear_2_0_s3
theorem q_s3_5_linear_2_0_0 (x y : Int) : 15 * x - 21 * y = (4 : Int) → False := fun (h : 15 * x - 21 * y = (4 : Int)) => (show 3 ∣ (4 : Int) → False from by decide) (Eq.rec (motive := fun w _ => 3 ∣ w) (dvd_sub (dvd_mul_of_dvd_left (by norm_num : (3 : Int) ∣ 15) x) (dvd_mul_of_dvd_left (by norm_num : (3 : Int) ∣ 21) y)) h)
#print axioms q_s3_5_linear_2_0_0

-- q_s3_5_pyth_1_0
noncomputable abbrev q_s3_5_pyth_1_0_s2 (m n a b : Int) (ha : m ^ 2 - n ^ 2 = a) (hb : 2 * m * n = b) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := Q.pyth m n
#print axioms q_s3_5_pyth_1_0_s2
noncomputable abbrev q_s3_5_pyth_1_0_s3 (m n a b : Int) (ha : m ^ 2 - n ^ 2 = a) (hb : 2 * m * n = b) : Int := m ^ 2 + n ^ 2
#print axioms q_s3_5_pyth_1_0_s3
noncomputable abbrev q_s3_5_pyth_1_0_s4 (m n a b : Int) (ha : m ^ 2 - n ^ 2 = a) (hb : 2 * m * n = b) : Int := m ^ 2 - n ^ 2
#print axioms q_s3_5_pyth_1_0_s4
theorem q_s3_5_pyth_1_0_0 (m n a b : Int) (ha : m ^ 2 - n ^ 2 = a) (hb : 2 * m * n = b) : ∃ c : Int, a ^ 2 + b ^ 2 = c ^ 2 := Exists.intro (m ^ 2 + n ^ 2) (Eq.rec (motive := fun w _ => a ^ 2 + w ^ 2 = (m ^ 2 + n ^ 2) ^ 2) (Eq.rec (motive := fun w _ => w ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2) (Q.pyth m n) ha) hb)
#print axioms q_s3_5_pyth_1_0_0

-- q_s3_5_four_1_0
noncomputable abbrev q_s3_5_four_1_0_s0 (a b c : Int) : Fermat42 a b c → (∃ z : Int, Q.MinimalFour z) := Q.minimize a b c
#print axioms q_s3_5_four_1_0_s0
noncomputable abbrev q_s3_5_four_1_0_s1 (a b c : Int) : ∀ z : Int, Q.MinimalFour z → False := Q.descend
#print axioms q_s3_5_four_1_0_s1
theorem q_s3_5_four_1_0_0 (a b c : Int) : Fermat42 a b c → False := fun (h : Fermat42 a b c) => Exists.elim (Q.minimize a b c h) Q.descend
#print axioms q_s3_5_four_1_0_0

-- q_s3_5_four_2_0
noncomputable abbrev q_s3_5_four_2_0_s1 (a b c : Int) (h : a ≠ 0 ∧ b ≠ 0) : c ^ 4 = (c ^ 2) ^ 2 := by ring
#print axioms q_s3_5_four_2_0_s1
noncomputable abbrev q_s3_5_four_2_0_s2 (a b c : Int) (h : a ≠ 0 ∧ b ≠ 0) : a ≠ 0 ∧ b ≠ 0 → a ^ 4 + b ^ 4 = (c ^ 2) ^ 2 → Fermat42 a b (c ^ 2) := fun h e => ⟨h.1, h.2, e⟩
#print axioms q_s3_5_four_2_0_s2
noncomputable abbrev q_s3_5_four_2_0_s3 (a b c : Int) (h : a ≠ 0 ∧ b ≠ 0) : Fermat42 a b (c ^ 2) → False := q_s3_5_four_1_0_0 a b (c ^ 2)
#print axioms q_s3_5_four_2_0_s3
theorem q_s3_5_four_2_0_0 (a b c : Int) (h : a ≠ 0 ∧ b ≠ 0) : a ^ 4 + b ^ 4 = c ^ 4 → False := fun (h₂ : a ^ 4 + b ^ 4 = c ^ 4) => q_s3_5_four_1_0_0 a b (c ^ 2) ((show a ≠ 0 ∧ b ≠ 0 → a ^ 4 + b ^ 4 = (c ^ 2) ^ 2 → Fermat42 a b (c ^ 2) from fun h e => ⟨h.1, h.2, e⟩) h (q_05_trans_1_0_0 _ _ _ _ h₂ ((show c ^ 4 = (c ^ 2) ^ 2 from by ring))))
#print axioms q_s3_5_four_2_0_0

-- q_s3_6_sieve_1_0
noncomputable abbrev q_s3_6_sieve_1_0_s0  : Nat := 15
#print axioms q_s3_6_sieve_1_0_s0
theorem q_s3_6_sieve_1_0_trial_s0  : 3 ∣ 15 := by decide
#print axioms q_s3_6_sieve_1_0_trial_s0
noncomputable abbrev q_s3_6_sieve_1_0_s1  : Nat := 11
#print axioms q_s3_6_sieve_1_0_s1
theorem q_s3_6_sieve_1_0_trial_s1  : 8 < 11 ∧ (2 ∣ 11 → False) ∧ (3 ∣ 11 → False) ∧ 11 < 16 := by decide
#print axioms q_s3_6_sieve_1_0_trial_s1
noncomputable abbrev q_s3_6_sieve_1_0_s2  : Nat := 9
#print axioms q_s3_6_sieve_1_0_s2
theorem q_s3_6_sieve_1_0_trial_s2  : 3 ∣ 9 := by decide
#print axioms q_s3_6_sieve_1_0_trial_s2
noncomputable abbrev q_s3_6_sieve_1_0_s3  : ∀ p : Nat, 8 < p ∧ (2 ∣ p → False) ∧ (3 ∣ p → False) ∧ p < 16 → 8 < p ∧ Nat.Prime p := Q.smallSieve
#print axioms q_s3_6_sieve_1_0_s3
theorem q_s3_6_sieve_1_0_0  : ∃ p : Nat, 8 < p ∧ Nat.Prime p := Exists.intro 11 (Q.smallSieve 11 ((show 8 < 11 ∧ (2 ∣ 11 → False) ∧ (3 ∣ 11 → False) ∧ 11 < 16 from by decide)))
#print axioms q_s3_6_sieve_1_0_0

-- q_s3_6_count_estimate_0
noncomputable abbrev q_s3_6_count_estimate_0_s0 (n : Nat) : Nat.primeCounting (10 + n) ≤ Nat.primeCounting 10 + Nat.totient 2 * (n / 2 + 1) := Nat.primeCounting_add_le (a := 2) (k := 10) (by decide) (by decide) n
#print axioms q_s3_6_count_estimate_0_s0
noncomputable abbrev q_s3_6_count_estimate_0_s1 (n : Nat) : Nat.primeCounting 10 = 4 := Q.countTen
#print axioms q_s3_6_count_estimate_0_s1
noncomputable abbrev q_s3_6_count_estimate_0_s2 (n : Nat) : Nat.totient 2 = 1 := by decide
#print axioms q_s3_6_count_estimate_0_s2
noncomputable abbrev q_s3_6_count_estimate_0_s3 (n : Nat) : 1 * (n / 2 + 1) = n / 2 + 1 := one_mul _
#print axioms q_s3_6_count_estimate_0_s3
noncomputable abbrev q_s3_6_count_estimate_0_s4 (n : Nat) : n / 2 + 1 = 1 + n / 2 := Nat.add_comm (n/2) 1
#print axioms q_s3_6_count_estimate_0_s4
noncomputable abbrev q_s3_6_count_estimate_0_s5 (n : Nat) : 5 + n / 2 = 4 + (1 + n / 2) := Nat.add_assoc 4 1 (n/2)
#print axioms q_s3_6_count_estimate_0_s5
theorem q_s3_6_count_estimate_0_0 (n : Nat) : Nat.primeCounting (10 + n) ≤ 5 + n / 2 := Eq.rec (motive := fun w _ => Nat.primeCounting (10 + n) ≤ w) (Eq.rec (motive := fun w _ => Nat.primeCounting (10 + n) ≤ 4 + w) (Eq.rec (motive := fun w _ => Nat.primeCounting (10 + n) ≤ 4 + w) (Eq.rec (motive := fun w _ => Nat.primeCounting (10 + n) ≤ 4 + w * (n / 2 + 1)) (Eq.rec (motive := fun w _ => Nat.primeCounting (10 + n) ≤ w + Nat.totient 2 * (n / 2 + 1)) (Nat.primeCounting_add_le (a := 2) (k := 10) (by decide) (by decide) n) Q.countTen) ((show Nat.totient 2 = 1 from by decide))) (one_mul _)) (Nat.add_comm (n/2) 1)) (q_05_symm_1_0_0 _ _ _ (Nat.add_assoc 4 1 (n/2)))
#print axioms q_s3_6_count_estimate_0_0

-- q_s3_6_gap_1_0
noncomputable abbrev q_s3_6_gap_1_0_s1 (n k : Nat) (h : 2 ≤ k ∧ k ≤ n) : 2 ≤ k → k ≤ n → k ∣ Nat.factorial n := fun h => Nat.dvd_factorial (lt_of_lt_of_le (by decide) h)
#print axioms q_s3_6_gap_1_0_s1
noncomputable abbrev q_s3_6_gap_1_0_s2 (n k : Nat) (h : 2 ≤ k ∧ k ≤ n) : k ∣ Nat.factorial n → k ∣ Nat.factorial n + k := fun h => dvd_add h (dvd_refl k)
#print axioms q_s3_6_gap_1_0_s2
noncomputable abbrev q_s3_6_gap_1_0_s3 (n k : Nat) (h : 2 ≤ k ∧ k ≤ n) : k < Nat.factorial n + k := Nat.lt_add_of_pos_left (Nat.factorial_pos n)
#print axioms q_s3_6_gap_1_0_s3
noncomputable abbrev q_s3_6_gap_1_0_s4 (n k : Nat) (h : 2 ≤ k ∧ k ≤ n) : Nat.Prime (Nat.factorial n + k) → k < Nat.factorial n + k → k ∣ Nat.factorial n + k → k = 1 := fun h => (Nat.prime_def_lt.mp h).2 k
#print axioms q_s3_6_gap_1_0_s4
noncomputable abbrev q_s3_6_gap_1_0_s5 (n k : Nat) (h : 2 ≤ k ∧ k ≤ n) : 2 ≤ k → k = 1 → False := by omega
#print axioms q_s3_6_gap_1_0_s5
theorem q_s3_6_gap_1_0_0 (n k : Nat) (h : 2 ≤ k ∧ k ≤ n) : Nat.Prime (Nat.factorial n + k) → False := fun (h₂ : Nat.Prime (Nat.factorial n + k)) => (show 2 ≤ k → k = 1 → False from by omega) (q_03_project_1_0_0 _ _ h) ((show Nat.Prime (Nat.factorial n + k) → k < Nat.factorial n + k → k ∣ Nat.factorial n + k → k = 1 from fun h => (Nat.prime_def_lt.mp h).2 k) h₂ (Nat.lt_add_of_pos_left (Nat.factorial_pos n)) ((show k ∣ Nat.factorial n → k ∣ Nat.factorial n + k from fun h => dvd_add h (dvd_refl k)) (And.rec ((show 2 ≤ k → k ≤ n → k ∣ Nat.factorial n from fun h => Nat.dvd_factorial (lt_of_lt_of_le (by decide) h))) h)))
#print axioms q_s3_6_gap_1_0_0

-- q_s3_6_bertrand_1_0
noncomputable abbrev q_s3_6_bertrand_1_0_s1 (n : Nat) (hn : 1 < n) : 1 < n → (∃ p : Nat, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n) := fun h => Nat.exists_prime_lt_and_le_two_mul n (by omega)
#print axioms q_s3_6_bertrand_1_0_s1
noncomputable abbrev q_s3_6_bertrand_1_0_s2 (n : Nat) (hn : 1 < n) : ∀ p : Nat, 1 < n → Nat.Prime p → p ≤ 2 * n → p < 2 * n := Q.strictPostulate n
#print axioms q_s3_6_bertrand_1_0_s2
theorem q_s3_6_bertrand_1_0_0 (n : Nat) (hn : 1 < n) : ∃ p : Nat, Nat.Prime p ∧ n < p ∧ p < 2 * n := Exists.elim ((show 1 < n → (∃ p : Nat, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n) from fun h => Nat.exists_prime_lt_and_le_two_mul n (by omega)) hn) (fun (x : Nat) => fun (h : Nat.Prime x ∧ n < x ∧ x ≤ 2 * n) => Exists.intro x (And.intro (q_03_project_1_0_0 _ _ h) (And.intro (q_03_project_1_0_0 _ _ (q_03_project_right_0_0 _ _ h)) (Q.strictPostulate n x hn (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ (q_03_project_right_0_0 _ _ h))))))
#print axioms q_s3_6_bertrand_1_0_0

-- q_s3_7_square_1_0
noncomputable abbrev q_s3_7_square_1_0_s0  : Nat := 3
#print axioms q_s3_7_square_1_0_s0
theorem q_s3_7_square_1_0_trial_s0  : 3 ^ 2 % 7 = 2 := by decide
#print axioms q_s3_7_square_1_0_trial_s0
noncomputable abbrev q_s3_7_square_1_0_s1  : Nat := 5
#print axioms q_s3_7_square_1_0_s1
theorem q_s3_7_square_1_0_trial_s1  : 5 ^ 2 % 7 = 4 := by decide
#print axioms q_s3_7_square_1_0_trial_s1
noncomputable abbrev q_s3_7_square_1_0_s2  : Nat := 4
#print axioms q_s3_7_square_1_0_s2
theorem q_s3_7_square_1_0_trial_s2  : 4 ^ 2 % 7 = 2 := by decide
#print axioms q_s3_7_square_1_0_trial_s2
noncomputable abbrev q_s3_7_square_1_0_s3  : 3 = 4 → False := by decide
#print axioms q_s3_7_square_1_0_s3
noncomputable abbrev q_s3_7_square_1_0_s4  : 4 = 3 → False := by decide
#print axioms q_s3_7_square_1_0_s4
theorem q_s3_7_square_1_0_0  : ∃ x : Nat, ∃ y : Nat, x ^ 2 % 7 = 2 ∧ y ^ 2 % 7 = 2 ∧ (x = y → False) := Exists.intro 3 (Exists.intro 4 (And.intro ((show 3 ^ 2 % 7 = 2 from by decide)) (And.intro ((show 4 ^ 2 % 7 = 2 from by decide)) ((show 3 = 4 → False from by decide)))))
#print axioms q_s3_7_square_1_0_0

-- q_s3_7_symbol_1_0
noncomputable abbrev q_s3_7_symbol_1_0_s0  : Nat.Prime 7 := by decide
#print axioms q_s3_7_symbol_1_0_s0
noncomputable abbrev q_s3_7_symbol_1_0_s1  : Q.NonzeroMod 3 7 := by unfold Q.NonzeroMod; decide
#print axioms q_s3_7_symbol_1_0_s1
noncomputable abbrev q_s3_7_symbol_1_0_s2  : Nat.Prime 7 → Q.NonzeroMod 3 7 → Q.Residue 3 7 → Q.PowOne 3 7 := Q.eulerCheck 3 7
#print axioms q_s3_7_symbol_1_0_s2
noncomputable abbrev q_s3_7_symbol_1_0_s3  : Q.PowOne 3 7 → False := by unfold Q.PowOne; decide
#print axioms q_s3_7_symbol_1_0_s3
noncomputable abbrev q_s3_7_symbol_1_0_s4  : (Q.Residue 3 7 → False) → Q.LegSeven 3 = -1 := Q.legSeven
#print axioms q_s3_7_symbol_1_0_s4
theorem q_s3_7_symbol_1_0_0  : Q.Residue 3 7 → False := fun (h : Q.Residue 3 7) => (show Q.PowOne 3 7 → False from by unfold Q.PowOne; decide) (Q.eulerCheck 3 7 ((show Nat.Prime 7 from by decide)) ((show Q.NonzeroMod 3 7 from by unfold Q.NonzeroMod; decide)) h)
#print axioms q_s3_7_symbol_1_0_0
theorem q_s3_7_symbol_1_0_1  : Q.LegSeven 3 = -1 := Q.legSeven (fun (h : Q.Residue 3 7) => (show Q.PowOne 3 7 → False from by unfold Q.PowOne; decide) (Q.eulerCheck 3 7 ((show Nat.Prime 7 from by decide)) ((show Q.NonzeroMod 3 7 from by unfold Q.NonzeroMod; decide)) h))
#print axioms q_s3_7_symbol_1_0_1

-- q_s3_7_reciprocity_1_0
noncomputable abbrev q_s3_7_reciprocity_1_0_s3 (p q : Nat) (h : Nat.Prime p ∧ Nat.Prime q) (h3 : p % 4 = 3 ∧ q % 4 = 3) (hne : p ≠ q) : Nat.Prime p ∧ Nat.Prime q → p % 4 = 3 → q % 4 = 3 → p ≠ q → Q.Residue p q → Q.Residue q p → False := Q.swapResidue p q
#print axioms q_s3_7_reciprocity_1_0_s3
theorem q_s3_7_reciprocity_1_0_0 (p q : Nat) (h : Nat.Prime p ∧ Nat.Prime q) (h3 : p % 4 = 3 ∧ q % 4 = 3) (hne : p ≠ q) : Q.Residue p q ∧ Q.Residue q p → False := fun (h₂ : Q.Residue p q ∧ Q.Residue q p) => And.rec (And.rec (Q.swapResidue p q h) h3 hne) h₂
#print axioms q_s3_7_reciprocity_1_0_0

-- q_s4_1_inverse_1_0
noncomputable abbrev q_s4_1_inverse_1_0_s2 (A B : Type) (f : A → B) (g : B → A) (u v : A) (undo : ∀ x : A, g (f x) = x) (same : f u = f v) : A := u
#print axioms q_s4_1_inverse_1_0_s2
noncomputable abbrev q_s4_1_inverse_1_0_s3 (A B : Type) (f : A → B) (g : B → A) (u v : A) (undo : ∀ x : A, g (f x) = x) (same : f u = f v) : A := v
#print axioms q_s4_1_inverse_1_0_s3
noncomputable abbrev q_s4_1_inverse_1_0_s4 (A B : Type) (f : A → B) (g : B → A) (u v : A) (undo : ∀ x : A, g (f x) = x) (same : f u = f v) : B → A := g
#print axioms q_s4_1_inverse_1_0_s4
theorem q_s4_1_inverse_1_0_0 (A B : Type) (f : A → B) (g : B → A) (u v : A) (undo : ∀ x : A, g (f x) = x) (same : f u = f v) : u = v := q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (undo u)) (q_05_congr_1_0_0 _ _ _ g _ same)) (undo v)
#print axioms q_s4_1_inverse_1_0_0

-- q_s4_1_inverse_2_0
noncomputable abbrev q_s4_1_inverse_2_0_s2 (A B : Type) (f : A → B) (g : B → A) (C : Type) (h : B → C) (k : C → B) (u : A) (first : ∀ x : A, g (f x) = x) (second : ∀ y : B, k (h y) = y) : B → A := g
#print axioms q_s4_1_inverse_2_0_s2
noncomputable abbrev q_s4_1_inverse_2_0_s3 (A B : Type) (f : A → B) (g : B → A) (C : Type) (h : B → C) (k : C → B) (u : A) (first : ∀ x : A, g (f x) = x) (second : ∀ y : B, k (h y) = y) : B := f u
#print axioms q_s4_1_inverse_2_0_s3
noncomputable abbrev q_s4_1_inverse_2_0_s4 (A B : Type) (f : A → B) (g : B → A) (C : Type) (h : B → C) (k : C → B) (u : A) (first : ∀ x : A, g (f x) = x) (second : ∀ y : B, k (h y) = y) : A := u
#print axioms q_s4_1_inverse_2_0_s4
theorem q_s4_1_inverse_2_0_0 (A B : Type) (f : A → B) (g : B → A) (C : Type) (h : B → C) (k : C → B) (u : A) (first : ∀ x : A, g (f x) = x) (second : ∀ y : B, k (h y) = y) : g (k (h (f u))) = u := q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ g _ (second (f u))) (first u)
#print axioms q_s4_1_inverse_2_0_0

-- q_s4_1_pigeon_1_0
noncomputable abbrev q_s4_1_pigeon_1_0_s1 (A B : Type) (f : A → B) (g : B → A) [Fintype A] [Fintype B] (less : Fintype.card B < Fintype.card A) : Function.LeftInverse g f → Function.Injective f := Function.LeftInverse.injective
#print axioms q_s4_1_pigeon_1_0_s1
noncomputable abbrev q_s4_1_pigeon_1_0_s2 (A B : Type) (f : A → B) (g : B → A) [Fintype A] [Fintype B] (less : Fintype.card B < Fintype.card A) : Function.Injective f → Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective f
#print axioms q_s4_1_pigeon_1_0_s2
noncomputable abbrev q_s4_1_pigeon_1_0_s3 (A B : Type) (f : A → B) (g : B → A) [Fintype A] [Fintype B] (less : Fintype.card B < Fintype.card A) : Fintype.card B < Fintype.card A → Fintype.card A ≤ Fintype.card B → False := fun h => not_le_of_gt h
#print axioms q_s4_1_pigeon_1_0_s3
theorem q_s4_1_pigeon_1_0_0 (A B : Type) (f : A → B) (g : B → A) [Fintype A] [Fintype B] (less : Fintype.card B < Fintype.card A) : Function.LeftInverse g f → False := fun (h : Function.LeftInverse g f) => (show Fintype.card B < Fintype.card A → Fintype.card A ≤ Fintype.card B → False from fun h => not_le_of_gt h) less (Fintype.card_le_of_injective f (Function.LeftInverse.injective h))
#print axioms q_s4_1_pigeon_1_0_0

-- q_s4_1_quot_swap_0
noncomputable abbrev q_s4_1_quot_swap_0_s2 (a b c d m : Nat) (h : a % m = c % m) (k : d % m = b % m) : a % m = c % m → a * b % m = c * b % m := fun h => Nat.ModEq.mul_right b h
#print axioms q_s4_1_quot_swap_0_s2
noncomputable abbrev q_s4_1_quot_swap_0_s3 (a b c d m : Nat) (h : a % m = c % m) (k : d % m = b % m) : b % m = d % m → c * b % m = c * d % m := fun h => Nat.ModEq.mul_left c h
#print axioms q_s4_1_quot_swap_0_s3
noncomputable abbrev q_s4_1_quot_swap_0_s4 (a b c d m : Nat) (h : a % m = c % m) (k : d % m = b % m) : d * c = c * d := Nat.mul_comm d c
#print axioms q_s4_1_quot_swap_0_s4
theorem q_s4_1_quot_swap_0_0 (a b c d m : Nat) (h : a % m = c % m) (k : d % m = b % m) : a * b % m = d * c % m := Eq.rec (motive := fun w _ => a * b % m = w % m) (q_05_trans_1_0_0 _ _ _ _ ((show a % m = c % m → a * b % m = c * b % m from fun h => Nat.ModEq.mul_right b h) h) ((show b % m = d % m → c * b % m = c * d % m from fun h => Nat.ModEq.mul_left c h) (q_05_symm_1_0_0 _ _ _ k))) (q_05_symm_1_0_0 _ _ _ (Nat.mul_comm d c))
#print axioms q_s4_1_quot_swap_0_0

-- q_s4_2_order_1_0
noncomputable abbrev q_s4_2_order_1_0_s0  : Nat := 0
#print axioms q_s4_2_order_1_0_s0
theorem q_s4_2_order_1_0_trial_s0  : Q.TurnFlip 0 = Q.FlipTurn 0 → False := by decide
#print axioms q_s4_2_order_1_0_trial_s0
noncomputable abbrev q_s4_2_order_1_0_s1  : Nat := 3
#print axioms q_s4_2_order_1_0_s1
theorem q_s4_2_order_1_0_trial_s1  : Q.TurnFlip 3 = Q.FlipTurn 3 := by decide
#print axioms q_s4_2_order_1_0_trial_s1
noncomputable abbrev q_s4_2_order_1_0_s2  : Nat := 1
#print axioms q_s4_2_order_1_0_s2
theorem q_s4_2_order_1_0_trial_s2  : Q.TurnFlip 1 = Q.FlipTurn 1 → False := by decide
#print axioms q_s4_2_order_1_0_trial_s2
noncomputable abbrev q_s4_2_order_1_0_s3  : Nat := 2
#print axioms q_s4_2_order_1_0_s3
theorem q_s4_2_order_1_0_trial_s3  : Q.TurnFlip 2 = Q.FlipTurn 2 → False := by decide
#print axioms q_s4_2_order_1_0_trial_s3
theorem q_s4_2_order_1_0_0  : ∃ x : Nat, Q.TurnFlip x = Q.FlipTurn x → False := Exists.intro 0 ((show Q.TurnFlip 0 = Q.FlipTurn 0 → False from by decide))
#print axioms q_s4_2_order_1_0_0

-- q_s4_2_order_agreement_0
noncomputable abbrev q_s4_2_order_agreement_0_s0  : Nat := 0
#print axioms q_s4_2_order_agreement_0_s0
theorem q_s4_2_order_agreement_0_trial_s0  : Q.TurnFlip 0 = Q.FlipTurn 0 → False := by decide
#print axioms q_s4_2_order_agreement_0_trial_s0
noncomputable abbrev q_s4_2_order_agreement_0_s1  : Nat := 3
#print axioms q_s4_2_order_agreement_0_s1
theorem q_s4_2_order_agreement_0_trial_s1  : Q.TurnFlip 3 = Q.FlipTurn 3 := by decide
#print axioms q_s4_2_order_agreement_0_trial_s1
noncomputable abbrev q_s4_2_order_agreement_0_s2  : Nat := 1
#print axioms q_s4_2_order_agreement_0_s2
theorem q_s4_2_order_agreement_0_trial_s2  : Q.TurnFlip 1 = Q.FlipTurn 1 → False := by decide
#print axioms q_s4_2_order_agreement_0_trial_s2
noncomputable abbrev q_s4_2_order_agreement_0_s3  : Nat := 2
#print axioms q_s4_2_order_agreement_0_s3
theorem q_s4_2_order_agreement_0_trial_s3  : Q.TurnFlip 2 = Q.FlipTurn 2 → False := by decide
#print axioms q_s4_2_order_agreement_0_trial_s3
theorem q_s4_2_order_agreement_0_0  : ∃ x : Nat, Q.TurnFlip x = Q.FlipTurn x := Exists.intro 3 ((show Q.TurnFlip 3 = Q.FlipTurn 3 from by decide))
#print axioms q_s4_2_order_agreement_0_0
theorem q_s4_2_order_agreement_0_1  : (∀ x : Nat, Q.TurnFlip x = Q.FlipTurn x) → False := fun (h : ∀ x : Nat, Q.TurnFlip x = Q.FlipTurn x) => (show Q.TurnFlip 1 = Q.FlipTurn 1 → False from by decide) (h 1)
#print axioms q_s4_2_order_agreement_0_1

-- q_s4_2_cancel_1_0
noncomputable abbrev q_s4_2_cancel_1_0_s1 (G : Type) [Group G] (a b c : G) (h : a * b = a * c) : a * b = a * c → a⁻¹ * (a * b) = a⁻¹ * (a * c) := fun h => congrArg (fun z => a⁻¹ * z) h
#print axioms q_s4_2_cancel_1_0_s1
noncomputable abbrev q_s4_2_cancel_1_0_s2 (G : Type) [Group G] (a b c : G) (h : a * b = a * c) : a⁻¹ * (a * b) = b := inv_mul_cancel_left a b
#print axioms q_s4_2_cancel_1_0_s2
noncomputable abbrev q_s4_2_cancel_1_0_s3 (G : Type) [Group G] (a b c : G) (h : a * b = a * c) : a⁻¹ * (a * c) = c := inv_mul_cancel_left a c
#print axioms q_s4_2_cancel_1_0_s3
noncomputable abbrev q_s4_2_cancel_1_0_s4 (G : Type) [Group G] (a b c : G) (h : a * b = a * c) : b * a * a⁻¹ = b := mul_inv_cancel_right b a
#print axioms q_s4_2_cancel_1_0_s4
theorem q_s4_2_cancel_1_0_0 (G : Type) [Group G] (a b c : G) (h : a * b = a * c) : b = c := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (inv_mul_cancel_left a b)) (q_05_trans_1_0_0 _ _ _ _ ((show a * b = a * c → a⁻¹ * (a * b) = a⁻¹ * (a * c) from fun h => congrArg (fun z => a⁻¹ * z) h) h) (inv_mul_cancel_left a c))
#print axioms q_s4_2_cancel_1_0_0

-- q_s4_2_lagrange_index_0
noncomputable abbrev q_s4_2_lagrange_index_0_s0 (G : Type) [Group G] [Finite G] (H : Subgroup G) (hg : Nat.card G = 12) (hh : Nat.card H = 4) : Nat := Subgroup.index H
#print axioms q_s4_2_lagrange_index_0_s0
noncomputable abbrev q_s4_2_lagrange_index_0_s1 (G : Type) [Group G] [Finite G] (H : Subgroup G) (hg : Nat.card G = 12) (hh : Nat.card H = 4) : Nat := Nat.card G
#print axioms q_s4_2_lagrange_index_0_s1
noncomputable abbrev q_s4_2_lagrange_index_0_s2 (G : Type) [Group G] [Finite G] (H : Subgroup G) (hg : Nat.card G = 12) (hh : Nat.card H = 4) : Subgroup.index H * Nat.card H = Nat.card G := H.index_mul_card
#print axioms q_s4_2_lagrange_index_0_s2
noncomputable abbrev q_s4_2_lagrange_index_0_s3 (G : Type) [Group G] [Finite G] (H : Subgroup G) (hg : Nat.card G = 12) (hh : Nat.card H = 4) : Subgroup.index H * Nat.card H = Nat.card H * Subgroup.index H := Nat.mul_comm _ _
#print axioms q_s4_2_lagrange_index_0_s3
noncomputable abbrev q_s4_2_lagrange_index_0_s6 (G : Type) [Group G] [Finite G] (H : Subgroup G) (hg : Nat.card G = 12) (hh : Nat.card H = 4) : 4 * Subgroup.index H = 12 → Subgroup.index H = 3 := by omega
#print axioms q_s4_2_lagrange_index_0_s6
theorem q_s4_2_lagrange_index_0_0 (G : Type) [Group G] [Finite G] (H : Subgroup G) (hg : Nat.card G = 12) (hh : Nat.card H = 4) : ∃ k : Nat, Nat.card G = Nat.card H * k ∧ k = 3 := Exists.intro (Subgroup.index H) (And.intro (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ H.index_mul_card) (Nat.mul_comm _ _)) ((show 4 * Subgroup.index H = 12 → Subgroup.index H = 3 from by omega) (Eq.rec (motive := fun w _ => 4 * Subgroup.index H = w) (Eq.rec (motive := fun w _ => w * Subgroup.index H = Nat.card G) (q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ H.index_mul_card) (Nat.mul_comm _ _))) hh) hg)))
#print axioms q_s4_2_lagrange_index_0_0

-- q_s4_2_kernel_1_0
noncomputable abbrev q_s4_2_kernel_1_0_s1 (G H : Type) [Group G] [Group H] (f : G →* H) (x y : G) (h : f x = f y) : f (x⁻¹ * y) = (f x)⁻¹ * f y := by rw [map_mul, map_inv]
#print axioms q_s4_2_kernel_1_0_s1
noncomputable abbrev q_s4_2_kernel_1_0_s2 (G H : Type) [Group G] [Group H] (f : G →* H) (x y : G) (h : f x = f y) : (f x)⁻¹ * f x = 1 := inv_mul_cancel _
#print axioms q_s4_2_kernel_1_0_s2
noncomputable abbrev q_s4_2_kernel_1_0_s3 (G H : Type) [Group G] [Group H] (f : G →* H) (x y : G) (h : f x = f y) : f (x⁻¹ * y) = 1 → x⁻¹ * y ∈ f.ker := MonoidHom.mem_ker.mpr
#print axioms q_s4_2_kernel_1_0_s3
theorem q_s4_2_kernel_1_0_0 (G H : Type) [Group G] [Group H] (f : G →* H) (x y : G) (h : f x = f y) : x⁻¹ * y ∈ f.ker := MonoidHom.mem_ker.mpr (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => f (x⁻¹ * y) = (f x)⁻¹ * w) ((show f (x⁻¹ * y) = (f x)⁻¹ * f y from by rw [map_mul, map_inv])) (q_05_symm_1_0_0 _ _ _ h)) (inv_mul_cancel _))
#print axioms q_s4_2_kernel_1_0_0

-- q_s4_2_kernel_2_0
noncomputable abbrev q_s4_2_kernel_2_0_s0 (G H : Type) [Group G] [Group H] [Finite G] (f : G →* H) : Q.KernelIso f := Q.kernelIso f
#print axioms q_s4_2_kernel_2_0_s0
noncomputable abbrev q_s4_2_kernel_2_0_s1 (G H : Type) [Group G] [Group H] [Finite G] (f : G →* H) : Q.KernelIso f → Subgroup.index f.ker = Nat.card f.range := Q.indexImage f
#print axioms q_s4_2_kernel_2_0_s1
noncomputable abbrev q_s4_2_kernel_2_0_s2 (G H : Type) [Group G] [Group H] [Finite G] (f : G →* H) : Nat.card G = Nat.card f.ker * Subgroup.index f.ker := by rw [Nat.mul_comm, Subgroup.index_mul_card]
#print axioms q_s4_2_kernel_2_0_s2
theorem q_s4_2_kernel_2_0_0 (G H : Type) [Group G] [Group H] [Finite G] (f : G →* H) : Nat.card G = Nat.card f.ker * Nat.card f.range := Eq.rec (motive := fun w _ => Nat.card G = Nat.card f.ker * w) ((show Nat.card G = Nat.card f.ker * Subgroup.index f.ker from by rw [Nat.mul_comm, Subgroup.index_mul_card])) (Q.indexImage f (Q.kernelIso f))
#print axioms q_s4_2_kernel_2_0_0

-- q_s4_3_zero_1_0
noncomputable abbrev q_s4_3_zero_1_0_s0  : ZMod 6 := 5
#print axioms q_s4_3_zero_1_0_s0
theorem q_s4_3_zero_1_0_trial_s0  : 2 * 5 = (4 : ZMod 6) := by decide
#print axioms q_s4_3_zero_1_0_trial_s0
noncomputable abbrev q_s4_3_zero_1_0_s1  : ZMod 6 := 3
#print axioms q_s4_3_zero_1_0_s1
theorem q_s4_3_zero_1_0_trial_s1  : 3 ≠ (0 : ZMod 6) ∧ 2 * 3 = (0 : ZMod 6) := by decide
#print axioms q_s4_3_zero_1_0_trial_s1
noncomputable abbrev q_s4_3_zero_1_0_s2  : ZMod 6 := 2
#print axioms q_s4_3_zero_1_0_s2
theorem q_s4_3_zero_1_0_trial_s2  : 2 * 2 = (4 : ZMod 6) := by decide
#print axioms q_s4_3_zero_1_0_trial_s2
theorem q_s4_3_zero_1_0_0  : ∃ x : ZMod 6, x ≠ (0 : ZMod 6) ∧ 2 * x = (0 : ZMod 6) := Exists.intro 3 ((show 3 ≠ (0 : ZMod 6) ∧ 2 * 3 = (0 : ZMod 6) from by decide))
#print axioms q_s4_3_zero_1_0_0

-- q_s4_3_zero_2_0
noncomputable abbrev q_s4_3_zero_2_0_s2 (R : Type) [CommRing R] [IsDomain R] (x y : R) (hx : x = 0 → False) (h : x * y = 0) : x * y = 0 → x = 0 ∨ y = 0 := mul_eq_zero.mp
#print axioms q_s4_3_zero_2_0_s2
theorem q_s4_3_zero_2_0_0 (R : Type) [CommRing R] [IsDomain R] (x y : R) (hx : x = 0 → False) (h : x * y = 0) : y = 0 := (fun z₀ => Or.elim z₀ (fun (h₂ : x = 0) => False.elim (hx h₂)) (fun (h₃ : y = 0) => h₃)) (mul_eq_zero.mp h)
#print axioms q_s4_3_zero_2_0_0

-- q_s4_3_ideal_1_0
noncomputable abbrev q_s4_3_ideal_1_0_s1 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : Q.image I a = 0 → a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
#print axioms q_s4_3_ideal_1_0_s1
noncomputable abbrev q_s4_3_ideal_1_0_s2 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : a ∈ I → r * a ∈ I := I.mul_mem_left r
#print axioms q_s4_3_ideal_1_0_s2
noncomputable abbrev q_s4_3_ideal_1_0_s3 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : r * a ∈ I → Q.image I (r * a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
#print axioms q_s4_3_ideal_1_0_s3
noncomputable abbrev q_s4_3_ideal_1_0_s4 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : Q.image I (r * a) = Q.image I r * Q.image I a := map_mul (Ideal.Quotient.mk I) r a
#print axioms q_s4_3_ideal_1_0_s4
noncomputable abbrev q_s4_3_ideal_1_0_s5 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : Q.image I r * 0 = 0 := mul_zero _
#print axioms q_s4_3_ideal_1_0_s5
theorem q_s4_3_ideal_1_0_0 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : Q.image I (r * a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left r (Ideal.Quotient.eq_zero_iff_mem.mp h))
#print axioms q_s4_3_ideal_1_0_0
theorem q_s4_3_ideal_1_0_alt_0 (R : Type) [CommRing R] (I : Ideal R) (a r : R) (h : Q.image I a = 0) : Q.image I (r * a) = 0 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.image I (r * a) = Q.image I r * w) (map_mul (Ideal.Quotient.mk I) r a) h) (mul_zero _)
#print axioms q_s4_3_ideal_1_0_alt_0

-- q_s4_3_hom_exclude_0
noncomputable abbrev q_s4_3_hom_exclude_0_s1 (R S : Type) [CommRing R] [CommRing S] [IsDomain S] (f : R →+* S) (x y : R) (h : f (x * y) = 0) (hx : f x = 0 → False) : f (x * y) = f x * f y := map_mul f x y
#print axioms q_s4_3_hom_exclude_0_s1
noncomputable abbrev q_s4_3_hom_exclude_0_s2 (R S : Type) [CommRing R] [CommRing S] [IsDomain S] (f : R →+* S) (x y : R) (h : f (x * y) = 0) (hx : f x = 0 → False) : f x * f y = 0 → f x = 0 ∨ f y = 0 := mul_eq_zero.mp
#print axioms q_s4_3_hom_exclude_0_s2
theorem q_s4_3_hom_exclude_0_0 (R S : Type) [CommRing R] [CommRing S] [IsDomain S] (f : R →+* S) (x y : R) (h : f (x * y) = 0) (hx : f x = 0 → False) : f y = 0 := (fun z₀ => Or.elim z₀ (fun (h₂ : f x = 0) => False.elim (hx h₂)) (fun (h₃ : f y = 0) => h₃)) (mul_eq_zero.mp (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (map_mul f x y)) h))
#print axioms q_s4_3_hom_exclude_0_0

-- q_s4_4_division_1_0
noncomputable abbrev q_s4_4_division_1_0_s1 (F : Type) [Field F] (a b : F) (ha : a ≠ 0) : F := a⁻¹ * b
#print axioms q_s4_4_division_1_0_s1
noncomputable abbrev q_s4_4_division_1_0_s2 (F : Type) [Field F] (a b : F) (ha : a ≠ 0) : F := a * b
#print axioms q_s4_4_division_1_0_s2
noncomputable abbrev q_s4_4_division_1_0_s3 (F : Type) [Field F] (a b : F) (ha : a ≠ 0) : a * (a⁻¹ * b) = a * a⁻¹ * b := (mul_assoc a a⁻¹ b).symm
#print axioms q_s4_4_division_1_0_s3
noncomputable abbrev q_s4_4_division_1_0_s4 (F : Type) [Field F] (a b : F) (ha : a ≠ 0) : a ≠ 0 → a * a⁻¹ = 1 := mul_inv_cancel₀
#print axioms q_s4_4_division_1_0_s4
noncomputable abbrev q_s4_4_division_1_0_s5 (F : Type) [Field F] (a b : F) (ha : a ≠ 0) : 1 * b = b := one_mul b
#print axioms q_s4_4_division_1_0_s5
theorem q_s4_4_division_1_0_0 (F : Type) [Field F] (a b : F) (ha : a ≠ 0) : ∃ x : F, a * x = b := Exists.intro (a⁻¹ * b) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => a * (a⁻¹ * b) = w * b) ((mul_assoc a a⁻¹ b).symm) (mul_inv_cancel₀ ha)) (one_mul b))
#print axioms q_s4_4_division_1_0_0

-- q_s4_4_finite_1_0
noncomputable abbrev q_s4_4_finite_1_0_s0 (F : Type) [Field F] [Fintype F] (x : F) : x = 0 ∨ x ≠ 0 := eq_or_ne x 0
#print axioms q_s4_4_finite_1_0_s0
noncomputable abbrev q_s4_4_finite_1_0_s1 (F : Type) [Field F] [Fintype F] (x : F) : x = 0 → x ^ Fintype.card F = x := by rintro rfl; exact zero_pow (Fintype.card_pos.ne' : Fintype.card F ≠ 0)
#print axioms q_s4_4_finite_1_0_s1
noncomputable abbrev q_s4_4_finite_1_0_s2 (F : Type) [Field F] [Fintype F] (x : F) : x ≠ 0 → x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x
#print axioms q_s4_4_finite_1_0_s2
noncomputable abbrev q_s4_4_finite_1_0_s3 (F : Type) [Field F] [Fintype F] (x : F) : x ^ (Fintype.card F - 1) = 1 → x ^ Fintype.card F = x := Q.raiseOne x
#print axioms q_s4_4_finite_1_0_s3
theorem q_s4_4_finite_1_0_0 (F : Type) [Field F] [Fintype F] (x : F) : x ^ Fintype.card F = x := (fun z₀ => Or.elim z₀ ((show x = 0 → x ^ Fintype.card F = x from by rintro rfl; exact zero_pow (Fintype.card_pos.ne' : Fintype.card F ≠ 0))) (fun (h : x ≠ 0) => Q.raiseOne x (FiniteField.pow_card_sub_one_eq_one x h))) (eq_or_ne x 0)
#print axioms q_s4_4_finite_1_0_0

-- q_s4_4_ordered_1_0
noncomputable abbrev q_s4_4_ordered_1_0_s0 (F K : Type) [Field F] [Fintype F] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : F →+* K) : ∃ n : Nat, 0 < n ∧ Q.numeral F n = 0 := Q.positiveChar F
#print axioms q_s4_4_ordered_1_0_s0
noncomputable abbrev q_s4_4_ordered_1_0_s1 (F K : Type) [Field F] [Fintype F] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : F →+* K) : ∀ n : Nat, f (Q.numeral F n) = Q.numeral K n := fun n => map_natCast f n
#print axioms q_s4_4_ordered_1_0_s1
noncomputable abbrev q_s4_4_ordered_1_0_s2 (F K : Type) [Field F] [Fintype F] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : F →+* K) : f 0 = 0 := map_zero f
#print axioms q_s4_4_ordered_1_0_s2
noncomputable abbrev q_s4_4_ordered_1_0_s3 (F K : Type) [Field F] [Fintype F] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : F →+* K) : ∀ n : Nat, 0 < n → Q.numeral K n = 0 → False := fun n hn => ne_of_gt (Nat.cast_pos.mpr hn)
#print axioms q_s4_4_ordered_1_0_s3
theorem q_s4_4_ordered_1_0_0 (F K : Type) [Field F] [Fintype F] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : F →+* K) : False := Exists.elim (Q.positiveChar F) (fun (x : Nat) => fun (h : 0 < x ∧ Q.numeral F x = 0) => (show ∀ n : Nat, 0 < n → Q.numeral K n = 0 → False from fun n hn => ne_of_gt (Nat.cast_pos.mpr hn)) x (q_03_project_1_0_0 _ _ h) (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => f w = Q.numeral K x) ((show ∀ n : Nat, f (Q.numeral F n) = Q.numeral K n from fun n => map_natCast f n) x) (q_03_project_right_0_0 _ _ h))) (map_zero f)))
#print axioms q_s4_4_ordered_1_0_0

-- q_s4_5_eval_both_0
noncomputable abbrev q_s4_5_eval_both_0_s2 (F : Type) [Field F] (p q : Polynomial F) (a : F) (b : F) (hp : Polynomial.eval a p = 0) (hq : Polynomial.eval a q = b) : Polynomial.eval a (p + q) = Polynomial.eval a p + Polynomial.eval a q := Polynomial.eval_add
#print axioms q_s4_5_eval_both_0_s2
noncomputable abbrev q_s4_5_eval_both_0_s3 (F : Type) [Field F] (p q : Polynomial F) (a : F) (b : F) (hp : Polynomial.eval a p = 0) (hq : Polynomial.eval a q = b) : Polynomial.eval a (p * q) = Polynomial.eval a p * Polynomial.eval a q := Polynomial.eval_mul
#print axioms q_s4_5_eval_both_0_s3
noncomputable abbrev q_s4_5_eval_both_0_s4 (F : Type) [Field F] (p q : Polynomial F) (a : F) (b : F) (hp : Polynomial.eval a p = 0) (hq : Polynomial.eval a q = b) : 0 + b = b := zero_add b
#print axioms q_s4_5_eval_both_0_s4
noncomputable abbrev q_s4_5_eval_both_0_s5 (F : Type) [Field F] (p q : Polynomial F) (a : F) (b : F) (hp : Polynomial.eval a p = 0) (hq : Polynomial.eval a q = b) : 0 * b = 0 := zero_mul b
#print axioms q_s4_5_eval_both_0_s5
theorem q_s4_5_eval_both_0_0 (F : Type) [Field F] (p q : Polynomial F) (a : F) (b : F) (hp : Polynomial.eval a p = 0) (hq : Polynomial.eval a q = b) : Polynomial.eval a (p + q) = b := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Polynomial.eval a (p + q) = 0 + w) (Eq.rec (motive := fun w _ => Polynomial.eval a (p + q) = w + Polynomial.eval a q) Polynomial.eval_add hp) hq) (zero_add b)
#print axioms q_s4_5_eval_both_0_0
theorem q_s4_5_eval_both_0_1 (F : Type) [Field F] (p q : Polynomial F) (a : F) (b : F) (hp : Polynomial.eval a p = 0) (hq : Polynomial.eval a q = b) : Polynomial.eval a (p * q) = 0 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Polynomial.eval a (p * q) = 0 * w) (Eq.rec (motive := fun w _ => Polynomial.eval a (p * q) = w * Polynomial.eval a q) Polynomial.eval_mul hp) hq) (zero_mul b)
#print axioms q_s4_5_eval_both_0_1

-- q_s4_5_factor_shared_0
noncomputable abbrev q_s4_5_factor_shared_0_s0 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.eval a p = 0) (k : Polynomial.eval a q = 0) : Polynomial F := Polynomial.X - Polynomial.C a
#print axioms q_s4_5_factor_shared_0_s0
noncomputable abbrev q_s4_5_factor_shared_0_s1 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.eval a p = 0) (k : Polynomial.eval a q = 0) : Polynomial F := p
#print axioms q_s4_5_factor_shared_0_s1
noncomputable abbrev q_s4_5_factor_shared_0_s3 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.eval a p = 0) (k : Polynomial.eval a q = 0) : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
#print axioms q_s4_5_factor_shared_0_s3
noncomputable abbrev q_s4_5_factor_shared_0_s4 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.eval a p = 0) (k : Polynomial.eval a q = 0) : Polynomial.eval a p = 0 → Polynomial.X - Polynomial.C a ∣ p := Polynomial.dvd_iff_isRoot.mpr
#print axioms q_s4_5_factor_shared_0_s4
noncomputable abbrev q_s4_5_factor_shared_0_s6 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.eval a p = 0) (k : Polynomial.eval a q = 0) : Polynomial.eval a q = 0 → Polynomial.X - Polynomial.C a ∣ q := Polynomial.dvd_iff_isRoot.mpr
#print axioms q_s4_5_factor_shared_0_s6
theorem q_s4_5_factor_shared_0_0 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.eval a p = 0) (k : Polynomial.eval a q = 0) : ∃ d : Polynomial F, Irreducible d ∧ (d ∣ p ∧ d ∣ q) := Exists.intro (Polynomial.X - Polynomial.C a) (And.intro (Polynomial.irreducible_X_sub_C a) (And.intro (Polynomial.dvd_iff_isRoot.mpr h) (Polynomial.dvd_iff_isRoot.mpr k)))
#print axioms q_s4_5_factor_shared_0_0

-- q_s4_5_double_1_0
noncomputable abbrev q_s4_5_double_1_0_s1 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.IsRoot p a ∧ Polynomial.IsRoot q a) : Polynomial.derivative (p * q) = Polynomial.derivative p * q + p * Polynomial.derivative q := Polynomial.derivative_mul
#print axioms q_s4_5_double_1_0_s1
noncomputable abbrev q_s4_5_double_1_0_s2 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.IsRoot p a ∧ Polynomial.IsRoot q a) : Polynomial.IsRoot q a → Polynomial.IsRoot (Polynomial.derivative p * q) a := fun h => h.dvd (dvd_mul_left _ _)
#print axioms q_s4_5_double_1_0_s2
noncomputable abbrev q_s4_5_double_1_0_s3 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.IsRoot p a ∧ Polynomial.IsRoot q a) : Polynomial.IsRoot p a → Polynomial.IsRoot (p * Polynomial.derivative q) a := fun h => h.dvd (dvd_mul_right _ _)
#print axioms q_s4_5_double_1_0_s3
noncomputable abbrev q_s4_5_double_1_0_s4 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.IsRoot p a ∧ Polynomial.IsRoot q a) : Polynomial.IsRoot (Polynomial.derivative p * q) a → Polynomial.IsRoot (p * Polynomial.derivative q) a → Polynomial.IsRoot (Polynomial.derivative p * q + p * Polynomial.derivative q) a := Q.sumRoot _ _ a
#print axioms q_s4_5_double_1_0_s4
theorem q_s4_5_double_1_0_0 (F : Type) [Field F] (p q : Polynomial F) (a : F) (h : Polynomial.IsRoot p a ∧ Polynomial.IsRoot q a) : Polynomial.IsRoot (Polynomial.derivative (p * q)) a := Eq.rec (motive := fun w _ => Polynomial.IsRoot w a) (Q.sumRoot _ _ a ((show Polynomial.IsRoot q a → Polynomial.IsRoot (Polynomial.derivative p * q) a from fun h => h.dvd (dvd_mul_left _ _)) (q_03_project_right_0_0 _ _ h)) ((show Polynomial.IsRoot p a → Polynomial.IsRoot (p * Polynomial.derivative q) a from fun h => h.dvd (dvd_mul_right _ _)) (q_03_project_1_0_0 _ _ h))) (q_05_symm_1_0_0 _ _ _ Polynomial.derivative_mul)
#print axioms q_s4_5_double_1_0_0

-- q_s4_6_rank_difference_0
noncomputable abbrev q_s4_6_rank_difference_0_s1 (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis (Fin 5) K V) (f : V →ₗ[K] V) (h : Module.finrank K f.ker = 2) : Module.finrank K V = 5 := Q.fiveBasis b
#print axioms q_s4_6_rank_difference_0_s1
noncomputable abbrev q_s4_6_rank_difference_0_s2 (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis (Fin 5) K V) (f : V →ₗ[K] V) (h : Module.finrank K f.ker = 2) : Module.finrank K f.range + Module.finrank K f.ker = Module.finrank K V := f.finrank_range_add_finrank_ker
#print axioms q_s4_6_rank_difference_0_s2
noncomputable abbrev q_s4_6_rank_difference_0_s3 (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis (Fin 5) K V) (f : V →ₗ[K] V) (h : Module.finrank K f.ker = 2) : Module.finrank K f.range + 2 = 5 → Module.finrank K f.range = 3 := by omega
#print axioms q_s4_6_rank_difference_0_s3
noncomputable abbrev q_s4_6_rank_difference_0_s4 (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis (Fin 5) K V) (f : V →ₗ[K] V) (h : Module.finrank K f.ker = 2) : 3 = 2 + 1 := by decide
#print axioms q_s4_6_rank_difference_0_s4
theorem q_s4_6_rank_difference_0_0 (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis (Fin 5) K V) (f : V →ₗ[K] V) (h : Module.finrank K f.ker = 2) : Module.finrank K f.range = Module.finrank K f.ker + 1 := Eq.rec (motive := fun w _ => Module.finrank K f.range = w + 1) (q_05_trans_1_0_0 _ _ _ _ ((show Module.finrank K f.range + 2 = 5 → Module.finrank K f.range = 3 from by omega) (Eq.rec (motive := fun w _ => Module.finrank K f.range + 2 = w) (Eq.rec (motive := fun w _ => Module.finrank K f.range + w = Module.finrank K V) f.finrank_range_add_finrank_ker h) (Q.fiveBasis b))) ((show 3 = 2 + 1 from by decide))) (q_05_symm_1_0_0 _ _ _ h)
#print axioms q_s4_6_rank_difference_0_0

-- q_s4_6_det_1_0
noncomputable abbrev q_s4_6_det_1_0_s1 (n K : Type) [Fintype n] [DecidableEq n] [Field K] (A B : Matrix n n K) (h : Matrix.det A = 0) : Matrix.det (B * A) = Matrix.det B * Matrix.det A := Matrix.det_mul B A
#print axioms q_s4_6_det_1_0_s1
noncomputable abbrev q_s4_6_det_1_0_s2 (n K : Type) [Fintype n] [DecidableEq n] [Field K] (A B : Matrix n n K) (h : Matrix.det A = 0) : Matrix.det (1 : Matrix n n K) = (1 : K) := Matrix.det_one
#print axioms q_s4_6_det_1_0_s2
noncomputable abbrev q_s4_6_det_1_0_s3 (n K : Type) [Fintype n] [DecidableEq n] [Field K] (A B : Matrix n n K) (h : Matrix.det A = 0) : Matrix.det B * 0 = 0 := mul_zero _
#print axioms q_s4_6_det_1_0_s3
noncomputable abbrev q_s4_6_det_1_0_s4 (n K : Type) [Fintype n] [DecidableEq n] [Field K] (A B : Matrix n n K) (h : Matrix.det A = 0) : (1 : K) = 0 → False := one_ne_zero
#print axioms q_s4_6_det_1_0_s4
theorem q_s4_6_det_1_0_0 (n K : Type) [Fintype n] [DecidableEq n] [Field K] (A B : Matrix n n K) (h : Matrix.det A = 0) : B * A = (1 : Matrix n n K) → False := fun (h₂ : B * A = (1 : Matrix n n K)) => one_ne_zero (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ Matrix.det_one) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Matrix.det (1 : Matrix n n K) = Matrix.det B * w) (Eq.rec (motive := fun w _ => Matrix.det w = Matrix.det B * Matrix.det A) (Matrix.det_mul B A) h₂) h) (mul_zero _)))
#print axioms q_s4_6_det_1_0_0

-- q_s4_6_eigen_1_0
noncomputable abbrev q_s4_6_eigen_1_0_s0  : Q.Vec := Q.origin
#print axioms q_s4_6_eigen_1_0_s0
theorem q_s4_6_eigen_1_0_trial_s0  : Q.EigenAt Q.origin ∧ (Q.NonzeroVec Q.origin → False) := Q.zeroVec
#print axioms q_s4_6_eigen_1_0_trial_s0
noncomputable abbrev q_s4_6_eigen_1_0_s1  : Q.Vec := Q.ex
#print axioms q_s4_6_eigen_1_0_s1
theorem q_s4_6_eigen_1_0_trial_s1  : Q.EigenAt Q.ex ∧ Q.NonzeroVec Q.ex := Q.axisOne
#print axioms q_s4_6_eigen_1_0_trial_s1
noncomputable abbrev q_s4_6_eigen_1_0_s2  : Q.Vec := Q.ey
#print axioms q_s4_6_eigen_1_0_s2
theorem q_s4_6_eigen_1_0_trial_s2  : Q.NonzeroVec Q.ey ∧ (Q.EigenAt Q.ey → False) := Q.axisTwo
#print axioms q_s4_6_eigen_1_0_trial_s2
theorem q_s4_6_eigen_1_0_0  : ∃ v : Q.Vec, Q.EigenAt v ∧ Q.NonzeroVec v := Exists.intro Q.ex ((show Q.EigenAt Q.ex ∧ Q.NonzeroVec Q.ex from Q.axisOne))
#print axioms q_s4_6_eigen_1_0_0

-- q_s4_6_eigen_independent_0
noncomputable abbrev q_s4_6_eigen_independent_0_s0  : Q.Vec := Q.origin
#print axioms q_s4_6_eigen_independent_0_s0
theorem q_s4_6_eigen_independent_0_trial_s0  : Q.EigenAt Q.origin ∧ (Q.NonzeroVec Q.origin → False) := Q.zeroVec
#print axioms q_s4_6_eigen_independent_0_trial_s0
noncomputable abbrev q_s4_6_eigen_independent_0_s1  : Q.Vec := Q.ex
#print axioms q_s4_6_eigen_independent_0_s1
theorem q_s4_6_eigen_independent_0_trial_s1  : Q.EigenAt Q.ex ∧ Q.NonzeroVec Q.ex := Q.axisOne
#print axioms q_s4_6_eigen_independent_0_trial_s1
noncomputable abbrev q_s4_6_eigen_independent_0_s2  : Q.Vec := Q.ey
#print axioms q_s4_6_eigen_independent_0_s2
theorem q_s4_6_eigen_independent_0_trial_s2  : Q.NonzeroVec Q.ey ∧ (Q.EigenAt Q.ey → False) := Q.axisTwo
#print axioms q_s4_6_eigen_independent_0_trial_s2
theorem q_s4_6_eigen_independent_0_0  : (∀ v : Q.Vec, Q.EigenAt v → Q.NonzeroVec v) → False := fun (h : ∀ v : Q.Vec, Q.EigenAt v → Q.NonzeroVec v) => q_03_project_right_0_0 _ _ ((show Q.EigenAt Q.origin ∧ (Q.NonzeroVec Q.origin → False) from Q.zeroVec)) (h Q.origin (q_03_project_1_0_0 _ _ ((show Q.EigenAt Q.origin ∧ (Q.NonzeroVec Q.origin → False) from Q.zeroVec))))
#print axioms q_s4_6_eigen_independent_0_0
theorem q_s4_6_eigen_independent_0_1  : (∀ v : Q.Vec, Q.NonzeroVec v → Q.EigenAt v) → False := fun (h₂ : ∀ v : Q.Vec, Q.NonzeroVec v → Q.EigenAt v) => q_03_project_right_0_0 _ _ ((show Q.NonzeroVec Q.ey ∧ (Q.EigenAt Q.ey → False) from Q.axisTwo)) (h₂ Q.ey (q_03_project_1_0_0 _ _ ((show Q.NonzeroVec Q.ey ∧ (Q.EigenAt Q.ey → False) from Q.axisTwo))))
#print axioms q_s4_6_eigen_independent_0_1

-- q_s4_7_character_row_0
noncomputable abbrev q_s4_7_character_row_0_s1 (n : Nat) [NeZero n] (a : ZMod n) (c : DirichletCharacter Complex n) (h : IsUnit a → False) : (IsUnit a → False) → c a = 0 := MulChar.map_nonunit c
#print axioms q_s4_7_character_row_0_s1
noncomputable abbrev q_s4_7_character_row_0_s2 (n : Nat) [NeZero n] (a : ZMod n) (c : DirichletCharacter Complex n) (h : IsUnit a → False) : ∀ b : ZMod n, c (a * b) = c a * c b := fun b => map_mul c a b
#print axioms q_s4_7_character_row_0_s2
noncomputable abbrev q_s4_7_character_row_0_s3 (n : Nat) [NeZero n] (a : ZMod n) (c : DirichletCharacter Complex n) (h : IsUnit a → False) : ∀ b : ZMod n, 0 * c b = 0 := fun b => zero_mul (c b)
#print axioms q_s4_7_character_row_0_s3
theorem q_s4_7_character_row_0_0 (n : Nat) [NeZero n] (a : ZMod n) (c : DirichletCharacter Complex n) (h : IsUnit a → False) : ∀ b : ZMod n, c (a * b) = 0 := fun (x : ZMod n) => q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => c (a * x) = w * c x) ((show ∀ b : ZMod n, c (a * b) = c a * c b from fun b => map_mul c a b) x) (MulChar.map_nonunit c h)) ((show ∀ b : ZMod n, 0 * c b = 0 from fun b => zero_mul (c b)) x)
#print axioms q_s4_7_character_row_0_0

-- q_s4_7_dual_1_0
noncomputable abbrev q_s4_7_dual_1_0_s0 (n : Nat) [NeZero n] (hn : 0 < n) : ∀ k : Nat, 0 < k → Nat.card (DirichletCharacter Complex k) = Nat.totient k := Q.countChars
#print axioms q_s4_7_dual_1_0_s0
noncomputable abbrev q_s4_7_dual_1_0_s1 (n : Nat) [NeZero n] (hn : 0 < n) : Nat.card (Q.Units n) = Nat.totient n := Q.unitsCard n
#print axioms q_s4_7_dual_1_0_s1
noncomputable abbrev q_s4_7_dual_1_0_s3 (n : Nat) [NeZero n] (hn : 0 < n) : Nat := n
#print axioms q_s4_7_dual_1_0_s3
noncomputable abbrev q_s4_7_dual_1_0_s4 (n : Nat) [NeZero n] (hn : 0 < n) : Nat := 5
#print axioms q_s4_7_dual_1_0_s4
noncomputable abbrev q_s4_7_dual_1_0_s5 (n : Nat) [NeZero n] (hn : 0 < n) : 0 < 5 := by decide
#print axioms q_s4_7_dual_1_0_s5
noncomputable abbrev q_s4_7_dual_1_0_s6 (n : Nat) [NeZero n] (hn : 0 < n) : Nat.totient 5 = 4 := by decide
#print axioms q_s4_7_dual_1_0_s6
theorem q_s4_7_dual_1_0_0 (n : Nat) [NeZero n] (hn : 0 < n) : Nat.card (DirichletCharacter Complex n) = Nat.card (Q.Units n) := q_05_trans_1_0_0 _ _ _ _ (Q.countChars n hn) (q_05_symm_1_0_0 _ _ _ (Q.unitsCard n))
#print axioms q_s4_7_dual_1_0_0
theorem q_s4_7_dual_1_0_1 (n : Nat) [NeZero n] (hn : 0 < n) : Nat.card (DirichletCharacter Complex 5) = 4 := q_05_trans_1_0_0 _ _ _ _ (Q.countChars 5 ((show 0 < 5 from by decide))) ((show Nat.totient 5 = 4 from by decide))
#print axioms q_s4_7_dual_1_0_1

-- q_s4_7_orthogonal_1_0
noncomputable abbrev q_s4_7_orthogonal_1_0_s2 (n : Nat) [NeZero n] (a b : ZMod n) (ha : IsUnit a) (h : a ≠ b) : Q.charFilter a b = Q.charSum (a⁻¹ * b) := Q.collect a b
#print axioms q_s4_7_orthogonal_1_0_s2
noncomputable abbrev q_s4_7_orthogonal_1_0_s3 (n : Nat) [NeZero n] (a b : ZMod n) (ha : IsUnit a) (h : a ≠ b) : IsUnit a → a ≠ b → a⁻¹ * b ≠ 1 := fun h n e => n ((ZMod.inv_mul_eq_one_of_isUnit h b).mp e)
#print axioms q_s4_7_orthogonal_1_0_s3
noncomputable abbrev q_s4_7_orthogonal_1_0_s4 (n : Nat) [NeZero n] (a b : ZMod n) (ha : IsUnit a) (h : a ≠ b) : ∀ x : ZMod n, x ≠ 1 → Q.charSum x = 0 := Q.orthogonal
#print axioms q_s4_7_orthogonal_1_0_s4
noncomputable abbrev q_s4_7_orthogonal_1_0_s5 (n : Nat) [NeZero n] (a b : ZMod n) (ha : IsUnit a) (h : a ≠ b) : ZMod n := a⁻¹ * b
#print axioms q_s4_7_orthogonal_1_0_s5
theorem q_s4_7_orthogonal_1_0_0 (n : Nat) [NeZero n] (a b : ZMod n) (ha : IsUnit a) (h : a ≠ b) : Q.charFilter a b = 0 := q_05_trans_1_0_0 _ _ _ _ (Q.collect a b) (Q.orthogonal (a⁻¹ * b) ((show IsUnit a → a ≠ b → a⁻¹ * b ≠ 1 from fun h n e => n ((ZMod.inv_mul_eq_one_of_isUnit h b).mp e)) ha h))
#print axioms q_s4_7_orthogonal_1_0_0

-- q_s4_8_algebraic_1_0
noncomputable abbrev q_s4_8_algebraic_1_0_s2 (F E : Type) [Field F] [Field E] [Algebra F E] (p : Polynomial F) (x : E) (hp : p = 0 → False) (hx : Polynomial.aeval x p = 0) : Polynomial F := p
#print axioms q_s4_8_algebraic_1_0_s2
noncomputable abbrev q_s4_8_algebraic_1_0_s3 (F E : Type) [Field F] [Field E] [Algebra F E] (p : Polynomial F) (x : E) (hp : p = 0 → False) (hx : Polynomial.aeval x p = 0) : Transcendental F x → (∀ q : Polynomial F, Polynomial.aeval x q = 0 → q = 0) := transcendental_iff.mp
#print axioms q_s4_8_algebraic_1_0_s3
theorem q_s4_8_algebraic_1_0_0 (F E : Type) [Field F] [Field E] [Algebra F E] (p : Polynomial F) (x : E) (hp : p = 0 → False) (hx : Polynomial.aeval x p = 0) : Transcendental F x → False := fun (h : Transcendental F x) => hp (transcendental_iff.mp h p hx)
#print axioms q_s4_8_algebraic_1_0_0

-- q_s4_8_splitting_1_0
noncomputable abbrev q_s4_8_splitting_1_0_s2 (F E : Type) [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : E) (p : Polynomial F) (hm : p.Monic) (h : minpoly F x = p * Polynomial.C p.leadingCoeff) : p.Monic → p * Polynomial.C p.leadingCoeff = p := by intro hp; rw [hp.leadingCoeff, Polynomial.C_1, mul_one]
#print axioms q_s4_8_splitting_1_0_s2
noncomputable abbrev q_s4_8_splitting_1_0_s3 (F E : Type) [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : E) (p : Polynomial F) (hm : p.Monic) (h : minpoly F x = p * Polynomial.C p.leadingCoeff) : Q.SplitIn (minpoly F x) E := Q.minimalSplits x
#print axioms q_s4_8_splitting_1_0_s3
theorem q_s4_8_splitting_1_0_0 (F E : Type) [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : E) (p : Polynomial F) (hm : p.Monic) (h : minpoly F x = p * Polynomial.C p.leadingCoeff) : Q.SplitIn p E := Eq.rec (motive := fun w _ => Q.SplitIn w E) (Q.minimalSplits x) (q_05_trans_1_0_0 _ _ _ _ h ((show p.Monic → p * Polynomial.C p.leadingCoeff = p from by intro hp; rw [hp.leadingCoeff, Polynomial.C_1, mul_one]) hm))
#print axioms q_s4_8_splitting_1_0_0

-- q_s4_8_galois_1_0
noncomputable abbrev q_s4_8_galois_1_0_s1 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K L : IntermediateField F E) (h : K ≤ L) : IntermediateField.fixedField (IntermediateField.fixingSubgroup L) = L := IsGalois.fixedField_fixingSubgroup L
#print axioms q_s4_8_galois_1_0_s1
noncomputable abbrev q_s4_8_galois_1_0_s2 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K L : IntermediateField F E) (h : K ≤ L) : K ≤ IntermediateField.fixedField (IntermediateField.fixingSubgroup L) → IntermediateField.fixingSubgroup L ≤ IntermediateField.fixingSubgroup K := (IntermediateField.le_iff_le _ _).mp
#print axioms q_s4_8_galois_1_0_s2
theorem q_s4_8_galois_1_0_0 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K L : IntermediateField F E) (h : K ≤ L) : IntermediateField.fixingSubgroup L ≤ IntermediateField.fixingSubgroup K := (IntermediateField.le_iff_le _ _).mp (Eq.rec (motive := fun w _ => K ≤ w) h (q_05_symm_1_0_0 _ _ _ (IsGalois.fixedField_fixingSubgroup L)))
#print axioms q_s4_8_galois_1_0_0

-- q_s4_8_galois_2_0
noncomputable abbrev q_s4_8_galois_2_0_s0 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E) (H : Subgroup (E ≃ₐ[F] E)) : IntermediateField.fixingSubgroup (IntermediateField.fixedField H) = H := IntermediateField.fixingSubgroup_fixedField H
#print axioms q_s4_8_galois_2_0_s0
noncomputable abbrev q_s4_8_galois_2_0_s1 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E) (H : Subgroup (E ≃ₐ[F] E)) : IntermediateField.fixedField (IntermediateField.fixingSubgroup K) = K := IsGalois.fixedField_fixingSubgroup K
#print axioms q_s4_8_galois_2_0_s1
theorem q_s4_8_galois_2_0_0 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E) (H : Subgroup (E ≃ₐ[F] E)) : IntermediateField.fixedField H = K → IntermediateField.fixingSubgroup K = H := fun (h : IntermediateField.fixedField H = K) => Eq.rec (motive := fun w _ => IntermediateField.fixingSubgroup w = H) (IntermediateField.fixingSubgroup_fixedField H) h
#print axioms q_s4_8_galois_2_0_0
theorem q_s4_8_galois_2_0_1 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E) (H : Subgroup (E ≃ₐ[F] E)) : IntermediateField.fixingSubgroup K = H → IntermediateField.fixedField H = K := fun (h₂ : IntermediateField.fixingSubgroup K = H) => Eq.rec (motive := fun w _ => IntermediateField.fixedField w = K) (IsGalois.fixedField_fixingSubgroup K) h₂
#print axioms q_s4_8_galois_2_0_1

-- q_s4_8_radicals_1_0
noncomputable abbrev q_s4_8_radicals_1_0_s3 (F E : Type) [Field F] [Field E] [Algebra F E] (p : Polynomial F) (x : E) (irred : Irreducible p) (root : Polynomial.aeval x p = 0) (bad : Q.SolvableGal p → False) : x ∈ solvableByRad F E → Irreducible p → Polynomial.aeval x p = 0 → Q.SolvableGal p := fun hr hi hx => isSolvable_gal_of_irreducible hr hi hx
#print axioms q_s4_8_radicals_1_0_s3
theorem q_s4_8_radicals_1_0_0 (F E : Type) [Field F] [Field E] [Algebra F E] (p : Polynomial F) (x : E) (irred : Irreducible p) (root : Polynomial.aeval x p = 0) (bad : Q.SolvableGal p → False) : x ∈ solvableByRad F E → False := fun (h : x ∈ solvableByRad F E) => bad ((show x ∈ solvableByRad F E → Irreducible p → Polynomial.aeval x p = 0 → Q.SolvableGal p from fun hr hi hx => isSolvable_gal_of_irreducible hr hi hx) h irred root)
#print axioms q_s4_8_radicals_1_0_0

-- q_s4_8_radicals_2_0
noncomputable abbrev q_s4_8_radicals_2_0_s0  : Nat := 1
#print axioms q_s4_8_radicals_2_0_s0
theorem q_s4_8_radicals_2_0_trial_s0  : 1 < 4 ∧ (Q.Eisen 1 → False) := by decide
#print axioms q_s4_8_radicals_2_0_trial_s0
noncomputable abbrev q_s4_8_radicals_2_0_s1  : Nat := 6
#print axioms q_s4_8_radicals_2_0_s1
theorem q_s4_8_radicals_2_0_trial_s1  : (6 < 4 → False) ∧ Q.Eisen 6 := by decide
#print axioms q_s4_8_radicals_2_0_trial_s1
noncomputable abbrev q_s4_8_radicals_2_0_s2  : Nat := 2
#print axioms q_s4_8_radicals_2_0_s2
theorem q_s4_8_radicals_2_0_trial_s2  : 2 < 4 ∧ Q.Eisen 2 := by decide
#print axioms q_s4_8_radicals_2_0_trial_s2
noncomputable abbrev q_s4_8_radicals_2_0_s3  : Nat := 4
#print axioms q_s4_8_radicals_2_0_s3
theorem q_s4_8_radicals_2_0_trial_s3  : (4 < 4 → False) ∧ (Q.Eisen 4 → False) := by decide
#print axioms q_s4_8_radicals_2_0_trial_s3
noncomputable abbrev q_s4_8_radicals_2_0_s4  : ∀ b : Nat, Q.Eisen b → Irreducible (Q.quintic b) := Q.irreducibleQuintic
#print axioms q_s4_8_radicals_2_0_s4
theorem q_s4_8_radicals_2_0_0  : ∃ b : Nat, b < 4 ∧ Irreducible (Q.quintic b) := Exists.intro 2 (And.intro (q_03_project_1_0_0 _ _ ((show 2 < 4 ∧ Q.Eisen 2 from by decide))) (Q.irreducibleQuintic 2 (q_03_project_right_0_0 _ _ ((show 2 < 4 ∧ Q.Eisen 2 from by decide)))))
#print axioms q_s4_8_radicals_2_0_0

-- q_s4_8_radicals_3_0
noncomputable abbrev q_s4_8_radicals_3_0_s2 (b : Nat) (hb : b < 4) (hi : Irreducible (Q.quintic b)) : Irreducible (Q.quintic b) → Q.fiveRoots b := Q.countRoots b
#print axioms q_s4_8_radicals_3_0_s2
noncomputable abbrev q_s4_8_radicals_3_0_s3 (b : Nat) (hb : b < 4) (hi : Irreducible (Q.quintic b)) : b < 4 → Irreducible (Q.quintic b) → Q.fullAction b := Q.allPermutations b
#print axioms q_s4_8_radicals_3_0_s3
noncomputable abbrev q_s4_8_radicals_3_0_s4 (b : Nat) (hb : b < 4) (hi : Irreducible (Q.quintic b)) : Q.fullAction b → Q.SolvableGal (Q.quintic b) → Q.permSolvable b := Q.solvableImage b
#print axioms q_s4_8_radicals_3_0_s4
noncomputable abbrev q_s4_8_radicals_3_0_s5 (b : Nat) (hb : b < 4) (hi : Irreducible (Q.quintic b)) : Q.fiveRoots b → Q.permSolvable b → False := Q.permObstruction b
#print axioms q_s4_8_radicals_3_0_s5
theorem q_s4_8_radicals_3_0_0 (b : Nat) (hb : b < 4) (hi : Irreducible (Q.quintic b)) : Q.SolvableGal (Q.quintic b) → False := fun (h : Q.SolvableGal (Q.quintic b)) => Q.permObstruction b (Q.countRoots b hi) (Q.solvableImage b (Q.allPermutations b hb hi) h)
#print axioms q_s4_8_radicals_3_0_0

-- q_s4_8_radicals_4_0
noncomputable abbrev q_s4_8_radicals_4_0_s0  : ∃ b : Nat, b < 4 ∧ Irreducible (Q.quintic b) := q_s4_8_radicals_2_0_0
#print axioms q_s4_8_radicals_4_0_s0
noncomputable abbrev q_s4_8_radicals_4_0_s1  : ∀ b : Nat, Irreducible (Q.quintic b) → (∃ x : Complex, IsAlgebraic Rat x ∧ Polynomial.aeval x (Q.quintic b) = 0) := Q.algebraicRoot
#print axioms q_s4_8_radicals_4_0_s1
noncomputable abbrev q_s4_8_radicals_4_0_s2  : ∀ b : Nat, b < 4 → Irreducible (Q.quintic b) → Q.SolvableGal (Q.quintic b) → False := q_s4_8_radicals_3_0_0
#print axioms q_s4_8_radicals_4_0_s2
noncomputable abbrev q_s4_8_radicals_4_0_s3  : ∀ b : Nat, ∀ x : Complex, Irreducible (Q.quintic b) → Polynomial.aeval x (Q.quintic b) = 0 → (Q.SolvableGal (Q.quintic b) → False) → x ∈ solvableByRad Rat Complex → False := fun b x => q_s4_8_radicals_1_0_0 Rat Complex (Q.quintic b) x
#print axioms q_s4_8_radicals_4_0_s3
theorem q_s4_8_radicals_4_0_0  : ∃ x : Complex, IsAlgebraic Rat x ∧ (x ∈ solvableByRad Rat Complex → False) := Exists.elim q_s4_8_radicals_2_0_0 (fun (x : Nat) => fun (h : x < 4 ∧ Irreducible (Q.quintic x)) => Exists.elim (Q.algebraicRoot x (q_03_project_right_0_0 _ _ h)) (fun (x₃ : Complex) => fun (h₂ : IsAlgebraic Rat x₃ ∧ Polynomial.aeval x₃ (Q.quintic x) = 0) => Exists.intro x₃ (And.intro (q_03_project_1_0_0 _ _ h₂) ((show ∀ b : Nat, ∀ x : Complex, Irreducible (Q.quintic b) → Polynomial.aeval x (Q.quintic b) = 0 → (Q.SolvableGal (Q.quintic b) → False) → x ∈ solvableByRad Rat Complex → False from fun b x => q_s4_8_radicals_1_0_0 Rat Complex (Q.quintic b) x) x x₃ (q_03_project_right_0_0 _ _ h) (q_03_project_right_0_0 _ _ h₂) (q_s4_8_radicals_3_0_0 x (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ h))))))
#print axioms q_s4_8_radicals_4_0_0

-- q_s5_1_completion_1_0
noncomputable abbrev q_s5_1_completion_1_0_s1 (u v w : Q.Approx) (h : Q.SameReal u v) : Q.SameReal u v → Real.mk u = Real.mk v := Real.mk_eq.mpr
#print axioms q_s5_1_completion_1_0_s1
noncomputable abbrev q_s5_1_completion_1_0_s2 (u v w : Q.Approx) (h : Q.SameReal u v) : Real.mk (u + w) = Real.mk u + Real.mk w := Real.mk_add
#print axioms q_s5_1_completion_1_0_s2
noncomputable abbrev q_s5_1_completion_1_0_s3 (u v w : Q.Approx) (h : Q.SameReal u v) : Real.mk (v + w) = Real.mk v + Real.mk w := Real.mk_add
#print axioms q_s5_1_completion_1_0_s3
theorem q_s5_1_completion_1_0_0 (u v w : Q.Approx) (h : Q.SameReal u v) : Real.mk (u + w) = Real.mk (v + w) := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w1 _ => Real.mk (u + w) = w1 + Real.mk w) Real.mk_add (Real.mk_eq.mpr h)) (q_05_symm_1_0_0 _ _ _ Real.mk_add)
#print axioms q_s5_1_completion_1_0_0

-- q_s5_1_root_1_0
noncomputable abbrev q_s5_1_root_1_0_s0  : Real := Real.sqrt 2
#print axioms q_s5_1_root_1_0_s0
noncomputable abbrev q_s5_1_root_1_0_s1  : Real := 2
#print axioms q_s5_1_root_1_0_s1
noncomputable abbrev q_s5_1_root_1_0_s2  : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
#print axioms q_s5_1_root_1_0_s2
noncomputable abbrev q_s5_1_root_1_0_s3  : (0 : Real) ≤ 2 := by norm_num
#print axioms q_s5_1_root_1_0_s3
noncomputable abbrev q_s5_1_root_1_0_s4  : (0 : Real) ≤ 2 → Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt
#print axioms q_s5_1_root_1_0_s4
theorem q_s5_1_root_1_0_0  : ∃ x : Real, 0 ≤ x ∧ x * x = 2 := Exists.intro (Real.sqrt 2) (And.intro (Real.sqrt_nonneg 2) (Real.mul_self_sqrt ((show (0 : Real) ≤ 2 from by norm_num))))
#print axioms q_s5_1_root_1_0_0

-- q_s5_1_root_2_0
noncomputable abbrev q_s5_1_root_2_0_s0 (q : Rat) : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
#print axioms q_s5_1_root_2_0_s0
noncomputable abbrev q_s5_1_root_2_0_s1 (q : Rat) : Q.asReal q * Q.asReal q = 2 → q * q = 2 := Q.reflectSquare q
#print axioms q_s5_1_root_2_0_s1
noncomputable abbrev q_s5_1_root_2_0_s2 (q : Rat) : q * q = 2 → False := q_s2_6_sqrt_2_0_0 q
#print axioms q_s5_1_root_2_0_s2
theorem q_s5_1_root_2_0_0 (q : Rat) : Q.asReal q = Real.sqrt 2 → False := fun (h : Q.asReal q = Real.sqrt 2) => q_s2_6_sqrt_2_0_0 q (Q.reflectSquare q (Eq.rec (motive := fun w _ => w * w = 2) (Real.mul_self_sqrt (by norm_num)) (q_05_symm_1_0_0 _ _ _ h)))
#print axioms q_s5_1_root_2_0_0

-- q_s5_1_bounds_1_0
noncomputable abbrev q_s5_1_bounds_1_0_s0  : Real := 0
#print axioms q_s5_1_bounds_1_0_s0
theorem q_s5_1_bounds_1_0_trial_s0  : Q.Upper Q.unitOpen 0 → False := Q.zeroNotUpper
#print axioms q_s5_1_bounds_1_0_trial_s0
noncomputable abbrev q_s5_1_bounds_1_0_s1  : Real := 2
#print axioms q_s5_1_bounds_1_0_s1
theorem q_s5_1_bounds_1_0_trial_s1  : Q.Upper Q.unitOpen 2 ∧ (IsLUB Q.unitOpen 2 → False) := Q.twoNotLeast
#print axioms q_s5_1_bounds_1_0_trial_s1
noncomputable abbrev q_s5_1_bounds_1_0_s2  : Real := 1
#print axioms q_s5_1_bounds_1_0_s2
theorem q_s5_1_bounds_1_0_trial_s2  : IsLUB Q.unitOpen 1 := Q.unitSup
#print axioms q_s5_1_bounds_1_0_trial_s2
theorem q_s5_1_bounds_1_0_0  : ∃ b : Real, IsLUB Q.unitOpen b := Exists.intro 1 ((show IsLUB Q.unitOpen 1 from Q.unitSup))
#print axioms q_s5_1_bounds_1_0_0

-- q_s5_1_bounds_2_0
noncomputable abbrev q_s5_1_bounds_2_0_s2 (S : Set Real) (ne : S.Nonempty) (bd : BddBelow S ∧ BddAbove S) : S.Nonempty → BddBelow S → (∃ a : Real, IsGLB S a) := Real.exists_isGLB
#print axioms q_s5_1_bounds_2_0_s2
noncomputable abbrev q_s5_1_bounds_2_0_s3 (S : Set Real) (ne : S.Nonempty) (bd : BddBelow S ∧ BddAbove S) : S.Nonempty → BddAbove S → (∃ b : Real, IsLUB S b) := Real.exists_isLUB
#print axioms q_s5_1_bounds_2_0_s3
theorem q_s5_1_bounds_2_0_0 (S : Set Real) (ne : S.Nonempty) (bd : BddBelow S ∧ BddAbove S) : ∃ b : Real, IsLUB S b := Real.exists_isLUB ne (q_03_project_right_0_0 _ _ bd)
#print axioms q_s5_1_bounds_2_0_0
theorem q_s5_1_bounds_2_0_1 (S : Set Real) (ne : S.Nonempty) (bd : BddBelow S ∧ BddAbove S) : ∃ a : Real, IsGLB S a := Real.exists_isGLB ne (q_03_project_1_0_0 _ _ bd)
#print axioms q_s5_1_bounds_2_0_1

-- q_s5_2_threshold_1_0
noncomputable abbrev q_s5_2_threshold_1_0_s0  : Nat := 2
#print axioms q_s5_2_threshold_1_0_s0
theorem q_s5_2_threshold_1_0_trial_s0  : Q.recip 2 < Q.recipQuarter → False := by norm_num [Q.recip, Q.recipQuarter]
#print axioms q_s5_2_threshold_1_0_trial_s0
noncomputable abbrev q_s5_2_threshold_1_0_s1  : Nat := 3
#print axioms q_s5_2_threshold_1_0_s1
theorem q_s5_2_threshold_1_0_trial_s1  : Q.recip 3 = Q.recipQuarter := by norm_num [Q.recip, Q.recipQuarter]
#print axioms q_s5_2_threshold_1_0_trial_s1
noncomputable abbrev q_s5_2_threshold_1_0_s2  : Nat := 4
#print axioms q_s5_2_threshold_1_0_s2
theorem q_s5_2_threshold_1_0_trial_s2  : Q.recip 4 < Q.recipQuarter := by norm_num [Q.recip, Q.recipQuarter]
#print axioms q_s5_2_threshold_1_0_trial_s2
noncomputable abbrev q_s5_2_threshold_1_0_s3  : ∀ k : Nat, Q.recip k < Q.recipQuarter → Q.Tail Q.recipQuarter k := Q.tailAt Q.recipQuarter
#print axioms q_s5_2_threshold_1_0_s3
theorem q_s5_2_threshold_1_0_0  : ∃ k : Nat, Q.Tail Q.recipQuarter k := Exists.intro 4 (Q.tailAt Q.recipQuarter 4 ((show Q.recip 4 < Q.recipQuarter from by norm_num [Q.recip, Q.recipQuarter])))
#print axioms q_s5_2_threshold_1_0_0

-- q_s5_2_threshold_2_0
noncomputable abbrev q_s5_2_threshold_2_0_s0 (e : Real) : 0 < e → (∃ n : Nat, Q.recip n < e) := exists_nat_one_div_lt
#print axioms q_s5_2_threshold_2_0_s0
noncomputable abbrev q_s5_2_threshold_2_0_s1 (e : Real) : ∀ n : Nat, Q.recip n < e → Q.Tail e n := Q.tailAt e
#print axioms q_s5_2_threshold_2_0_s1
theorem q_s5_2_threshold_2_0_0 (e : Real) : 0 < e → (∃ k : Nat, Q.Tail e k) := fun (h : 0 < e) => Exists.elim (exists_nat_one_div_lt h) (fun (x₂ : Nat) => fun (h₂ : Q.recip x₂ < e) => Exists.intro x₂ (Q.tailAt e x₂ h₂))
#print axioms q_s5_2_threshold_2_0_0

-- q_s5_2_uniform_1_0
noncomputable abbrev q_s5_2_uniform_1_0_s0 (k : Nat) : Real := Q.recip k
#print axioms q_s5_2_uniform_1_0_s0
noncomputable abbrev q_s5_2_uniform_1_0_s1 (k : Nat) : 0 < Q.recip k := Q.recipPos k
#print axioms q_s5_2_uniform_1_0_s1
noncomputable abbrev q_s5_2_uniform_1_0_s2 (k : Nat) : Q.Tail (Q.recip k) k → Q.recip k < Q.recip k := fun h => h k le_rfl
#print axioms q_s5_2_uniform_1_0_s2
noncomputable abbrev q_s5_2_uniform_1_0_s3 (k : Nat) : Q.recip k < Q.recip k → False := lt_irrefl _
#print axioms q_s5_2_uniform_1_0_s3
theorem q_s5_2_uniform_1_0_0 (k : Nat) : (∀ e : Real, 0 < e → Q.Tail e k) → False := fun (h : ∀ e : Real, 0 < e → Q.Tail e k) => lt_irrefl _ ((show Q.Tail (Q.recip k) k → Q.recip k < Q.recip k from fun h => h k le_rfl) (h (Q.recip k) (Q.recipPos k)))
#print axioms q_s5_2_uniform_1_0_0

-- q_s5_2_limit_1_0
noncomputable abbrev q_s5_2_limit_1_0_s0 (v : Nat → Real) (a b : Real) (hv : Q.Limit v a) (hs : Q.Limit (Q.recip + v) b) : ∀ e : Real, 0 < e → (∃ k : Nat, Q.Tail e k) := q_s5_2_threshold_2_0_0
#print axioms q_s5_2_limit_1_0_s0
noncomputable abbrev q_s5_2_limit_1_0_s1 (v : Nat → Real) (a b : Real) (hv : Q.Limit v a) (hs : Q.Limit (Q.recip + v) b) : (∀ e : Real, 0 < e → (∃ k : Nat, Q.Tail e k)) → Q.Limit Q.recip 0 := Q.tailLimit
#print axioms q_s5_2_limit_1_0_s1
noncomputable abbrev q_s5_2_limit_1_0_s3 (v : Nat → Real) (a b : Real) (hv : Q.Limit v a) (hs : Q.Limit (Q.recip + v) b) : Q.Limit Q.recip 0 → Q.Limit v a → Q.Limit (Q.recip + v) (0 + a) := Q.limitAdd
#print axioms q_s5_2_limit_1_0_s3
noncomputable abbrev q_s5_2_limit_1_0_s4 (v : Nat → Real) (a b : Real) (hv : Q.Limit v a) (hs : Q.Limit (Q.recip + v) b) : 0 + a = a := zero_add a
#print axioms q_s5_2_limit_1_0_s4
noncomputable abbrev q_s5_2_limit_1_0_s6 (v : Nat → Real) (a b : Real) (hv : Q.Limit v a) (hs : Q.Limit (Q.recip + v) b) : Q.Limit (Q.recip + v) b → Q.Limit (Q.recip + v) a → b = a := Q.limitUnique
#print axioms q_s5_2_limit_1_0_s6
theorem q_s5_2_limit_1_0_0 (v : Nat → Real) (a b : Real) (hv : Q.Limit v a) (hs : Q.Limit (Q.recip + v) b) : b = a := Q.limitUnique hs (Eq.rec (motive := fun w _ => Q.Limit (Q.recip + v) w) (Q.limitAdd (Q.tailLimit q_s5_2_threshold_2_0_0) hv) (zero_add a))
#print axioms q_s5_2_limit_1_0_0

-- q_s5_2_cauchy_1_0
noncomputable abbrev q_s5_2_cauchy_1_0_s1 (u : Nat → Real) (h : BddAbove (Set.range u) ∧ Monotone u) : Monotone u → BddAbove (Set.range u) → Q.Limit u (Q.ceiling u) := Q.boundedMono u
#print axioms q_s5_2_cauchy_1_0_s1
noncomputable abbrev q_s5_2_cauchy_1_0_s2 (u : Nat → Real) (h : BddAbove (Set.range u) ∧ Monotone u) : Q.Limit u (Q.ceiling u) → CauchySeq u := Filter.Tendsto.cauchySeq
#print axioms q_s5_2_cauchy_1_0_s2
theorem q_s5_2_cauchy_1_0_0 (u : Nat → Real) (h : BddAbove (Set.range u) ∧ Monotone u) : CauchySeq u := Filter.Tendsto.cauchySeq (Q.boundedMono u (q_03_project_right_0_0 _ _ h) (q_03_project_1_0_0 _ _ h))
#print axioms q_s5_2_cauchy_1_0_0

-- q_s5_2_cauchy_2_0
noncomputable abbrev q_s5_2_cauchy_2_0_s2 (u : Nat → Real) (a : Real) (hc : CauchySeq u) (only : ∀ x : Real, Q.Limit u x → x = a) : CauchySeq u → (∃ x : Real, Q.Limit u x) := cauchySeq_tendsto_of_complete
#print axioms q_s5_2_cauchy_2_0_s2
theorem q_s5_2_cauchy_2_0_0 (u : Nat → Real) (a : Real) (hc : CauchySeq u) (only : ∀ x : Real, Q.Limit u x → x = a) : Q.Limit u a := Exists.elim (cauchySeq_tendsto_of_complete hc) (fun (x : Real) => fun (h : Q.Limit u x) => Eq.rec (motive := fun w _ => Q.Limit u w) h (only x h))
#print axioms q_s5_2_cauchy_2_0_0

-- q_s5_3_harmonic_1_0
noncomputable abbrev q_s5_3_harmonic_1_0_s0  : Q.Escapes (Q.partials Q.recip) := Real.tendsto_sum_range_one_div_nat_succ_atTop
#print axioms q_s5_3_harmonic_1_0_s0
noncomputable abbrev q_s5_3_harmonic_1_0_s1  : Q.Escapes (Q.partials Q.recip) → (∀ a : Real, Q.Limit (Q.partials Q.recip) a → False) := Q.notFinite _
#print axioms q_s5_3_harmonic_1_0_s1
noncomputable abbrev q_s5_3_harmonic_1_0_s2  : Q.Converges Q.recip → (∃ a : Real, Q.Limit (Q.partials Q.recip) a) := fun h => h
#print axioms q_s5_3_harmonic_1_0_s2
theorem q_s5_3_harmonic_1_0_0  : Q.Converges Q.recip → False := fun (h : Q.Converges Q.recip) => Exists.elim ((show Q.Converges Q.recip → (∃ a : Real, Q.Limit (Q.partials Q.recip) a) from fun h => h) h) (Q.notFinite _ Real.tendsto_sum_range_one_div_nat_succ_atTop)
#print axioms q_s5_3_harmonic_1_0_0

-- q_s5_3_alternate_1_0
noncomputable abbrev q_s5_3_alternate_1_0_s0  : Antitone Q.recip := fun _ _ h => Q.recipAnti h
#print axioms q_s5_3_alternate_1_0_s0
noncomputable abbrev q_s5_3_alternate_1_0_s1  : Q.Limit Q.recip 0 := Q.tailLimit q_s5_2_threshold_2_0_0
#print axioms q_s5_3_alternate_1_0_s1
noncomputable abbrev q_s5_3_alternate_1_0_s2  : Antitone Q.recip → Q.Limit Q.recip 0 → Q.Converges Q.alternating := Q.altConverges
#print axioms q_s5_3_alternate_1_0_s2
noncomputable abbrev q_s5_3_alternate_1_0_s3  : Q.absolute Q.alternating = Q.recip := Q.absAlt
#print axioms q_s5_3_alternate_1_0_s3
noncomputable abbrev q_s5_3_alternate_1_0_s4  : Q.Converges Q.recip → False := q_s5_3_harmonic_1_0_0
#print axioms q_s5_3_alternate_1_0_s4
theorem q_s5_3_alternate_1_0_0  : Q.Converges Q.alternating ∧ (Q.Converges (Q.absolute Q.alternating) → False) := And.intro (Q.altConverges ((show Antitone Q.recip from fun _ _ h => Q.recipAnti h)) (Q.tailLimit q_s5_2_threshold_2_0_0)) (Eq.rec (motive := fun w _ => Q.Converges w → False) q_s5_3_harmonic_1_0_0 (q_05_symm_1_0_0 _ _ _ Q.absAlt))
#print axioms q_s5_3_alternate_1_0_0

-- q_s5_3_product_bound_0
noncomputable abbrev q_s5_3_product_bound_0_s2 (u v : Nat → Real) (hv : Q.Converges (Q.absolute v)) (hu : Q.ProductConverges u → False) : Q.Converges (Q.absolute v) → Summable v := Q.absSummable v
#print axioms q_s5_3_product_bound_0_s2
noncomputable abbrev q_s5_3_product_bound_0_s3 (u v : Nat → Real) (hv : Q.Converges (Q.absolute v)) (hu : Q.ProductConverges u → False) : Summable v → Q.Dominated u v → Summable u := fun h b => Summable.of_norm_bounded h b
#print axioms q_s5_3_product_bound_0_s3
noncomputable abbrev q_s5_3_product_bound_0_s4 (u v : Nat → Real) (hv : Q.Converges (Q.absolute v)) (hu : Q.ProductConverges u → False) : Summable u → Q.ProductConverges u := Real.multipliable_one_add_of_summable
#print axioms q_s5_3_product_bound_0_s4
noncomputable abbrev q_s5_3_product_bound_0_s5 (u v : Nat → Real) (hv : Q.Converges (Q.absolute v)) (hu : Q.ProductConverges u → False) : Summable v → Q.ProductConverges v := Real.multipliable_one_add_of_summable
#print axioms q_s5_3_product_bound_0_s5
theorem q_s5_3_product_bound_0_0 (u v : Nat → Real) (hv : Q.Converges (Q.absolute v)) (hu : Q.ProductConverges u → False) : Q.ProductConverges v := Real.multipliable_one_add_of_summable (Q.absSummable v hv)
#print axioms q_s5_3_product_bound_0_0
theorem q_s5_3_product_bound_0_1 (u v : Nat → Real) (hv : Q.Converges (Q.absolute v)) (hu : Q.ProductConverges u → False) : Q.Dominated u v → False := fun (h : Q.Dominated u v) => hu (Real.multipliable_one_add_of_summable ((show Summable v → Q.Dominated u v → Summable u from fun h b => Summable.of_norm_bounded h b) (Q.absSummable v hv) h))
#print axioms q_s5_3_product_bound_0_1

-- q_s5_4_open_1_0
noncomputable abbrev q_s5_4_open_1_0_s2 (M : Type) [MetricSpace M] (x y : M) (r : Real) (S : Set M) (h : dist x y < r) (sub : Metric.ball x r ⊆ S) : dist x y = dist y x := dist_comm x y
#print axioms q_s5_4_open_1_0_s2
noncomputable abbrev q_s5_4_open_1_0_s3 (M : Type) [MetricSpace M] (x y : M) (r : Real) (S : Set M) (h : dist x y < r) (sub : Metric.ball x r ⊆ S) : dist y x < r → y ∈ Metric.ball x r := Metric.mem_ball.mpr
#print axioms q_s5_4_open_1_0_s3
noncomputable abbrev q_s5_4_open_1_0_s4 (M : Type) [MetricSpace M] (x y : M) (r : Real) (S : Set M) (h : dist x y < r) (sub : Metric.ball x r ⊆ S) : Metric.ball x r ⊆ S → y ∈ Metric.ball x r → y ∈ S := fun h hy => h hy
#print axioms q_s5_4_open_1_0_s4
theorem q_s5_4_open_1_0_0 (M : Type) [MetricSpace M] (x y : M) (r : Real) (S : Set M) (h : dist x y < r) (sub : Metric.ball x r ⊆ S) : y ∈ S := (show Metric.ball x r ⊆ S → y ∈ Metric.ball x r → y ∈ S from fun h hy => h hy) sub (Metric.mem_ball.mpr (Eq.rec (motive := fun w _ => w < r) h (dist_comm x y)))
#print axioms q_s5_4_open_1_0_0

-- q_s5_4_closed_1_0
noncomputable abbrev q_s5_4_closed_1_0_s2 (S : Set Real) (ho : IsOpen Sᶜ) (hb : Bornology.IsBounded S) : IsOpen Sᶜ → IsClosed S := isOpen_compl_iff.mp
#print axioms q_s5_4_closed_1_0_s2
noncomputable abbrev q_s5_4_closed_1_0_s3 (S : Set Real) (ho : IsOpen Sᶜ) (hb : Bornology.IsBounded S) : IsClosed S → IsComplete S := IsClosed.isComplete
#print axioms q_s5_4_closed_1_0_s3
noncomputable abbrev q_s5_4_closed_1_0_s4 (S : Set Real) (ho : IsOpen Sᶜ) (hb : Bornology.IsBounded S) : IsClosed S ∧ Bornology.IsBounded S → IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr
#print axioms q_s5_4_closed_1_0_s4
theorem q_s5_4_closed_1_0_0 (S : Set Real) (ho : IsOpen Sᶜ) (hb : Bornology.IsBounded S) : IsComplete S := IsClosed.isComplete (isOpen_compl_iff.mp ho)
#print axioms q_s5_4_closed_1_0_0
theorem q_s5_4_closed_1_0_1 (S : Set Real) (ho : IsOpen Sᶜ) (hb : Bornology.IsBounded S) : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr (And.intro (isOpen_compl_iff.mp ho) hb)
#print axioms q_s5_4_closed_1_0_1

-- q_s5_4_subsequence_1_0
noncomputable abbrev q_s5_4_subsequence_1_0_s1 (u : Nat → Real) (a b : Real) (hu : Q.InSet u (Set.Icc a b)) : IsCompact (Set.Icc a b) := isCompact_Icc
#print axioms q_s5_4_subsequence_1_0_s1
noncomputable abbrev q_s5_4_subsequence_1_0_s2 (u : Nat → Real) (a b : Real) (hu : Q.InSet u (Set.Icc a b)) : IsCompact (Set.Icc a b) → Q.InSet u (Set.Icc a b) → (∃ x : Real, x ∈ Set.Icc a b ∧ Q.SubLimit u x) := Q.subLimit _ u
#print axioms q_s5_4_subsequence_1_0_s2
theorem q_s5_4_subsequence_1_0_0 (u : Nat → Real) (a b : Real) (hu : Q.InSet u (Set.Icc a b)) : ∃ x : Real, Q.SubLimit u x := Exists.elim (Q.subLimit _ u isCompact_Icc hu) (fun (x : Real) => fun (h : x ∈ Set.Icc a b ∧ Q.SubLimit u x) => Exists.intro x (q_03_project_right_0_0 _ _ h))
#print axioms q_s5_4_subsequence_1_0_0

-- q_s5_4_cantor_1_0
noncomputable abbrev q_s5_4_cantor_1_0_s0 (t : Nat → Nat → Bool) : Function.Surjective t → (∃ n : Nat, t n = Q.diagonal t) := fun h => h (Q.diagonal t)
#print axioms q_s5_4_cantor_1_0_s0
noncomputable abbrev q_s5_4_cantor_1_0_s1 (t : Nat → Nat → Bool) : ∀ n : Nat, t n = Q.diagonal t → t n n = Q.diagonal t n := fun n h => congrFun h n
#print axioms q_s5_4_cantor_1_0_s1
noncomputable abbrev q_s5_4_cantor_1_0_s2 (t : Nat → Nat → Bool) : ∀ n : Nat, t n n = Q.diagonal t n → False := Q.diagonalDiff t
#print axioms q_s5_4_cantor_1_0_s2
theorem q_s5_4_cantor_1_0_0 (t : Nat → Nat → Bool) : Function.Surjective t → False := fun (h : Function.Surjective t) => Exists.elim ((show Function.Surjective t → (∃ n : Nat, t n = Q.diagonal t) from fun h => h (Q.diagonal t)) h) (fun (x₂ : Nat) => fun (h₂ : t x₂ = Q.diagonal t) => Q.diagonalDiff t x₂ ((show ∀ n : Nat, t n = Q.diagonal t → t n n = Q.diagonal t n from fun n h => congrFun h n) x₂ h₂))
#print axioms q_s5_4_cantor_1_0_0

-- q_s5_4_cantor_2_0
noncomputable abbrev q_s5_4_cantor_2_0_s0 (f : Nat → Real) : Function.Surjective Q.decode := Q.decodeOnto
#print axioms q_s5_4_cantor_2_0_s0
noncomputable abbrev q_s5_4_cantor_2_0_s1 (f : Nat → Real) : Function.Surjective Q.decode → Function.Surjective f → Function.Surjective (Q.decode ∘ f) := Function.Surjective.comp
#print axioms q_s5_4_cantor_2_0_s1
noncomputable abbrev q_s5_4_cantor_2_0_s2 (f : Nat → Real) : Function.Surjective (Q.decode ∘ f) → False := q_s5_4_cantor_1_0_0 (Q.decode ∘ f)
#print axioms q_s5_4_cantor_2_0_s2
theorem q_s5_4_cantor_2_0_0 (f : Nat → Real) : Function.Surjective f → False := fun (h : Function.Surjective f) => q_s5_4_cantor_1_0_0 (Q.decode ∘ f) (Function.Surjective.comp Q.decodeOnto h)
#print axioms q_s5_4_cantor_2_0_0

-- q_s5_5_delta_1_0
noncomputable abbrev q_s5_5_delta_1_0_s0  : Real := 3
#print axioms q_s5_5_delta_1_0_s0
theorem q_s5_5_delta_1_0_trial_s0  : Q.GoodDelta 4 3 → False := Q.tooLarge
#print axioms q_s5_5_delta_1_0_trial_s0
noncomputable abbrev q_s5_5_delta_1_0_s1  : Real := 0
#print axioms q_s5_5_delta_1_0_s1
theorem q_s5_5_delta_1_0_trial_s1  : Q.GoodDelta 4 0 ∧ (0 < (0 : Real) → False) := ⟨Q.deltaBound 4 0 (by norm_num), lt_irrefl _⟩
#print axioms q_s5_5_delta_1_0_trial_s1
noncomputable abbrev q_s5_5_delta_1_0_s2  : Real := 2
#print axioms q_s5_5_delta_1_0_s2
theorem q_s5_5_delta_1_0_trial_s2  : (0 : Real) < 2 ∧ Q.GoodDelta 4 2 := ⟨by norm_num, Q.deltaBound 4 2 (by norm_num)⟩
#print axioms q_s5_5_delta_1_0_trial_s2
theorem q_s5_5_delta_1_0_0  : ∃ d : Real, (0 : Real) < d ∧ Q.GoodDelta 4 d := Exists.intro 2 ((show (0 : Real) < 2 ∧ Q.GoodDelta 4 2 from ⟨by norm_num, Q.deltaBound 4 2 (by norm_num)⟩))
#print axioms q_s5_5_delta_1_0_0

-- q_s5_5_delta_2_0
noncomputable abbrev q_s5_5_delta_2_0_s0 (e : Real) : Real := e / 2
#print axioms q_s5_5_delta_2_0_s0
noncomputable abbrev q_s5_5_delta_2_0_s1 (e : Real) : Real := 2 * e
#print axioms q_s5_5_delta_2_0_s1
noncomputable abbrev q_s5_5_delta_2_0_s2 (e : Real) : 0 < e → 0 < e / 2 := fun h => half_pos h
#print axioms q_s5_5_delta_2_0_s2
noncomputable abbrev q_s5_5_delta_2_0_s3 (e : Real) : 2 * (e / 2) ≤ e := by linarith
#print axioms q_s5_5_delta_2_0_s3
noncomputable abbrev q_s5_5_delta_2_0_s4 (e : Real) : ∀ d : Real, 2 * d ≤ e → Q.GoodDelta e d := Q.deltaBound e
#print axioms q_s5_5_delta_2_0_s4
theorem q_s5_5_delta_2_0_0 (e : Real) : 0 < e → (∃ d : Real, 0 < d ∧ Q.GoodDelta e d) := fun (h : 0 < e) => Exists.intro (e / 2) (And.intro ((show 0 < e → 0 < e / 2 from fun h => half_pos h) h) (Q.deltaBound e (e / 2) ((show 2 * (e / 2) ≤ e from by linarith))))
#print axioms q_s5_5_delta_2_0_0

-- q_s5_5_ivt_common_0
noncomputable abbrev q_s5_5_ivt_common_0_s3 (a b : Real) (f g : Real → Real) (ab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (h : f a ≤ 0 ∧ 0 ≤ f b) (agree : ∀ x : Real, x ∈ Set.Icc a b → f x = g x) : a ≤ b → ContinuousOn f (Set.Icc a b) → f a ≤ 0 → 0 ≤ f b → (∃ c : Real, c ∈ Set.Icc a b ∧ f c = 0) := Q.hit a b f
#print axioms q_s5_5_ivt_common_0_s3
theorem q_s5_5_ivt_common_0_0 (a b : Real) (f g : Real → Real) (ab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (h : f a ≤ 0 ∧ 0 ≤ f b) (agree : ∀ x : Real, x ∈ Set.Icc a b → f x = g x) : ∃ x : Real, x ∈ Set.Icc a b ∧ (f x = 0 ∧ g x = 0) := Exists.elim (And.rec (Q.hit a b f ab hf) h) (fun (x : Real) => fun (h₂ : x ∈ Set.Icc a b ∧ f x = 0) => Exists.intro x (And.intro (q_03_project_1_0_0 _ _ h₂) (And.intro (q_03_project_right_0_0 _ _ h₂) (Eq.rec (motive := fun w _ => w = 0) (q_03_project_right_0_0 _ _ h₂) (agree x (q_03_project_1_0_0 _ _ h₂))))))
#print axioms q_s5_5_ivt_common_0_0

-- q_s5_5_max_1_0
noncomputable abbrev q_s5_5_max_1_0_s2 (S : Set Real) (f : Real → Real) (hf : ContinuousOn f S) (hs : S.Nonempty ∧ IsCompact S) : IsCompact S → S.Nonempty → ContinuousOn f S → (∃ x : Real, x ∈ S ∧ IsMaxOn f S x) := fun c n h => IsCompact.exists_isMaxOn c n h
#print axioms q_s5_5_max_1_0_s2
noncomputable abbrev q_s5_5_max_1_0_s3 (S : Set Real) (f : Real → Real) (hf : ContinuousOn f S) (hs : S.Nonempty ∧ IsCompact S) : IsCompact S → ContinuousOn f S → UniformContinuousOn f S := IsCompact.uniformContinuousOn_of_continuous
#print axioms q_s5_5_max_1_0_s3
theorem q_s5_5_max_1_0_0 (S : Set Real) (f : Real → Real) (hf : ContinuousOn f S) (hs : S.Nonempty ∧ IsCompact S) : ∃ x : Real, x ∈ S ∧ IsMaxOn f S x := (show IsCompact S → S.Nonempty → ContinuousOn f S → (∃ x : Real, x ∈ S ∧ IsMaxOn f S x) from fun c n h => IsCompact.exists_isMaxOn c n h) (q_03_project_right_0_0 _ _ hs) (q_03_project_1_0_0 _ _ hs) hf
#print axioms q_s5_5_max_1_0_0
theorem q_s5_5_max_1_0_1 (S : Set Real) (f : Real → Real) (hf : ContinuousOn f S) (hs : S.Nonempty ∧ IsCompact S) : UniformContinuousOn f S := IsCompact.uniformContinuousOn_of_continuous (q_03_project_right_0_0 _ _ hs) hf
#print axioms q_s5_5_max_1_0_1

-- q_s5_6_slope_1_0
noncomputable abbrev q_s5_6_slope_1_0_s2 (f : Real → Real) (x m n : Real) (h : Q.SlopeLimit f x m) (k : HasDerivAt f n x) : Q.SlopeLimit f x m → HasDerivAt f m x := hasDerivAt_iff_tendsto_slope.mpr
#print axioms q_s5_6_slope_1_0_s2
noncomputable abbrev q_s5_6_slope_1_0_s3 (f : Real → Real) (x m n : Real) (h : Q.SlopeLimit f x m) (k : HasDerivAt f n x) : HasDerivAt f m x → HasDerivAt f n x → m = n := HasDerivAt.unique
#print axioms q_s5_6_slope_1_0_s3
noncomputable abbrev q_s5_6_slope_1_0_s4 (f : Real → Real) (x m n : Real) (h : Q.SlopeLimit f x m) (k : HasDerivAt f n x) : HasDerivAt f m x → ContinuousAt f x := HasDerivAt.continuousAt
#print axioms q_s5_6_slope_1_0_s4
theorem q_s5_6_slope_1_0_0 (f : Real → Real) (x m n : Real) (h : Q.SlopeLimit f x m) (k : HasDerivAt f n x) : m = n := HasDerivAt.unique (hasDerivAt_iff_tendsto_slope.mpr h) k
#print axioms q_s5_6_slope_1_0_0
theorem q_s5_6_slope_1_0_1 (f : Real → Real) (x m n : Real) (h : Q.SlopeLimit f x m) (k : HasDerivAt f n x) : ContinuousAt f x := HasDerivAt.continuousAt (hasDerivAt_iff_tendsto_slope.mpr h)
#print axioms q_s5_6_slope_1_0_1

-- q_s5_6_chain_1_0
noncomputable abbrev q_s5_6_chain_1_0_s4 (f g : Real → Real) (a b c x y : Real) (h : f x = y) (hf : HasDerivAt f a x) (hc : HasDerivAt g c x) (hb : HasDerivAt g b y) : HasDerivAt g b (f x) → HasDerivAt f a x → HasDerivAt (g ∘ f) (b * a) x := HasDerivAt.comp x
#print axioms q_s5_6_chain_1_0_s4
theorem q_s5_6_chain_1_0_0 (f g : Real → Real) (a b c x y : Real) (h : f x = y) (hf : HasDerivAt f a x) (hc : HasDerivAt g c x) (hb : HasDerivAt g b y) : HasDerivAt (g ∘ f) (b * a) x := HasDerivAt.comp x (Eq.rec (motive := fun w _ => HasDerivAt g b w) hb (q_05_symm_1_0_0 _ _ _ h)) hf
#print axioms q_s5_6_chain_1_0_0

-- q_s5_6_rolle_1_0
noncomputable abbrev q_s5_6_rolle_1_0_s3 (a b : Real) (f d : Real → Real) (lt : a < b) (reg : ContinuousOn f (Set.Icc a b) ∧ Q.DerivInside f d a b) (eq : f b = f a) : a < b → ContinuousOn f (Set.Icc a b) → Q.DerivInside f d a b → (∃ c : Real, c ∈ Set.Ioo a b ∧ d c = (f b - f a) / (b - a)) := exists_hasDerivAt_eq_slope f d
#print axioms q_s5_6_rolle_1_0_s3
noncomputable abbrev q_s5_6_rolle_1_0_s4 (a b : Real) (f d : Real → Real) (lt : a < b) (reg : ContinuousOn f (Set.Icc a b) ∧ Q.DerivInside f d a b) (eq : f b = f a) : f b = f a → (f b - f a) / (b - a) = 0 := by intro h; rw [h, sub_self, zero_div]
#print axioms q_s5_6_rolle_1_0_s4
theorem q_s5_6_rolle_1_0_0 (a b : Real) (f d : Real → Real) (lt : a < b) (reg : ContinuousOn f (Set.Icc a b) ∧ Q.DerivInside f d a b) (eq : f b = f a) : ∃ c : Real, c ∈ Set.Ioo a b ∧ d c = 0 := Exists.elim (And.rec (exists_hasDerivAt_eq_slope f d lt) reg) (fun (x : Real) => fun (h : x ∈ Set.Ioo a b ∧ d x = (f b - f a) / (b - a)) => Exists.intro x (And.intro (q_03_project_1_0_0 _ _ h) (q_05_trans_1_0_0 _ _ _ _ (q_03_project_right_0_0 _ _ h) ((show f b = f a → (f b - f a) / (b - a) = 0 from by intro h; rw [h, sub_self, zero_div]) eq))))
#print axioms q_s5_6_rolle_1_0_0

-- q_s5_6_taylor_1_0
noncomputable abbrev q_s5_6_taylor_1_0_s3 (a b : Real) (f : Real → Real) (ne : a ≠ b) (sm : Q.SmoothTwo f a b) (flat : ∀ c : Real, Q.Between a b c → Q.curvature f c = 0) : a ≠ b → Q.SmoothTwo f a b → (∃ c : Real, Q.Between a b c ∧ f b - Q.linearApprox f a b = Q.curvature f c * (b - a) ^ 2 / 2) := Q.remainder f a b
#print axioms q_s5_6_taylor_1_0_s3
noncomputable abbrev q_s5_6_taylor_1_0_s4 (a b : Real) (f : Real → Real) (ne : a ≠ b) (sm : Q.SmoothTwo f a b) (flat : ∀ c : Real, Q.Between a b c → Q.curvature f c = 0) : f b - Q.linearApprox f a b = 0 * (b - a) ^ 2 / 2 → f b = Q.linearApprox f a b := by rw [zero_mul, zero_div]; exact sub_eq_zero.mp
#print axioms q_s5_6_taylor_1_0_s4
theorem q_s5_6_taylor_1_0_0 (a b : Real) (f : Real → Real) (ne : a ≠ b) (sm : Q.SmoothTwo f a b) (flat : ∀ c : Real, Q.Between a b c → Q.curvature f c = 0) : f b = Q.linearApprox f a b := Exists.elim (Q.remainder f a b ne sm) (fun (x : Real) => fun (h : Q.Between a b x ∧ f b - Q.linearApprox f a b = Q.curvature f x * (b - a) ^ 2 / 2) => (show f b - Q.linearApprox f a b = 0 * (b - a) ^ 2 / 2 → f b = Q.linearApprox f a b from by rw [zero_mul, zero_div]; exact sub_eq_zero.mp) (Eq.rec (motive := fun w _ => f b - Q.linearApprox f a b = w * (b - a) ^ 2 / 2) (q_03_project_right_0_0 _ _ h) (flat x (q_03_project_1_0_0 _ _ h))))
#print axioms q_s5_6_taylor_1_0_0

-- q_s5_7_riemann_1_0
noncomputable abbrev q_s5_7_riemann_1_0_s1 (a : Real) (h : Q.Limit Q.lowSum a) : Q.highSum = Q.lowSum + Q.recip := Q.sumGap
#print axioms q_s5_7_riemann_1_0_s1
noncomputable abbrev q_s5_7_riemann_1_0_s2 (a : Real) (h : Q.Limit Q.lowSum a) : Q.Limit Q.recip 0 := Q.tailLimit q_s5_2_threshold_2_0_0
#print axioms q_s5_7_riemann_1_0_s2
noncomputable abbrev q_s5_7_riemann_1_0_s3 (a : Real) (h : Q.Limit Q.lowSum a) : Q.Limit Q.lowSum a → Q.Limit Q.recip 0 → Q.Limit (Q.lowSum + Q.recip) (a + 0) := Q.limitAdd
#print axioms q_s5_7_riemann_1_0_s3
noncomputable abbrev q_s5_7_riemann_1_0_s4 (a : Real) (h : Q.Limit Q.lowSum a) : a + 0 = a := add_zero a
#print axioms q_s5_7_riemann_1_0_s4
theorem q_s5_7_riemann_1_0_0 (a : Real) (h : Q.Limit Q.lowSum a) : Q.Limit Q.highSum a := Eq.rec (motive := fun w _ => Q.Limit w a) (Eq.rec (motive := fun w _ => Q.Limit (Q.lowSum + Q.recip) w) (Q.limitAdd h (Q.tailLimit q_s5_2_threshold_2_0_0)) (add_zero a)) (q_05_symm_1_0_0 _ _ _ Q.sumGap)
#print axioms q_s5_7_riemann_1_0_0

-- q_s5_7_split_1_0
noncomputable abbrev q_s5_7_split_1_0_s3 (a b c u v : Real) (f : Real → Real) (ok : Q.CanIntegrate f a b ∧ Q.CanIntegrate f b c) (h : Q.area f a b = u) (k : Q.area f b c = v) : Q.CanIntegrate f a b → Q.CanIntegrate f b c → Q.area f a b + Q.area f b c = Q.area f a c := intervalIntegral.integral_add_adjacent_intervals
#print axioms q_s5_7_split_1_0_s3
theorem q_s5_7_split_1_0_0 (a b c u v : Real) (f : Real → Real) (ok : Q.CanIntegrate f a b ∧ Q.CanIntegrate f b c) (h : Q.area f a b = u) (k : Q.area f b c = v) : Q.area f a c = u + v := q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => u + w = Q.area f a c) (Eq.rec (motive := fun w _ => w + Q.area f b c = Q.area f a c) (And.rec intervalIntegral.integral_add_adjacent_intervals ok) h) k)
#print axioms q_s5_7_split_1_0_0

-- q_s5_7_fundamental_1_0
noncomputable abbrev q_s5_7_fundamental_1_0_s1 (a b : Real) (f : Real → Real) (hf : Continuous f) : Continuous f → Q.CanIntegrate f a b := fun h => h.intervalIntegrable a b
#print axioms q_s5_7_fundamental_1_0_s1
noncomputable abbrev q_s5_7_fundamental_1_0_s2 (a b : Real) (f : Real → Real) (hf : Continuous f) : Continuous f → Q.MeasurableNear f b := fun h => h.stronglyMeasurableAtFilter _ _
#print axioms q_s5_7_fundamental_1_0_s2
noncomputable abbrev q_s5_7_fundamental_1_0_s3 (a b : Real) (f : Real → Real) (hf : Continuous f) : Continuous f → ContinuousAt f b := Continuous.continuousAt
#print axioms q_s5_7_fundamental_1_0_s3
noncomputable abbrev q_s5_7_fundamental_1_0_s4 (a b : Real) (f : Real → Real) (hf : Continuous f) : Q.CanIntegrate f a b → Q.MeasurableNear f b → ContinuousAt f b → HasDerivAt (Q.prefixArea f a) (f b) b := Q.ftcOne f a b
#print axioms q_s5_7_fundamental_1_0_s4
theorem q_s5_7_fundamental_1_0_0 (a b : Real) (f : Real → Real) (hf : Continuous f) : HasDerivAt (Q.prefixArea f a) (f b) b := Q.ftcOne f a b ((show Continuous f → Q.CanIntegrate f a b from fun h => h.intervalIntegrable a b) hf) ((show Continuous f → Q.MeasurableNear f b from fun h => h.stronglyMeasurableAtFilter _ _) hf) (Continuous.continuousAt hf)
#print axioms q_s5_7_fundamental_1_0_0

-- q_s5_7_fundamental_2_0
noncomputable abbrev q_s5_7_fundamental_2_0_s3 (a b u v : Real) (F g : Real → Real) (deriv : Q.Primitive F g a b) (hg : Continuous g) (ends : F a = u ∧ F b = v) : Continuous g → Q.CanIntegrate g a b := fun h => h.intervalIntegrable a b
#print axioms q_s5_7_fundamental_2_0_s3
noncomputable abbrev q_s5_7_fundamental_2_0_s4 (a b u v : Real) (F g : Real → Real) (deriv : Q.Primitive F g a b) (hg : Continuous g) (ends : F a = u ∧ F b = v) : Q.Primitive F g a b → Q.CanIntegrate g a b → Q.area g a b = F b - F a := Q.ftcTwo F g a b
#print axioms q_s5_7_fundamental_2_0_s4
theorem q_s5_7_fundamental_2_0_0 (a b u v : Real) (F g : Real → Real) (deriv : Q.Primitive F g a b) (hg : Continuous g) (ends : F a = u ∧ F b = v) : Q.area g a b = v - u := Eq.rec (motive := fun w _ => Q.area g a b = v - w) (Eq.rec (motive := fun w _ => Q.area g a b = w - F a) (Q.ftcTwo F g a b deriv ((show Continuous g → Q.CanIntegrate g a b from fun h => h.intervalIntegrable a b) hg)) (q_03_project_right_0_0 _ _ ends)) (q_03_project_1_0_0 _ _ ends)
#print axioms q_s5_7_fundamental_2_0_0

-- q_s5_7_measure_1_0
noncomputable abbrev q_s5_7_measure_1_0_s1 (a b : Real) (hab : a ≤ b) : MeasurableSet (Set.Ioc a b) := measurableSet_Ioc
#print axioms q_s5_7_measure_1_0_s1
noncomputable abbrev q_s5_7_measure_1_0_s2 (a b : Real) (hab : a ≤ b) : MeasurableSet (Set.Ioc a b) → Q.countArea (Set.Ioc a b) = Q.mass (Set.Ioc a b) := Q.indicatorMass _
#print axioms q_s5_7_measure_1_0_s2
noncomputable abbrev q_s5_7_measure_1_0_s3 (a b : Real) (hab : a ≤ b) : Q.mass (Set.Ioc a b) = max (b - a) 0 := Real.volume_real_Ioc
#print axioms q_s5_7_measure_1_0_s3
noncomputable abbrev q_s5_7_measure_1_0_s4 (a b : Real) (hab : a ≤ b) : a ≤ b → max (b - a) 0 = b - a := fun h => max_eq_left (sub_nonneg.mpr h)
#print axioms q_s5_7_measure_1_0_s4
theorem q_s5_7_measure_1_0_0 (a b : Real) (hab : a ≤ b) : Q.countArea (Set.Ioc a b) = b - a := q_05_trans_1_0_0 _ _ _ _ (Q.indicatorMass _ measurableSet_Ioc) (q_05_trans_1_0_0 _ _ _ _ Real.volume_real_Ioc ((show a ≤ b → max (b - a) 0 = b - a from fun h => max_eq_left (sub_nonneg.mpr h)) hab))
#print axioms q_s5_7_measure_1_0_0

-- q_s5_7_improper_1_0
noncomputable abbrev q_s5_7_improper_1_0_s4 (a m : Real) (F g : Real → Real) (hc : ContinuousWithinAt F (Set.Ici a) a) (hd : Q.RayDeriv F g a) (hi : Q.IntegrableTail g a) (hm : Q.AtInfinity F m ∧ m = 0) : ContinuousWithinAt F (Set.Ici a) a → Q.RayDeriv F g a → Q.IntegrableTail g a → Q.AtInfinity F m → Q.tailArea g a = m - F a := Q.tailFTC F g a m
#print axioms q_s5_7_improper_1_0_s4
theorem q_s5_7_improper_1_0_0 (a m : Real) (F g : Real → Real) (hc : ContinuousWithinAt F (Set.Ici a) a) (hd : Q.RayDeriv F g a) (hi : Q.IntegrableTail g a) (hm : Q.AtInfinity F m ∧ m = 0) : Q.tailArea g a = 0 - F a := Eq.rec (motive := fun w _ => Q.tailArea g a = w - F a) (Q.tailFTC F g a m hc hd hi (q_03_project_1_0_0 _ _ hm)) (q_03_project_right_0_0 _ _ hm)
#print axioms q_s5_7_improper_1_0_0

-- q_s5_8_radius_1_0
noncomputable abbrev q_s5_8_radius_1_0_s0  : Real := 1
#print axioms q_s5_8_radius_1_0_s0
theorem q_s5_8_radius_1_0_trial_s0  : Q.InUnit 1 → False := by norm_num [Q.InUnit]
#print axioms q_s5_8_radius_1_0_trial_s0
noncomputable abbrev q_s5_8_radius_1_0_s1  : Real := Q.halfReal
#print axioms q_s5_8_radius_1_0_s1
theorem q_s5_8_radius_1_0_trial_s1  : Q.InUnit Q.halfReal := by norm_num [Q.InUnit,Q.halfReal]
#print axioms q_s5_8_radius_1_0_trial_s1
noncomputable abbrev q_s5_8_radius_1_0_s2  : ∀ x : Real, Q.InUnit x → HasSum (Q.powers x) (Q.geomValue x) := Q.geometricSum
#print axioms q_s5_8_radius_1_0_s2
noncomputable abbrev q_s5_8_radius_1_0_s3  : Q.geomValue Q.halfReal = 2 := by norm_num [Q.geomValue,Q.halfReal]
#print axioms q_s5_8_radius_1_0_s3
noncomputable abbrev q_s5_8_radius_1_0_s4  : Summable (Q.powers 1) → Q.InUnit 1 := Q.geometricRadius 1
#print axioms q_s5_8_radius_1_0_s4
theorem q_s5_8_radius_1_0_0  : ∃ x : Real, HasSum (Q.powers x) 2 := Exists.intro Q.halfReal (Eq.rec (motive := fun w _ => HasSum (Q.powers Q.halfReal) w) (Q.geometricSum Q.halfReal ((show Q.InUnit Q.halfReal from by norm_num [Q.InUnit,Q.halfReal]))) ((show Q.geomValue Q.halfReal = 2 from by norm_num [Q.geomValue,Q.halfReal])))
#print axioms q_s5_8_radius_1_0_0
theorem q_s5_8_radius_1_0_1  : Summable (Q.powers 1) → False := fun (h : Summable (Q.powers 1)) => (show Q.InUnit 1 → False from by norm_num [Q.InUnit]) (Q.geometricRadius 1 h)
#print axioms q_s5_8_radius_1_0_1

-- q_s5_8_integrate_sum_0
noncomputable abbrev q_s5_8_integrate_sum_0_s1 (x s : Real) (hs : Summable (Q.powers x)) (value : HasSum (Q.integratedPower x) s) : Summable (Q.powers x) → Q.InUnit x := Q.geometricRadius x
#print axioms q_s5_8_integrate_sum_0_s1
noncomputable abbrev q_s5_8_integrate_sum_0_s2 (x s : Real) (hs : Summable (Q.powers x)) (value : HasSum (Q.integratedPower x) s) : Q.integratedPower x = Q.logTerms x := Q.integratePower x
#print axioms q_s5_8_integrate_sum_0_s2
noncomputable abbrev q_s5_8_integrate_sum_0_s3 (x s : Real) (hs : Summable (Q.powers x)) (value : HasSum (Q.integratedPower x) s) : Q.InUnit x → HasSum (Q.logTerms x) (Q.negLog x) := Q.logExpansion x
#print axioms q_s5_8_integrate_sum_0_s3
noncomputable abbrev q_s5_8_integrate_sum_0_s5 (x s : Real) (hs : Summable (Q.powers x)) (value : HasSum (Q.integratedPower x) s) : HasSum (Q.integratedPower x) s → HasSum (Q.integratedPower x) (Q.negLog x) → s = Q.negLog x := HasSum.unique
#print axioms q_s5_8_integrate_sum_0_s5
theorem q_s5_8_integrate_sum_0_0 (x s : Real) (hs : Summable (Q.powers x)) (value : HasSum (Q.integratedPower x) s) : s = Q.negLog x := HasSum.unique value (Eq.rec (motive := fun w _ => HasSum w (Q.negLog x)) (Q.logExpansion x (Q.geometricRadius x hs)) (q_05_symm_1_0_0 _ _ _ (Q.integratePower x)))
#print axioms q_s5_8_integrate_sum_0_0

-- q_s5_8_differentiate_1_0
noncomputable abbrev q_s5_8_differentiate_1_0_s3 (g d : Nat → Real → Real) (a x : Real) (hd : Q.TermDerivs g d) (ha : Q.SumsAt g a) (hu : ∃ u : Nat → Real, Q.Majorant d u ∧ Summable u) : ∀ u : Nat → Real, Summable u → Q.TermDerivs g d → Q.Majorant d u → Q.SumsAt g a → HasDerivAt (Q.functionSum g) (Q.functionSum d x) x := fun u => Q.seriesDeriv g d u a x
#print axioms q_s5_8_differentiate_1_0_s3
theorem q_s5_8_differentiate_1_0_0 (g d : Nat → Real → Real) (a x : Real) (hd : Q.TermDerivs g d) (ha : Q.SumsAt g a) (hu : ∃ u : Nat → Real, Q.Majorant d u ∧ Summable u) : HasDerivAt (Q.functionSum g) (Q.functionSum d x) x := Exists.elim hu (fun (x₂ : Nat → Real) => fun (h : Q.Majorant d x₂ ∧ Summable x₂) => (show ∀ u : Nat → Real, Summable u → Q.TermDerivs g d → Q.Majorant d u → Q.SumsAt g a → HasDerivAt (Q.functionSum g) (Q.functionSum d x) x from fun u => Q.seriesDeriv g d u a x) x₂ (q_03_project_right_0_0 _ _ h) hd (q_03_project_1_0_0 _ _ h) ha)
#print axioms q_s5_8_differentiate_1_0_0

-- q_s5_8_parity_1_0
noncomputable abbrev q_s5_8_parity_1_0_s1 (x m : Real) (h : HasSum (Q.expTerms x) m) : HasSum (Q.expTerms x) (Real.exp x) := Q.expExpansion x
#print axioms q_s5_8_parity_1_0_s1
noncomputable abbrev q_s5_8_parity_1_0_s2 (x m : Real) (h : HasSum (Q.expTerms x) m) : HasSum (Q.expTerms x) (Real.exp x) → HasSum (Q.expTerms x) m → Real.exp x = m := fun a b => a.unique b
#print axioms q_s5_8_parity_1_0_s2
theorem q_s5_8_parity_1_0_0 (x m : Real) (h : HasSum (Q.expTerms x) m) : m = Real.exp x := q_05_symm_1_0_0 _ _ _ ((show HasSum (Q.expTerms x) (Real.exp x) → HasSum (Q.expTerms x) m → Real.exp x = m from fun a b => a.unique b) (Q.expExpansion x) h)
#print axioms q_s5_8_parity_1_0_0

-- q_s5_8_parity_2_0
noncomputable abbrev q_s5_8_parity_2_0_s0 (x : Real) (h : Real.cos x = 0) : ∀ y : Real, Q.seriesValue (Q.sineTerms y) = Real.sin y := fun y => (Real.hasSum_sin y).tsum_eq
#print axioms q_s5_8_parity_2_0_s0
noncomputable abbrev q_s5_8_parity_2_0_s1 (x : Real) (h : Real.cos x = 0) : ∀ y : Real, Q.seriesValue (Q.cosineTerms y) = Real.cos y := fun y => (Real.hasSum_cos y).tsum_eq
#print axioms q_s5_8_parity_2_0_s1
noncomputable abbrev q_s5_8_parity_2_0_s2 (x : Real) (h : Real.cos x = 0) : Real.sin (Q.neg x) = Q.neg (Real.sin x) := Real.sin_neg x
#print axioms q_s5_8_parity_2_0_s2
noncomputable abbrev q_s5_8_parity_2_0_s3 (x : Real) (h : Real.cos x = 0) : Real.cos (Q.neg x) = Real.cos x := Real.cos_neg x
#print axioms q_s5_8_parity_2_0_s3
noncomputable abbrev q_s5_8_parity_2_0_s5 (x : Real) (h : Real.cos x = 0) : Real := x
#print axioms q_s5_8_parity_2_0_s5
noncomputable abbrev q_s5_8_parity_2_0_s6 (x : Real) (h : Real.cos x = 0) : Real := Q.neg x
#print axioms q_s5_8_parity_2_0_s6
theorem q_s5_8_parity_2_0_0 (x : Real) (h : Real.cos x = 0) : Q.seriesValue (Q.cosineTerms (Q.neg x)) = 0 := q_05_trans_1_0_0 _ _ _ _ ((show ∀ y : Real, Q.seriesValue (Q.cosineTerms y) = Real.cos y from fun y => (Real.hasSum_cos y).tsum_eq) (Q.neg x)) (q_05_trans_1_0_0 _ _ _ _ (Real.cos_neg x) h)
#print axioms q_s5_8_parity_2_0_0
theorem q_s5_8_parity_2_0_1 (x : Real) (h : Real.cos x = 0) : Q.seriesValue (Q.sineTerms (Q.neg x)) = Q.neg (Q.seriesValue (Q.sineTerms x)) := Eq.rec (motive := fun w _ => Q.seriesValue (Q.sineTerms (Q.neg x)) = Q.neg w) (q_05_trans_1_0_0 _ _ _ _ ((show ∀ y : Real, Q.seriesValue (Q.sineTerms y) = Real.sin y from fun y => (Real.hasSum_sin y).tsum_eq) (Q.neg x)) (Real.sin_neg x)) (q_05_symm_1_0_0 _ _ _ ((show ∀ y : Real, Q.seriesValue (Q.sineTerms y) = Real.sin y from fun y => (Real.hasSum_sin y).tsum_eq) x))
#print axioms q_s5_8_parity_2_0_1

-- q_s6_1_axes_1_0
noncomputable abbrev q_s6_1_axes_1_0_s0  : Complex := Q.minusI
#print axioms q_s6_1_axes_1_0_s0
theorem q_s6_1_axes_1_0_trial_s0  : Q.minusI * Q.minusI = Q.minusOne ∧ (0 < Complex.im Q.minusI → False) := Q.negIRoot
#print axioms q_s6_1_axes_1_0_trial_s0
noncomputable abbrev q_s6_1_axes_1_0_s1  : Complex := Complex.I
#print axioms q_s6_1_axes_1_0_s1
theorem q_s6_1_axes_1_0_trial_s1  : Complex.I * Complex.I = Q.minusOne ∧ 0 < Complex.im Complex.I := Q.iRoot
#print axioms q_s6_1_axes_1_0_trial_s1
theorem q_s6_1_axes_1_0_0  : ∃ w : Complex, w * w = Q.minusOne ∧ 0 < Complex.im w := Exists.intro Complex.I ((show Complex.I * Complex.I = Q.minusOne ∧ 0 < Complex.im Complex.I from Q.iRoot))
#print axioms q_s6_1_axes_1_0_0

-- q_s6_1_axes_2_0
noncomputable abbrev q_s6_1_axes_2_0_s1 (z : Complex) (h : Complex.re z = 0 ∧ Complex.im z = 1) : Complex.re Complex.I = 0 := Complex.I_re
#print axioms q_s6_1_axes_2_0_s1
noncomputable abbrev q_s6_1_axes_2_0_s2 (z : Complex) (h : Complex.re z = 0 ∧ Complex.im z = 1) : Complex.im Complex.I = 1 := Complex.I_im
#print axioms q_s6_1_axes_2_0_s2
noncomputable abbrev q_s6_1_axes_2_0_s3 (z : Complex) (h : Complex.re z = 0 ∧ Complex.im z = 1) : Complex.re z = Complex.re Complex.I → Complex.im z = Complex.im Complex.I → z = Complex.I := Complex.ext
#print axioms q_s6_1_axes_2_0_s3
theorem q_s6_1_axes_2_0_0 (z : Complex) (h : Complex.re z = 0 ∧ Complex.im z = 1) : z = Complex.I := Complex.ext (q_05_trans_1_0_0 _ _ _ _ (q_03_project_1_0_0 _ _ h) (q_05_symm_1_0_0 _ _ _ Complex.I_re)) (q_05_trans_1_0_0 _ _ _ _ (q_03_project_right_0_0 _ _ h) (q_05_symm_1_0_0 _ _ _ Complex.I_im))
#print axioms q_s6_1_axes_2_0_0

-- q_s6_1_norm_reflect_0
noncomputable abbrev q_s6_1_norm_reflect_0_s1 (z w : Complex) (h : w = Q.conjugate z) : z * Q.conjugate z = Q.liftReal (Complex.normSq z) := Complex.mul_conj z
#print axioms q_s6_1_norm_reflect_0_s1
noncomputable abbrev q_s6_1_norm_reflect_0_s2 (z w : Complex) (h : w = Q.conjugate z) : Complex.normSq z = Q.modulus z ^ 2 := Complex.normSq_eq_norm_sq z
#print axioms q_s6_1_norm_reflect_0_s2
noncomputable abbrev q_s6_1_norm_reflect_0_s3 (z w : Complex) (h : w = Q.conjugate z) : Q.conjugate (Q.conjugate z) = z := by simp [Q.conjugate]
#print axioms q_s6_1_norm_reflect_0_s3
theorem q_s6_1_norm_reflect_0_0 (z w : Complex) (h : w = Q.conjugate z) : Q.conjugate w = z := Eq.rec (motive := fun w1 _ => Q.conjugate w1 = z) ((show Q.conjugate (Q.conjugate z) = z from by simp [Q.conjugate])) (q_05_symm_1_0_0 _ _ _ h)
#print axioms q_s6_1_norm_reflect_0_0
theorem q_s6_1_norm_reflect_0_1 (z w : Complex) (h : w = Q.conjugate z) : z * w = Q.liftReal (Q.modulus z ^ 2) := Eq.rec (motive := fun w1 _ => z * w = Q.liftReal w1) (Eq.rec (motive := fun w1 _ => z * w1 = Q.liftReal (Complex.normSq z)) (Complex.mul_conj z) (q_05_symm_1_0_0 _ _ _ h)) (Complex.normSq_eq_norm_sq z)
#print axioms q_s6_1_norm_reflect_0_1

-- q_s6_1_polar_1_0
noncomputable abbrev q_s6_1_polar_1_0_s2 (u v : Complex) (hr : Q.modulus u = Q.modulus v) (ha : Complex.arg u = Complex.arg v) : ∀ w : Complex, Q.polar (Q.modulus w) (Complex.arg w) = w := Complex.norm_mul_exp_arg_mul_I
#print axioms q_s6_1_polar_1_0_s2
noncomputable abbrev q_s6_1_polar_1_0_s3 (u v : Complex) (hr : Q.modulus u = Q.modulus v) (ha : Complex.arg u = Complex.arg v) : Complex := u
#print axioms q_s6_1_polar_1_0_s3
noncomputable abbrev q_s6_1_polar_1_0_s4 (u v : Complex) (hr : Q.modulus u = Q.modulus v) (ha : Complex.arg u = Complex.arg v) : Complex := v
#print axioms q_s6_1_polar_1_0_s4
theorem q_s6_1_polar_1_0_0 (u v : Complex) (hr : Q.modulus u = Q.modulus v) (ha : Complex.arg u = Complex.arg v) : u = v := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => u = Q.polar (Q.modulus v) w) (Eq.rec (motive := fun w _ => u = Q.polar w (Complex.arg u)) (q_05_symm_1_0_0 _ _ _ (Complex.norm_mul_exp_arg_mul_I u)) hr) ha) (Complex.norm_mul_exp_arg_mul_I v)
#print axioms q_s6_1_polar_1_0_0

-- q_s6_2_euler_1_0
noncomputable abbrev q_s6_2_euler_1_0_s0  : ∀ w : Complex, Complex.exp (w * Complex.I) = Complex.cos w + Complex.sin w * Complex.I := Complex.exp_mul_I
#print axioms q_s6_2_euler_1_0_s0
noncomputable abbrev q_s6_2_euler_1_0_s1  : Complex := Q.cpi
#print axioms q_s6_2_euler_1_0_s1
noncomputable abbrev q_s6_2_euler_1_0_s2  : Complex.sin Q.cpi = 0 := Complex.sin_pi
#print axioms q_s6_2_euler_1_0_s2
noncomputable abbrev q_s6_2_euler_1_0_s3  : Complex.cos Q.cpi = Q.minusOne := Complex.cos_pi
#print axioms q_s6_2_euler_1_0_s3
noncomputable abbrev q_s6_2_euler_1_0_s4  : Q.minusOne + 0 * Complex.I = Q.minusOne := Q.eulerFinish
#print axioms q_s6_2_euler_1_0_s4
theorem q_s6_2_euler_1_0_0  : Complex.exp (Q.cpi * Complex.I) = Q.minusOne := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Complex.exp (Q.cpi * Complex.I) = w + 0 * Complex.I) (Eq.rec (motive := fun w _ => Complex.exp (Q.cpi * Complex.I) = Complex.cos Q.cpi + w * Complex.I) (Complex.exp_mul_I Q.cpi) Complex.sin_pi) Complex.cos_pi) Q.eulerFinish
#print axioms q_s6_2_euler_1_0_0

-- q_s6_2_euler_2_0
noncomputable abbrev q_s6_2_euler_2_0_s0  : Q.fullTurn = Q.cpi * Complex.I + Q.cpi * Complex.I := by unfold Q.fullTurn; ring
#print axioms q_s6_2_euler_2_0_s0
noncomputable abbrev q_s6_2_euler_2_0_s1  : Complex.exp (Q.cpi * Complex.I + Q.cpi * Complex.I) = Complex.exp (Q.cpi * Complex.I) * Complex.exp (Q.cpi * Complex.I) := Complex.exp_add _ _
#print axioms q_s6_2_euler_2_0_s1
noncomputable abbrev q_s6_2_euler_2_0_s2  : Complex.exp (Q.cpi * Complex.I) = Q.minusOne := q_s6_2_euler_1_0_0
#print axioms q_s6_2_euler_2_0_s2
noncomputable abbrev q_s6_2_euler_2_0_s3  : Q.minusOne * Q.minusOne = 1 := by simp [Q.minusOne]
#print axioms q_s6_2_euler_2_0_s3
theorem q_s6_2_euler_2_0_0  : Complex.exp Q.fullTurn = 1 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Complex.exp w = Q.minusOne * Q.minusOne) (Eq.rec (motive := fun w _ => Complex.exp (Q.cpi * Complex.I + Q.cpi * Complex.I) = w * w) (Complex.exp_add _ _) q_s6_2_euler_1_0_0) (q_05_symm_1_0_0 _ _ _ ((show Q.fullTurn = Q.cpi * Complex.I + Q.cpi * Complex.I from by unfold Q.fullTurn; ring)))) ((show Q.minusOne * Q.minusOne = 1 from by simp [Q.minusOne]))
#print axioms q_s6_2_euler_2_0_0

-- q_s6_2_log_1_0
noncomputable abbrev q_s6_2_log_1_0_s0  : Complex := Q.fullTurn
#print axioms q_s6_2_log_1_0_s0
noncomputable abbrev q_s6_2_log_1_0_s1  : Complex := 0
#print axioms q_s6_2_log_1_0_s1
noncomputable abbrev q_s6_2_log_1_0_s2  : Complex.exp Q.fullTurn = 1 := q_s6_2_euler_2_0_0
#print axioms q_s6_2_log_1_0_s2
noncomputable abbrev q_s6_2_log_1_0_s3  : Complex.log 1 = 0 := Complex.log_one
#print axioms q_s6_2_log_1_0_s3
noncomputable abbrev q_s6_2_log_1_0_s4  : Q.fullTurn = 0 → False := Q.turnNonzero
#print axioms q_s6_2_log_1_0_s4
theorem q_s6_2_log_1_0_0  : (∀ z : Complex, Complex.log (Complex.exp z) = z) → False := fun (h : ∀ z : Complex, Complex.log (Complex.exp z) = z) => Q.turnNonzero (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => w = Q.fullTurn) (Eq.rec (motive := fun w _ => Complex.log w = Q.fullTurn) (h Q.fullTurn) q_s6_2_euler_2_0_0) Complex.log_one))
#print axioms q_s6_2_log_1_0_0

-- q_s6_2_log_2_0
noncomputable abbrev q_s6_2_log_2_0_s0  : Complex := Q.lowerCut
#print axioms q_s6_2_log_2_0_s0
theorem q_s6_2_log_2_0_trial_s0  : Q.Edge Q.lowerCut ∧ (Q.Principal Q.lowerCut → False) := ⟨by simp [Q.Edge,Q.lowerCut,Q.cpi,Real.pi_pos.le], Q.lowerExcluded⟩
#print axioms q_s6_2_log_2_0_trial_s0
noncomputable abbrev q_s6_2_log_2_0_s1  : Complex := Q.cpi * Complex.I
#print axioms q_s6_2_log_2_0_s1
theorem q_s6_2_log_2_0_trial_s1  : Q.Edge (Q.cpi * Complex.I) ∧ Q.Principal (Q.cpi * Complex.I) := ⟨by simp [Q.Edge,Q.cpi,Real.pi_pos.le], Q.upperPrincipal⟩
#print axioms q_s6_2_log_2_0_trial_s1
noncomputable abbrev q_s6_2_log_2_0_s2  : ∀ z : Complex, Q.Principal z → Complex.log (Complex.exp z) = z := Q.logExpInStrip
#print axioms q_s6_2_log_2_0_s2
theorem q_s6_2_log_2_0_0  : ∃ z : Complex, Q.Edge z ∧ Complex.log (Complex.exp z) = z := Exists.intro (Q.cpi * Complex.I) (And.intro (q_03_project_1_0_0 _ _ ((show Q.Edge (Q.cpi * Complex.I) ∧ Q.Principal (Q.cpi * Complex.I) from ⟨by simp [Q.Edge,Q.cpi,Real.pi_pos.le], Q.upperPrincipal⟩))) (Q.logExpInStrip (Q.cpi * Complex.I) (q_03_project_right_0_0 _ _ ((show Q.Edge (Q.cpi * Complex.I) ∧ Q.Principal (Q.cpi * Complex.I) from ⟨by simp [Q.Edge,Q.cpi,Real.pi_pos.le], Q.upperPrincipal⟩)))))
#print axioms q_s6_2_log_2_0_0

-- q_s6_3_cr_1_0
noncomputable abbrev q_s6_3_cr_1_0_s0 (z : Complex) : DifferentiableAt Complex Q.conjugate z → Q.along Q.conjugate z Complex.I = Complex.I * Q.along Q.conjugate z 1 := fun h => ((Q.cauchyRiemann Q.conjugate z).mp h).2
#print axioms q_s6_3_cr_1_0_s0
noncomputable abbrev q_s6_3_cr_1_0_s1 (z : Complex) : ∀ u : Complex, Q.along Q.conjugate z u = Q.conjugate u := Q.conjDerivative z
#print axioms q_s6_3_cr_1_0_s1
noncomputable abbrev q_s6_3_cr_1_0_s2 (z : Complex) : Complex := Complex.I
#print axioms q_s6_3_cr_1_0_s2
noncomputable abbrev q_s6_3_cr_1_0_s3 (z : Complex) : Complex := 1
#print axioms q_s6_3_cr_1_0_s3
noncomputable abbrev q_s6_3_cr_1_0_s4 (z : Complex) : Q.conjugate Complex.I = Complex.I * Q.conjugate 1 → False := Q.conjObstruction
#print axioms q_s6_3_cr_1_0_s4
noncomputable abbrev q_s6_3_cr_1_0_s5 (z : Complex) : DifferentiableAt Real Q.conjugate z := Complex.conjCLE.differentiableAt
#print axioms q_s6_3_cr_1_0_s5
theorem q_s6_3_cr_1_0_0 (z : Complex) : DifferentiableAt Complex Q.conjugate z → False := fun (h : DifferentiableAt Complex Q.conjugate z) => Q.conjObstruction (Eq.rec (motive := fun w _ => Q.conjugate Complex.I = Complex.I * w) (Eq.rec (motive := fun w _ => w = Complex.I * Q.along Q.conjugate z 1) ((show DifferentiableAt Complex Q.conjugate z → Q.along Q.conjugate z Complex.I = Complex.I * Q.along Q.conjugate z 1 from fun h => ((Q.cauchyRiemann Q.conjugate z).mp h).2) h) (Q.conjDerivative z Complex.I)) (Q.conjDerivative z 1))
#print axioms q_s6_3_cr_1_0_0

-- q_s6_3_isolated_1_0
noncomputable abbrev q_s6_3_isolated_1_0_s0  : DifferentiableAt Real Q.squareLength 0 := Q.squareLinear 0
#print axioms q_s6_3_isolated_1_0_s0
noncomputable abbrev q_s6_3_isolated_1_0_s1  : Q.CR Q.squareLength 0 := (Q.squareCR 0).mpr rfl
#print axioms q_s6_3_isolated_1_0_s1
noncomputable abbrev q_s6_3_isolated_1_0_s2  : DifferentiableAt Real Q.squareLength 0 ∧ Q.CR Q.squareLength 0 → DifferentiableAt Complex Q.squareLength 0 := (Q.cauchyRiemann Q.squareLength 0).mpr
#print axioms q_s6_3_isolated_1_0_s2
theorem q_s6_3_isolated_1_0_0  : DifferentiableAt Complex Q.squareLength 0 := (Q.cauchyRiemann Q.squareLength 0).mpr (And.intro (Q.squareLinear 0) ((Q.squareCR 0).mpr rfl))
#print axioms q_s6_3_isolated_1_0_0

-- q_s6_3_isolated_2_0
noncomputable abbrev q_s6_3_isolated_2_0_s1 (S : Set Complex) (hs : IsOpen S ∧ (0 : Complex) ∈ S) : IsOpen S → (0 : Complex) ∈ S → ∃ w : Complex, w ∈ S ∧ (w = 0 → False) := Q.anotherPoint S
#print axioms q_s6_3_isolated_2_0_s1
noncomputable abbrev q_s6_3_isolated_2_0_s2 (S : Set Complex) (hs : IsOpen S ∧ (0 : Complex) ∈ S) : IsOpen S → DifferentiableOn Complex Q.squareLength S → ∀ w : Complex, w ∈ S → DifferentiableAt Complex Q.squareLength w := Q.onOpen S Q.squareLength
#print axioms q_s6_3_isolated_2_0_s2
noncomputable abbrev q_s6_3_isolated_2_0_s3 (S : Set Complex) (hs : IsOpen S ∧ (0 : Complex) ∈ S) : ∀ w : Complex, DifferentiableAt Complex Q.squareLength w → w = 0 := fun w hw => (Q.squareCR w).mp ((Q.cauchyRiemann Q.squareLength w).mp hw).2
#print axioms q_s6_3_isolated_2_0_s3
noncomputable abbrev q_s6_3_isolated_2_0_s4 (S : Set Complex) (hs : IsOpen S ∧ (0 : Complex) ∈ S) : DifferentiableAt Complex Q.squareLength 0 := q_s6_3_isolated_1_0_0
#print axioms q_s6_3_isolated_2_0_s4
theorem q_s6_3_isolated_2_0_0 (S : Set Complex) (hs : IsOpen S ∧ (0 : Complex) ∈ S) : DifferentiableOn Complex Q.squareLength S → False := fun (h : DifferentiableOn Complex Q.squareLength S) => Exists.elim (Q.anotherPoint S (q_03_project_1_0_0 _ _ hs) (q_03_project_right_0_0 _ _ hs)) (fun (x₂ : Complex) => fun (h₂ : x₂ ∈ S ∧ (x₂ = 0 → False)) => q_03_project_right_0_0 _ _ h₂ ((show ∀ w : Complex, DifferentiableAt Complex Q.squareLength w → w = 0 from fun w hw => (Q.squareCR w).mp ((Q.cauchyRiemann Q.squareLength w).mp hw).2) x₂ (Q.onOpen S Q.squareLength (q_03_project_1_0_0 _ _ hs) h x₂ (q_03_project_1_0_0 _ _ h₂))))
#print axioms q_s6_3_isolated_2_0_0

-- q_s6_3_analytic_1_0
noncomputable abbrev q_s6_3_analytic_1_0_s1 (f : Complex → Complex) (c : Complex) (hs : ∃ S : Set Complex, IsOpen S ∧ (c ∈ S ∧ DifferentiableOn Complex f S)) (hc : DifferentiableAt Complex f c) : ∀ S : Set Complex, IsOpen S → DifferentiableOn Complex f S → c ∈ S → AnalyticAt Complex f c := fun s => Q.openAnalytic s f c
#print axioms q_s6_3_analytic_1_0_s1
theorem q_s6_3_analytic_1_0_0 (f : Complex → Complex) (c : Complex) (hs : ∃ S : Set Complex, IsOpen S ∧ (c ∈ S ∧ DifferentiableOn Complex f S)) (hc : DifferentiableAt Complex f c) : AnalyticAt Complex f c := Exists.elim hs (fun (x : Set Complex) => fun (h : IsOpen x ∧ c ∈ x ∧ DifferentiableOn Complex f x) => (show ∀ S : Set Complex, IsOpen S → DifferentiableOn Complex f S → c ∈ S → AnalyticAt Complex f c from fun s => Q.openAnalytic s f c) x (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ (q_03_project_right_0_0 _ _ h)) (q_03_project_1_0_0 _ _ (q_03_project_right_0_0 _ _ h)))
#print axioms q_s6_3_analytic_1_0_0

-- q_s6_4_path_1_0
noncomputable abbrev q_s6_4_path_1_0_s0 (c : Complex) (r t : Real) : circleMap c r (t + Q.roundTrip) = c + Q.liftReal r * (Complex.exp (Q.liftReal t * Complex.I) * Complex.exp Q.fullTurn) := by simp [circleMap,Q.roundTrip,Q.fullTurn,Q.liftReal,Q.cpi,add_mul,Complex.exp_add]
#print axioms q_s6_4_path_1_0_s0
noncomputable abbrev q_s6_4_path_1_0_s1 (c : Complex) (r t : Real) : Complex.exp Q.fullTurn = 1 := q_s6_2_euler_2_0_0
#print axioms q_s6_4_path_1_0_s1
noncomputable abbrev q_s6_4_path_1_0_s2 (c : Complex) (r t : Real) : Complex.exp (Q.liftReal t * Complex.I) * 1 = Complex.exp (Q.liftReal t * Complex.I) := mul_one _
#print axioms q_s6_4_path_1_0_s2
noncomputable abbrev q_s6_4_path_1_0_s3 (c : Complex) (r t : Real) : circleMap c r t = c + Q.liftReal r * Complex.exp (Q.liftReal t * Complex.I) := rfl
#print axioms q_s6_4_path_1_0_s3
theorem q_s6_4_path_1_0_0 (c : Complex) (r t : Real) : circleMap c r (t + Q.roundTrip) = circleMap c r t := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => circleMap c r (t + Q.roundTrip) = c + Q.liftReal r * w) (Eq.rec (motive := fun w _ => circleMap c r (t + Q.roundTrip) = c + Q.liftReal r * (Complex.exp (Q.liftReal t * Complex.I) * w)) ((show circleMap c r (t + Q.roundTrip) = c + Q.liftReal r * (Complex.exp (Q.liftReal t * Complex.I) * Complex.exp Q.fullTurn) from by simp [circleMap,Q.roundTrip,Q.fullTurn,Q.liftReal,Q.cpi,add_mul,Complex.exp_add])) q_s6_2_euler_2_0_0) (mul_one _)) (q_05_symm_1_0_0 _ _ _ rfl)
#print axioms q_s6_4_path_1_0_0

-- q_s6_4_path_2_0
noncomputable abbrev q_s6_4_path_2_0_s2 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) ≤ r) (hb : Q.BoundaryEq f g c r) : (0 : Real) ≤ r → Q.BoundaryEq f g c r → Q.travel f c r = Q.travel g c r := Q.travelEq f g c r
#print axioms q_s6_4_path_2_0_s2
noncomputable abbrev q_s6_4_path_2_0_s3 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) ≤ r) (hb : Q.BoundaryEq f g c r) : ∀ u : Complex → Complex, Q.contour u c r = Q.totalTravel (Q.travel u c r) := fun _ => rfl
#print axioms q_s6_4_path_2_0_s3
noncomputable abbrev q_s6_4_path_2_0_s4 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) ≤ r) (hb : Q.BoundaryEq f g c r) : Complex → Complex := f
#print axioms q_s6_4_path_2_0_s4
noncomputable abbrev q_s6_4_path_2_0_s5 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) ≤ r) (hb : Q.BoundaryEq f g c r) : Complex → Complex := g
#print axioms q_s6_4_path_2_0_s5
theorem q_s6_4_path_2_0_0 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) ≤ r) (hb : Q.BoundaryEq f g c r) : Q.contour f c r = Q.contour g c r := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.contour f c r = Q.totalTravel w) ((show ∀ u : Complex → Complex, Q.contour u c r = Q.totalTravel (Q.travel u c r) from fun _ => rfl) f) (Q.travelEq f g c r hr hb)) (q_05_symm_1_0_0 _ _ _ ((show ∀ u : Complex → Complex, Q.contour u c r = Q.totalTravel (Q.travel u c r) from fun _ => rfl) g))
#print axioms q_s6_4_path_2_0_0

-- q_s6_4_hole_1_0
noncomputable abbrev q_s6_4_hole_1_0_s1 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Q.Inside c w r → (0 : Real) ≤ r := fun h => (Metric.pos_of_mem_ball h).le
#print axioms q_s6_4_hole_1_0_s1
noncomputable abbrev q_s6_4_hole_1_0_s2 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : (0 : Real) ≤ r → Q.OnDisk (Q.kernel w) c r → Q.contour (Q.kernel w) c r = 0 := Q.circleZero c r _
#print axioms q_s6_4_hole_1_0_s2
noncomputable abbrev q_s6_4_hole_1_0_s3 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Q.Inside c w r → Q.contour (Q.kernel w) c r = Q.fullTurn := Q.circleResidue c w r
#print axioms q_s6_4_hole_1_0_s3
noncomputable abbrev q_s6_4_hole_1_0_s4 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Q.fullTurn = 0 → False := Q.turnNonzero
#print axioms q_s6_4_hole_1_0_s4
theorem q_s6_4_hole_1_0_0 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Q.OnDisk (Q.kernel w) c r → False := fun (h : Q.OnDisk (Q.kernel w) c r) => Q.turnNonzero (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Q.circleResidue c w r hw)) (Q.circleZero c r _ ((show Q.Inside c w r → (0 : Real) ≤ r from fun h => (Metric.pos_of_mem_ball h).le) hw) h))
#print axioms q_s6_4_hole_1_0_0

-- q_s6_4_recover_1_0
noncomputable abbrev q_s6_4_recover_1_0_s3 (c w : Complex) (r : Real) (f g : Complex → Complex) (hd : Q.OnDisk f c r ∧ Q.OnDisk g c r) (hw : Q.Inside c w r) (hb : Q.BoundaryEq f g c r) : ∀ u : Complex → Complex, Q.OnDisk u c r → Q.Inside c w r → Q.contour (Q.weighted u w) c r = Q.fullTurn * u w := Q.circleValue c w r
#print axioms q_s6_4_recover_1_0_s3
noncomputable abbrev q_s6_4_recover_1_0_s4 (c w : Complex) (r : Real) (f g : Complex → Complex) (hd : Q.OnDisk f c r ∧ Q.OnDisk g c r) (hw : Q.Inside c w r) (hb : Q.BoundaryEq f g c r) : Q.Inside c w r → Q.BoundaryEq f g c r → Q.contour (Q.weighted f w) c r = Q.contour (Q.weighted g w) c r := Q.weightedEq c w r f g
#print axioms q_s6_4_recover_1_0_s4
noncomputable abbrev q_s6_4_recover_1_0_s5 (c w : Complex) (r : Real) (f g : Complex → Complex) (hd : Q.OnDisk f c r ∧ Q.OnDisk g c r) (hw : Q.Inside c w r) (hb : Q.BoundaryEq f g c r) : Q.fullTurn * f w = Q.fullTurn * g w → f w = g w := mul_left_cancel₀ Q.turnNonzero
#print axioms q_s6_4_recover_1_0_s5
noncomputable abbrev q_s6_4_recover_1_0_s6 (c w : Complex) (r : Real) (f g : Complex → Complex) (hd : Q.OnDisk f c r ∧ Q.OnDisk g c r) (hw : Q.Inside c w r) (hb : Q.BoundaryEq f g c r) : Complex → Complex := f
#print axioms q_s6_4_recover_1_0_s6
noncomputable abbrev q_s6_4_recover_1_0_s7 (c w : Complex) (r : Real) (f g : Complex → Complex) (hd : Q.OnDisk f c r ∧ Q.OnDisk g c r) (hw : Q.Inside c w r) (hb : Q.BoundaryEq f g c r) : Complex → Complex := g
#print axioms q_s6_4_recover_1_0_s7
theorem q_s6_4_recover_1_0_0 (c w : Complex) (r : Real) (f g : Complex → Complex) (hd : Q.OnDisk f c r ∧ Q.OnDisk g c r) (hw : Q.Inside c w r) (hb : Q.BoundaryEq f g c r) : f w = g w := mul_left_cancel₀ Q.turnNonzero (Eq.rec (motive := fun w1 _ => Q.fullTurn * f w = w1) (Eq.rec (motive := fun w1 _ => w1 = Q.contour (Q.weighted g w) c r) (Q.weightedEq c w r f g hw hb) (Q.circleValue c w r f (q_03_project_1_0_0 _ _ hd) hw)) (Q.circleValue c w r g (q_03_project_right_0_0 _ _ hd) hw))
#print axioms q_s6_4_recover_1_0_0

-- q_s6_5_taylor_1_0
noncomputable abbrev q_s6_5_taylor_1_0_s3 (f g : Complex → Complex) (c z : Complex) (r : Real) (hd : DifferentiableOn Complex f (Metric.ball c r) ∧ DifferentiableOn Complex g (Metric.ball c r)) (hz : Q.Inside c z r) (he : Q.taylorTerms f c z = Q.taylorTerms g c z) : ∀ u : Complex → Complex, DifferentiableOn Complex u (Metric.ball c r) → Q.Inside c z r → HasSum (Q.taylorTerms u c z) (u z) := fun _ h a => Complex.hasSum_taylorSeries_on_ball h a
#print axioms q_s6_5_taylor_1_0_s3
noncomputable abbrev q_s6_5_taylor_1_0_s4 (f g : Complex → Complex) (c z : Complex) (r : Real) (hd : DifferentiableOn Complex f (Metric.ball c r) ∧ DifferentiableOn Complex g (Metric.ball c r)) (hz : Q.Inside c z r) (he : Q.taylorTerms f c z = Q.taylorTerms g c z) : HasSum (Q.taylorTerms f c z) (f z) → HasSum (Q.taylorTerms f c z) (g z) → f z = g z := fun h k => h.unique k
#print axioms q_s6_5_taylor_1_0_s4
noncomputable abbrev q_s6_5_taylor_1_0_s5 (f g : Complex → Complex) (c z : Complex) (r : Real) (hd : DifferentiableOn Complex f (Metric.ball c r) ∧ DifferentiableOn Complex g (Metric.ball c r)) (hz : Q.Inside c z r) (he : Q.taylorTerms f c z = Q.taylorTerms g c z) : Complex → Complex := f
#print axioms q_s6_5_taylor_1_0_s5
noncomputable abbrev q_s6_5_taylor_1_0_s6 (f g : Complex → Complex) (c z : Complex) (r : Real) (hd : DifferentiableOn Complex f (Metric.ball c r) ∧ DifferentiableOn Complex g (Metric.ball c r)) (hz : Q.Inside c z r) (he : Q.taylorTerms f c z = Q.taylorTerms g c z) : Complex → Complex := g
#print axioms q_s6_5_taylor_1_0_s6
theorem q_s6_5_taylor_1_0_0 (f g : Complex → Complex) (c z : Complex) (r : Real) (hd : DifferentiableOn Complex f (Metric.ball c r) ∧ DifferentiableOn Complex g (Metric.ball c r)) (hz : Q.Inside c z r) (he : Q.taylorTerms f c z = Q.taylorTerms g c z) : f z = g z := (show HasSum (Q.taylorTerms f c z) (f z) → HasSum (Q.taylorTerms f c z) (g z) → f z = g z from fun h k => h.unique k) ((show ∀ u : Complex → Complex, DifferentiableOn Complex u (Metric.ball c r) → Q.Inside c z r → HasSum (Q.taylorTerms u c z) (u z) from fun _ h a => Complex.hasSum_taylorSeries_on_ball h a) f (q_03_project_1_0_0 _ _ hd) hz) (Eq.rec (motive := fun w _ => HasSum w (g z)) ((show ∀ u : Complex → Complex, DifferentiableOn Complex u (Metric.ball c r) → Q.Inside c z r → HasSum (Q.taylorTerms u c z) (u z) from fun _ h a => Complex.hasSum_taylorSeries_on_ball h a) g (q_03_project_right_0_0 _ _ hd) hz) (q_05_symm_1_0_0 _ _ _ he))
#print axioms q_s6_5_taylor_1_0_0

-- q_s6_5_identity_islands_0
noncomputable abbrev q_s6_5_identity_islands_0_s0  : Complex := Q.minusOne
#print axioms q_s6_5_identity_islands_0_s0
theorem q_s6_5_identity_islands_0_trial_s0  : Q.minusOne ∈ Q.islands ∧ Q.SameNear Q.flat Q.jump Q.minusOne := Q.agreeLeft
#print axioms q_s6_5_identity_islands_0_trial_s0
noncomputable abbrev q_s6_5_identity_islands_0_s1  : Complex := 0
#print axioms q_s6_5_identity_islands_0_s1
theorem q_s6_5_identity_islands_0_trial_s1  : 0 ∉ Q.islands := by simp [Q.islands]
#print axioms q_s6_5_identity_islands_0_trial_s1
noncomputable abbrev q_s6_5_identity_islands_0_s2  : Complex := 1
#print axioms q_s6_5_identity_islands_0_s2
theorem q_s6_5_identity_islands_0_trial_s2  : 1 ∈ Q.islands ∧ (Q.flat 1 = Q.jump 1 → False) := Q.differRight
#print axioms q_s6_5_identity_islands_0_trial_s2
noncomputable abbrev q_s6_5_identity_islands_0_s3  : AnalyticOnNhd Complex Q.flat Q.islands ∧ AnalyticOnNhd Complex Q.jump Q.islands := Q.analyticPair
#print axioms q_s6_5_identity_islands_0_s3
theorem q_s6_5_identity_islands_0_0  : ((AnalyticOnNhd Complex Q.flat Q.islands ∧ AnalyticOnNhd Complex Q.jump Q.islands) → (∃ c : Complex, c ∈ Q.islands ∧ Q.SameNear Q.flat Q.jump c) → ∀ z : Complex, z ∈ Q.islands → Q.flat z = Q.jump z) → False := fun (h : AnalyticOnNhd Complex Q.flat Q.islands ∧ AnalyticOnNhd Complex Q.jump Q.islands → (∃ c : Complex, c ∈ Q.islands ∧ Q.SameNear Q.flat Q.jump c) → (∀ z : Complex, z ∈ Q.islands → Q.flat z = Q.jump z)) => q_03_project_right_0_0 _ _ ((show 1 ∈ Q.islands ∧ (Q.flat 1 = Q.jump 1 → False) from Q.differRight)) (h Q.analyticPair (Exists.intro Q.minusOne ((show Q.minusOne ∈ Q.islands ∧ Q.SameNear Q.flat Q.jump Q.minusOne from Q.agreeLeft))) 1 (q_03_project_1_0_0 _ _ ((show 1 ∈ Q.islands ∧ (Q.flat 1 = Q.jump 1 → False) from Q.differRight))))
#print axioms q_s6_5_identity_islands_0_0

-- q_s6_5_identity_1_0
noncomputable abbrev q_s6_5_identity_1_0_s4 (f g : Complex → Complex) (S : Set Complex) (z : Complex) (ha : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) (hs : IsPreconnected S) (he : ∃ c : Complex, c ∈ S ∧ Q.SameNear f g c) (hz : z ∈ S) : ∀ c : Complex, (AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) → IsPreconnected S → (c ∈ S ∧ Q.SameNear f g c) → z ∈ S → f z = g z := fun _ a h e v => (a.1.eqOn_of_preconnected_of_eventuallyEq a.2 h e.1 e.2) v
#print axioms q_s6_5_identity_1_0_s4
theorem q_s6_5_identity_1_0_0 (f g : Complex → Complex) (S : Set Complex) (z : Complex) (ha : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) (hs : IsPreconnected S) (he : ∃ c : Complex, c ∈ S ∧ Q.SameNear f g c) (hz : z ∈ S) : f z = g z := Exists.elim he (fun (x : Complex) => fun (h : x ∈ S ∧ Q.SameNear f g x) => (show ∀ c : Complex, AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S → IsPreconnected S → c ∈ S ∧ Q.SameNear f g c → z ∈ S → f z = g z from fun _ a h e v => (a.1.eqOn_of_preconnected_of_eventuallyEq a.2 h e.1 e.2) v) x ha hs h hz)
#print axioms q_s6_5_identity_1_0_0

-- q_s6_5_maximum_1_0
noncomputable abbrev q_s6_5_maximum_1_0_s4 (S : Set Complex) (f : Complex → Complex) (c w : Complex) (hs : IsPreconnected S ∧ IsOpen S) (hd : DifferentiableOn Complex f S) (hp : c ∈ S ∧ w ∈ S) (hne : f w = f c → False) : IsPreconnected S → IsOpen S → DifferentiableOn Complex f S → c ∈ S → Q.Peak f S c → w ∈ S → f w = f c := fun a b h u m v => Complex.eqOn_of_isPreconnected_of_isMaxOn_norm a b h u m v
#print axioms q_s6_5_maximum_1_0_s4
theorem q_s6_5_maximum_1_0_0 (S : Set Complex) (f : Complex → Complex) (c w : Complex) (hs : IsPreconnected S ∧ IsOpen S) (hd : DifferentiableOn Complex f S) (hp : c ∈ S ∧ w ∈ S) (hne : f w = f c → False) : Q.Peak f S c → False := fun (h : Q.Peak f S c) => hne ((show IsPreconnected S → IsOpen S → DifferentiableOn Complex f S → c ∈ S → Q.Peak f S c → w ∈ S → f w = f c from fun a b h u m v => Complex.eqOn_of_isPreconnected_of_isMaxOn_norm a b h u m v) (q_03_project_1_0_0 _ _ hs) (q_03_project_right_0_0 _ _ hs) hd (q_03_project_1_0_0 _ _ hp) h (q_03_project_right_0_0 _ _ hp))
#print axioms q_s6_5_maximum_1_0_0

-- q_s6_5_bounded_1_0
noncomputable abbrev q_s6_5_bounded_1_0_s0  : Q.Entire Complex.exp := Complex.differentiable_exp
#print axioms q_s6_5_bounded_1_0_s0
noncomputable abbrev q_s6_5_bounded_1_0_s1  : Q.Entire Complex.exp → Q.BoundedImage Complex.exp → Complex.exp 0 = Complex.exp (Q.cpi * Complex.I) := fun h b => Differentiable.apply_eq_apply_of_bounded h b 0 _
#print axioms q_s6_5_bounded_1_0_s1
noncomputable abbrev q_s6_5_bounded_1_0_s2  : Complex.exp 0 = 1 := Complex.exp_zero
#print axioms q_s6_5_bounded_1_0_s2
noncomputable abbrev q_s6_5_bounded_1_0_s3  : Complex.exp (Q.cpi * Complex.I) = Q.minusOne := q_s6_2_euler_1_0_0
#print axioms q_s6_5_bounded_1_0_s3
noncomputable abbrev q_s6_5_bounded_1_0_s4  : 1 = Q.minusOne → False := by norm_num [Q.minusOne]
#print axioms q_s6_5_bounded_1_0_s4
theorem q_s6_5_bounded_1_0_0  : Q.BoundedImage Complex.exp → False := fun (h : Q.BoundedImage Complex.exp) => (show 1 = Q.minusOne → False from by norm_num [Q.minusOne]) (Eq.rec (motive := fun w _ => 1 = w) (Eq.rec (motive := fun w _ => w = Complex.exp (Q.cpi * Complex.I)) ((show Q.Entire Complex.exp → Q.BoundedImage Complex.exp → Complex.exp 0 = Complex.exp (Q.cpi * Complex.I) from fun h b => Differentiable.apply_eq_apply_of_bounded h b 0 _) Complex.differentiable_exp h) Complex.exp_zero) q_s6_2_euler_1_0_0)
#print axioms q_s6_5_bounded_1_0_0

-- q_s6_5_fta_1_0
noncomputable abbrev q_s6_5_fta_1_0_s2 (p : Polynomial Complex) (hd : Q.Nonconstant p) (hn : Q.Rootless p) : Q.Rootless p → Q.Entire (Q.reciprocalPoly p) := Q.invEntire p
#print axioms q_s6_5_fta_1_0_s2
noncomputable abbrev q_s6_5_fta_1_0_s3 (p : Polynomial Complex) (hd : Q.Nonconstant p) (hn : Q.Rootless p) : Q.Nonconstant p → Q.VanishesFar (Q.reciprocalPoly p) := Q.invFar p
#print axioms q_s6_5_fta_1_0_s3
noncomputable abbrev q_s6_5_fta_1_0_s4 (p : Polynomial Complex) (hd : Q.Nonconstant p) (hn : Q.Rootless p) : Q.Entire (Q.reciprocalPoly p) → Q.VanishesFar (Q.reciprocalPoly p) → Q.reciprocalPoly p 0 = 0 := fun h v => Differentiable.apply_eq_of_tendsto_cocompact h 0 v
#print axioms q_s6_5_fta_1_0_s4
theorem q_s6_5_fta_1_0_0 (p : Polynomial Complex) (hd : Q.Nonconstant p) (hn : Q.Rootless p) : Q.reciprocalPoly p 0 = 0 := (show Q.Entire (Q.reciprocalPoly p) → Q.VanishesFar (Q.reciprocalPoly p) → Q.reciprocalPoly p 0 = 0 from fun h v => Differentiable.apply_eq_of_tendsto_cocompact h 0 v) (Q.invEntire p hn) (Q.invFar p hd)
#print axioms q_s6_5_fta_1_0_0

-- q_s6_5_fta_2_0
noncomputable abbrev q_s6_5_fta_2_0_s1 (p : Polynomial Complex) (hd : Q.Nonconstant p) : ((∃ z : Complex, Polynomial.IsRoot p z) → False) → Q.Rootless p := Q.noRoots p
#print axioms q_s6_5_fta_2_0_s1
noncomputable abbrev q_s6_5_fta_2_0_s2 (p : Polynomial Complex) (hd : Q.Nonconstant p) : Q.Nonconstant p → Q.Rootless p → Q.reciprocalPoly p 0 = 0 := q_s6_5_fta_1_0_0 p
#print axioms q_s6_5_fta_2_0_s2
noncomputable abbrev q_s6_5_fta_2_0_s3 (p : Polynomial Complex) (hd : Q.Nonconstant p) : Q.Rootless p → Q.reciprocalPoly p 0 = 0 → False := Q.invAtZero p
#print axioms q_s6_5_fta_2_0_s3
noncomputable abbrev q_s6_5_fta_2_0_s4 (p : Polynomial Complex) (hd : Q.Nonconstant p) : (((∃ z : Complex, Polynomial.IsRoot p z) → False) → False) → ∃ z : Complex, Polynomial.IsRoot p z := Classical.byContradiction
#print axioms q_s6_5_fta_2_0_s4
theorem q_s6_5_fta_2_0_0 (p : Polynomial Complex) (hd : Q.Nonconstant p) : ∃ z : Complex, Polynomial.IsRoot p z := Classical.byContradiction (fun (h : (∃ z : Complex, Polynomial.IsRoot p z) → False) => Q.invAtZero p (Q.noRoots p h) (q_s6_5_fta_1_0_0 p hd (Q.noRoots p h)))
#print axioms q_s6_5_fta_2_0_0

-- q_s6_6_patch_1_0
noncomputable abbrev q_s6_6_patch_1_0_s0  : Complex := 0
#print axioms q_s6_6_patch_1_0_s0
theorem q_s6_6_patch_1_0_trial_s0  : ContinuousAt (Q.patch 0) 0 → False := Q.patchZero
#print axioms q_s6_6_patch_1_0_trial_s0
noncomputable abbrev q_s6_6_patch_1_0_s1  : Complex := 1
#print axioms q_s6_6_patch_1_0_s1
theorem q_s6_6_patch_1_0_trial_s1  : ContinuousAt (Q.patch 1) 0 := Q.patchOne
#print axioms q_s6_6_patch_1_0_trial_s1
noncomputable abbrev q_s6_6_patch_1_0_s2  : ∀ a : Complex, Q.Punctured (Q.patch a) 0 := Q.puncturedPatch
#print axioms q_s6_6_patch_1_0_s2
noncomputable abbrev q_s6_6_patch_1_0_s3  : ∀ a : Complex, Q.Punctured (Q.patch a) 0 → ContinuousAt (Q.patch a) 0 → AnalyticAt Complex (Q.patch a) 0 := fun _ h k => Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt h k
#print axioms q_s6_6_patch_1_0_s3
theorem q_s6_6_patch_1_0_0  : ∃ a : Complex, AnalyticAt Complex (Q.patch a) 0 := Exists.intro 1 ((show ∀ a : Complex, Q.Punctured (Q.patch a) 0 → ContinuousAt (Q.patch a) 0 → AnalyticAt Complex (Q.patch a) 0 from fun _ h k => Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt h k) 1 (Q.puncturedPatch 1) ((show ContinuousAt (Q.patch 1) 0 from Q.patchOne)))
#print axioms q_s6_6_patch_1_0_0

-- q_s6_6_singular_1_0
noncomputable abbrev q_s6_6_singular_1_0_s0  : Q.NegativeOrder Q.invZ := Q.invPole
#print axioms q_s6_6_singular_1_0_s0
noncomputable abbrev q_s6_6_singular_1_0_s1  : Q.NegativeOrder Q.invZ → Q.InfiniteNear Q.invZ 0 := fun h => tendsto_cobounded_of_meromorphicOrderAt_neg h
#print axioms q_s6_6_singular_1_0_s1
noncomputable abbrev q_s6_6_singular_1_0_s2  : Q.FiniteNear Q.invZ 0 → Q.InfiniteNear Q.invZ 0 → False := fun ⟨v,h⟩ k => not_tendsto_atTop_of_tendsto_nhds h.norm (tendsto_norm_atTop_iff_cobounded.mpr k)
#print axioms q_s6_6_singular_1_0_s2
theorem q_s6_6_singular_1_0_0  : Q.FiniteNear Q.invZ 0 → False := fun (h : Q.FiniteNear Q.invZ 0) => (show Q.FiniteNear Q.invZ 0 → Q.InfiniteNear Q.invZ 0 → False from fun ⟨v,h⟩ k => not_tendsto_atTop_of_tendsto_nhds h.norm (tendsto_norm_atTop_iff_cobounded.mpr k)) h ((show Q.NegativeOrder Q.invZ → Q.InfiniteNear Q.invZ 0 from fun h => tendsto_cobounded_of_meromorphicOrderAt_neg h) Q.invPole)
#print axioms q_s6_6_singular_1_0_0

-- q_s6_6_singular_2_0
noncomputable abbrev q_s6_6_singular_2_0_s0  : Q.Punctured Q.burst 0 := Q.burstRegular
#print axioms q_s6_6_singular_2_0_s0
noncomputable abbrev q_s6_6_singular_2_0_s1  : MeromorphicAt Q.burst 0 → Q.FiniteNear Q.burst 0 ∨ Q.InfiniteNear Q.burst 0 := Q.meroLimits Q.burst 0
#print axioms q_s6_6_singular_2_0_s1
noncomputable abbrev q_s6_6_singular_2_0_s2  : Q.FiniteNear Q.burst 0 → False := Q.burstNotFinite
#print axioms q_s6_6_singular_2_0_s2
noncomputable abbrev q_s6_6_singular_2_0_s3  : Q.InfiniteNear Q.burst 0 → False := Q.burstNotInfinite
#print axioms q_s6_6_singular_2_0_s3
theorem q_s6_6_singular_2_0_0  : Q.Punctured Q.burst 0 ∧ (MeromorphicAt Q.burst 0 → False) := And.intro Q.burstRegular (fun (h : MeromorphicAt Q.burst 0) => (fun z₀ => Or.elim z₀ Q.burstNotFinite Q.burstNotInfinite) (Q.meroLimits Q.burst 0 h))
#print axioms q_s6_6_singular_2_0_0

-- q_s6_6_mode_1_0
noncomputable abbrev q_s6_6_mode_1_0_s1 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Int := Q.minusTwoI
#print axioms q_s6_6_mode_1_0_s1
theorem q_s6_6_mode_1_0_trial_s1 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Q.minusTwoI ≠ Q.minusOneI := by decide
#print axioms q_s6_6_mode_1_0_trial_s1
noncomputable abbrev q_s6_6_mode_1_0_s2 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Int := Q.minusOneI
#print axioms q_s6_6_mode_1_0_s2
theorem q_s6_6_mode_1_0_trial_s2 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Q.minusOneI = Q.minusOneI := rfl
#print axioms q_s6_6_mode_1_0_trial_s2
noncomputable abbrev q_s6_6_mode_1_0_s3 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : Int := 0
#print axioms q_s6_6_mode_1_0_s3
theorem q_s6_6_mode_1_0_trial_s3 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : (0 : Int) ≠ Q.minusOneI := by decide
#print axioms q_s6_6_mode_1_0_trial_s3
noncomputable abbrev q_s6_6_mode_1_0_s4 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : ∀ n : Int, n = Q.minusOneI → Q.Inside c w r → Q.contour (Q.powerAt w n) c r = Q.fullTurn := fun _ e h => e.symm ▸ Q.modeResidue c w r h
#print axioms q_s6_6_mode_1_0_s4
noncomputable abbrev q_s6_6_mode_1_0_s5 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : ∀ n : Int, n ≠ Q.minusOneI → Q.contour (Q.powerAt w n) c r = 0 := Q.modeVanishes c w r
#print axioms q_s6_6_mode_1_0_s5
theorem q_s6_6_mode_1_0_0 (c w : Complex) (r : Real) (hw : Q.Inside c w r) : ∃ n : Int, Q.contour (Q.powerAt w n) c r = Q.fullTurn := Exists.intro Q.minusOneI ((show ∀ n : Int, n = Q.minusOneI → Q.Inside c w r → Q.contour (Q.powerAt w n) c r = Q.fullTurn from fun _ e h => e.symm ▸ Q.modeResidue c w r h) Q.minusOneI ((show Q.minusOneI = Q.minusOneI from rfl)) hw)
#print axioms q_s6_6_mode_1_0_0

-- q_s6_6_residues_1_0
noncomputable abbrev q_s6_6_residues_1_0_s3 (E : Q.Expansion) (c : Complex) (r : Real) (g : Complex → Complex) (hr : (0 : Real) ≤ r) (hg : Q.OnDisk g c r) (hi : Q.AllInside E c r) : (0 : Real) ≤ r → Q.OnDisk g c r → Q.AllInside E c r → Q.contour (g + Q.principalPart E) c r = Q.contour g c r + Q.contour (Q.principalPart E) c r := Q.splitContour E c r g
#print axioms q_s6_6_residues_1_0_s3
noncomputable abbrev q_s6_6_residues_1_0_s4 (E : Q.Expansion) (c : Complex) (r : Real) (g : Complex → Complex) (hr : (0 : Real) ≤ r) (hg : Q.OnDisk g c r) (hi : Q.AllInside E c r) : (0 : Real) ≤ r → Q.OnDisk g c r → Q.contour g c r = 0 := Q.circleZero c r g
#print axioms q_s6_6_residues_1_0_s4
noncomputable abbrev q_s6_6_residues_1_0_s5 (E : Q.Expansion) (c : Complex) (r : Real) (g : Complex → Complex) (hr : (0 : Real) ≤ r) (hg : Q.OnDisk g c r) (hi : Q.AllInside E c r) : Q.AllInside E c r → Q.contour (Q.principalPart E) c r = Q.fullTurn * Q.residueSum E := Q.principalIntegral E c r
#print axioms q_s6_6_residues_1_0_s5
noncomputable abbrev q_s6_6_residues_1_0_s6 (E : Q.Expansion) (c : Complex) (r : Real) (g : Complex → Complex) (hr : (0 : Real) ≤ r) (hg : Q.OnDisk g c r) (hi : Q.AllInside E c r) : 0 + Q.contour (Q.principalPart E) c r = Q.contour (Q.principalPart E) c r := zero_add _
#print axioms q_s6_6_residues_1_0_s6
theorem q_s6_6_residues_1_0_0 (E : Q.Expansion) (c : Complex) (r : Real) (g : Complex → Complex) (hr : (0 : Real) ≤ r) (hg : Q.OnDisk g c r) (hi : Q.AllInside E c r) : Q.contour (g + Q.principalPart E) c r = Q.fullTurn * Q.residueSum E := q_05_trans_1_0_0 _ _ _ _ (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.contour (g + Q.principalPart E) c r = w + Q.contour (Q.principalPart E) c r) (Q.splitContour E c r g hr hg hi) (Q.circleZero c r g hr hg)) (zero_add _)) (Q.principalIntegral E c r hi)
#print axioms q_s6_6_residues_1_0_0

-- q_s6_6_residues_2_0
noncomputable abbrev q_s6_6_residues_2_0_s0  : Q.AllInside Q.twoPoles 0 2 := Q.bothInside
#print axioms q_s6_6_residues_2_0_s0
noncomputable abbrev q_s6_6_residues_2_0_s1  : Q.canceling = Q.principalPart Q.twoPoles := Q.cancelExpansion
#print axioms q_s6_6_residues_2_0_s1
noncomputable abbrev q_s6_6_residues_2_0_s2  : Q.AllInside Q.twoPoles 0 2 → Q.contour (Q.principalPart Q.twoPoles) 0 2 = Q.fullTurn * Q.residueSum Q.twoPoles := Q.principalIntegral Q.twoPoles 0 2
#print axioms q_s6_6_residues_2_0_s2
noncomputable abbrev q_s6_6_residues_2_0_s3  : Q.residueSum Q.twoPoles = 0 := Q.cancelResidues
#print axioms q_s6_6_residues_2_0_s3
noncomputable abbrev q_s6_6_residues_2_0_s4  : Q.fullTurn * 0 = 0 := mul_zero _
#print axioms q_s6_6_residues_2_0_s4
theorem q_s6_6_residues_2_0_0  : Q.contour Q.canceling 0 2 = 0 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.contour w 0 2 = Q.fullTurn * 0) (Eq.rec (motive := fun w _ => Q.contour (Q.principalPart Q.twoPoles) 0 2 = Q.fullTurn * w) (Q.principalIntegral Q.twoPoles 0 2 Q.bothInside) Q.cancelResidues) (q_05_symm_1_0_0 _ _ _ Q.cancelExpansion)) (mul_zero _)
#print axioms q_s6_6_residues_2_0_0

-- q_s6_7_unique_1_0
noncomputable abbrev q_s6_7_unique_1_0_s5 (f g : Complex → Complex) (S : Set Complex) (c z : Complex) (ha : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) (hs : IsPreconnected S) (hc : c ∈ S) (hp : Q.Accumulate f g c) (hz : z ∈ S) : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S → c ∈ S → Q.Accumulate f g c → Q.SameNear f g c := fun h u => Q.agreeNear f g c (h.1 c u) (h.2 c u)
#print axioms q_s6_7_unique_1_0_s5
noncomputable abbrev q_s6_7_unique_1_0_s6 (f g : Complex → Complex) (S : Set Complex) (c z : Complex) (ha : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) (hs : IsPreconnected S) (hc : c ∈ S) (hp : Q.Accumulate f g c) (hz : z ∈ S) : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S → IsPreconnected S → (∃ b : Complex, b ∈ S ∧ Q.SameNear f g b) → z ∈ S → f z = g z := q_s6_5_identity_1_0_0 f g S z
#print axioms q_s6_7_unique_1_0_s6
noncomputable abbrev q_s6_7_unique_1_0_s7 (f g : Complex → Complex) (S : Set Complex) (c z : Complex) (ha : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) (hs : IsPreconnected S) (hc : c ∈ S) (hp : Q.Accumulate f g c) (hz : z ∈ S) : Complex := c
#print axioms q_s6_7_unique_1_0_s7
theorem q_s6_7_unique_1_0_0 (f g : Complex → Complex) (S : Set Complex) (c z : Complex) (ha : AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S) (hs : IsPreconnected S) (hc : c ∈ S) (hp : Q.Accumulate f g c) (hz : z ∈ S) : f z = g z := q_s6_5_identity_1_0_0 f g S z ha hs (Exists.intro c (And.intro hc ((show AnalyticOnNhd Complex f S ∧ AnalyticOnNhd Complex g S → c ∈ S → Q.Accumulate f g c → Q.SameNear f g c from fun h u => Q.agreeNear f g c (h.1 c u) (h.2 c u)) ha hc hp))) hz
#print axioms q_s6_7_unique_1_0_0

-- q_s6_7_argument_1_0
noncomputable abbrev q_s6_7_argument_1_0_s0  : Q.RegularRim Q.cube 0 1 := Q.cubeRim
#print axioms q_s6_7_argument_1_0_s0
noncomputable abbrev q_s6_7_argument_1_0_s1  : Q.MeroDisk Q.cube 0 1 := AnalyticOnNhd.meromorphicOn Q.cubeAnalytic
#print axioms q_s6_7_argument_1_0_s1
noncomputable abbrev q_s6_7_argument_1_0_s2  : Q.MeroDisk Q.cube 0 1 → Q.RegularRim Q.cube 0 1 → Q.indexIntegral Q.cube 0 1 = Q.weight (Q.indexSum Q.cube 0 1) := Q.argumentPrinciple _ _ _ (by norm_num)
#print axioms q_s6_7_argument_1_0_s2
noncomputable abbrev q_s6_7_argument_1_0_s3  : Q.indexIntegral Q.cube 0 1 = 3 * Q.contour (Q.kernel 0) 0 1 := Q.cubeIntegral
#print axioms q_s6_7_argument_1_0_s3
noncomputable abbrev q_s6_7_argument_1_0_s4  : Q.contour (Q.kernel 0) 0 1 = Q.fullTurn := Q.circleResidue 0 0 1 (by simp [Q.Inside])
#print axioms q_s6_7_argument_1_0_s4
noncomputable abbrev q_s6_7_argument_1_0_s5  : 3 * Q.fullTurn = Q.weight 3 := by norm_num [Q.weight,mul_comm]
#print axioms q_s6_7_argument_1_0_s5
noncomputable abbrev q_s6_7_argument_1_0_s6  : Q.weight (Q.indexSum Q.cube 0 1) = Q.weight 3 → Q.indexSum Q.cube 0 1 = 3 := Q.weightInjective _ _
#print axioms q_s6_7_argument_1_0_s6
theorem q_s6_7_argument_1_0_0  : Q.indexSum Q.cube 0 1 = 3 := Q.weightInjective _ _ (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Q.argumentPrinciple _ _ _ (by norm_num) (AnalyticOnNhd.meromorphicOn Q.cubeAnalytic) Q.cubeRim)) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.indexIntegral Q.cube 0 1 = 3 * w) Q.cubeIntegral (Q.circleResidue 0 0 1 (by simp [Q.Inside]))) ((show 3 * Q.fullTurn = Q.weight 3 from by norm_num [Q.weight,mul_comm]))))
#print axioms q_s6_7_argument_1_0_0

-- q_s6_7_rouche_1_0
noncomputable abbrev q_s6_7_rouche_1_0_s3 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r → Q.SmallChange f g c r → Q.RegularRim f c r ∧ Q.RegularRim g c r := fun h => Q.changeRim f g c r h.1 h.2
#print axioms q_s6_7_rouche_1_0_s3
noncomputable abbrev q_s6_7_rouche_1_0_s4 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : (0 : Real) < r → Q.RegularRim f c r ∧ Q.RegularRim g c r → Q.SmallChange f g c r → Q.indexIntegral f c r = Q.indexIntegral g c r := fun p h => Q.changeIntegral f g c r p h.1 h.2
#print axioms q_s6_7_rouche_1_0_s4
noncomputable abbrev q_s6_7_rouche_1_0_s5 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : ∀ u : Complex → Complex, (0 : Real) < r → Q.AnalyticDisk u c r → Q.RegularRim u c r → Q.indexIntegral u c r = Q.weight (Q.indexSum u c r) := fun u p a => Q.argumentPrinciple u c r p (AnalyticOnNhd.meromorphicOn a)
#print axioms q_s6_7_rouche_1_0_s5
noncomputable abbrev q_s6_7_rouche_1_0_s6 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : Q.weight (Q.indexSum f c r) = Q.weight (Q.indexSum g c r) → Q.indexSum f c r = Q.indexSum g c r := Q.weightInjective _ _
#print axioms q_s6_7_rouche_1_0_s6
noncomputable abbrev q_s6_7_rouche_1_0_s7 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : Complex → Complex := f
#print axioms q_s6_7_rouche_1_0_s7
noncomputable abbrev q_s6_7_rouche_1_0_s8 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : Complex → Complex := g
#print axioms q_s6_7_rouche_1_0_s8
theorem q_s6_7_rouche_1_0_0 (c : Complex) (r : Real) (f g : Complex → Complex) (hr : (0 : Real) < r) (ha : Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r) (hs : Q.SmallChange f g c r) : Q.indexSum f c r = Q.indexSum g c r := Q.weightInjective _ _ (Eq.rec (motive := fun w _ => Q.weight (Q.indexSum f c r) = w) (Eq.rec (motive := fun w _ => w = Q.indexIntegral g c r) ((show (0 : Real) < r → Q.RegularRim f c r ∧ Q.RegularRim g c r → Q.SmallChange f g c r → Q.indexIntegral f c r = Q.indexIntegral g c r from fun p h => Q.changeIntegral f g c r p h.1 h.2) hr ((show Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r → Q.SmallChange f g c r → Q.RegularRim f c r ∧ Q.RegularRim g c r from fun h => Q.changeRim f g c r h.1 h.2) ha hs) hs) ((show ∀ u : Complex → Complex, (0 : Real) < r → Q.AnalyticDisk u c r → Q.RegularRim u c r → Q.indexIntegral u c r = Q.weight (Q.indexSum u c r) from fun u p a => Q.argumentPrinciple u c r p (AnalyticOnNhd.meromorphicOn a)) f hr (q_03_project_1_0_0 _ _ ha) (q_03_project_1_0_0 _ _ ((show Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r → Q.SmallChange f g c r → Q.RegularRim f c r ∧ Q.RegularRim g c r from fun h => Q.changeRim f g c r h.1 h.2) ha hs)))) ((show ∀ u : Complex → Complex, (0 : Real) < r → Q.AnalyticDisk u c r → Q.RegularRim u c r → Q.indexIntegral u c r = Q.weight (Q.indexSum u c r) from fun u p a => Q.argumentPrinciple u c r p (AnalyticOnNhd.meromorphicOn a)) g hr (q_03_project_right_0_0 _ _ ha) (q_03_project_right_0_0 _ _ ((show Q.AnalyticDisk f c r ∧ Q.AnalyticDisk g c r → Q.SmallChange f g c r → Q.RegularRim f c r ∧ Q.RegularRim g c r from fun h => Q.changeRim f g c r h.1 h.2) ha hs))))
#print axioms q_s6_7_rouche_1_0_0

-- q_s6_7_rouche_2_0
noncomputable abbrev q_s6_7_rouche_2_0_s0  : Complex := 1
#print axioms q_s6_7_rouche_2_0_s0
theorem q_s6_7_rouche_2_0_trial_s0  : Q.SmallChange Q.cube (Q.shifted 1) 0 1 → False := Q.shiftFails
#print axioms q_s6_7_rouche_2_0_trial_s0
noncomputable abbrev q_s6_7_rouche_2_0_s1  : Complex := Q.halfC
#print axioms q_s6_7_rouche_2_0_s1
theorem q_s6_7_rouche_2_0_trial_s1  : Q.halfC ≠ 0 ∧ Q.SmallChange Q.cube (Q.shifted Q.halfC) 0 1 := ⟨by norm_num [Q.halfC], Q.shiftSmall⟩
#print axioms q_s6_7_rouche_2_0_trial_s1
noncomputable abbrev q_s6_7_rouche_2_0_s2  : ∀ a : Complex, Q.SmallChange Q.cube (Q.shifted a) 0 1 → Q.indexSum Q.cube 0 1 = Q.indexSum (Q.shifted a) 0 1 := fun a => q_s6_7_rouche_1_0_0 0 1 Q.cube (Q.shifted a) (by norm_num) ⟨Q.cubeAnalytic,Q.shiftAnalytic _⟩
#print axioms q_s6_7_rouche_2_0_s2
noncomputable abbrev q_s6_7_rouche_2_0_s3  : Q.indexSum Q.cube 0 1 = 3 := q_s6_7_argument_1_0_0
#print axioms q_s6_7_rouche_2_0_s3
theorem q_s6_7_rouche_2_0_0  : ∃ a : Complex, a ≠ 0 ∧ (Q.SmallChange Q.cube (Q.shifted a) 0 1 ∧ Q.indexSum (Q.shifted a) 0 1 = 3) := Exists.intro Q.halfC (And.intro (q_03_project_1_0_0 _ _ ((show Q.halfC ≠ 0 ∧ Q.SmallChange Q.cube (Q.shifted Q.halfC) 0 1 from ⟨by norm_num [Q.halfC], Q.shiftSmall⟩))) (And.intro (q_03_project_right_0_0 _ _ ((show Q.halfC ≠ 0 ∧ Q.SmallChange Q.cube (Q.shifted Q.halfC) 0 1 from ⟨by norm_num [Q.halfC], Q.shiftSmall⟩))) (Eq.rec (motive := fun w _ => w = 3) q_s6_7_argument_1_0_0 ((show ∀ a : Complex, Q.SmallChange Q.cube (Q.shifted a) 0 1 → Q.indexSum Q.cube 0 1 = Q.indexSum (Q.shifted a) 0 1 from fun a => q_s6_7_rouche_1_0_0 0 1 Q.cube (Q.shifted a) (by norm_num) ⟨Q.cubeAnalytic,Q.shiftAnalytic _⟩) Q.halfC (q_03_project_right_0_0 _ _ ((show Q.halfC ≠ 0 ∧ Q.SmallChange Q.cube (Q.shifted Q.halfC) 0 1 from ⟨by norm_num [Q.halfC], Q.shiftSmall⟩)))))))
#print axioms q_s6_7_rouche_2_0_0

-- q_s7_1_period_1_0
noncomputable abbrev q_s7_1_period_1_0_s0 (f : Q.Wave) (x : Real) : Real := x
#print axioms q_s7_1_period_1_0_s0
noncomputable abbrev q_s7_1_period_1_0_s1 (f : Q.Wave) (x : Real) : Real := x + 1
#print axioms q_s7_1_period_1_0_s1
noncomputable abbrev q_s7_1_period_1_0_s2 (f : Q.Wave) (x : Real) : ∀ t : Real, Q.sample f (t + 1) = Q.sample f t := Q.samplePeriodic f
#print axioms q_s7_1_period_1_0_s2
noncomputable abbrev q_s7_1_period_1_0_s3 (f : Q.Wave) (x : Real) : x + 2 = x + 1 + 1 := by ring
#print axioms q_s7_1_period_1_0_s3
theorem q_s7_1_period_1_0_0 (f : Q.Wave) (x : Real) : Q.sample f (x + 2) = Q.sample f x := Eq.rec (motive := fun w _ => Q.sample f w = Q.sample f x) (q_05_trans_1_0_0 _ _ _ _ (Q.samplePeriodic f (x + 1)) (Q.samplePeriodic f x)) (q_05_symm_1_0_0 _ _ _ ((show x + 2 = x + 1 + 1 from by ring)))
#print axioms q_s7_1_period_1_0_0

-- q_s7_1_alias_1_0
noncomputable abbrev q_s7_1_alias_1_0_s0  : Real := 0
#print axioms q_s7_1_alias_1_0_s0
theorem q_s7_1_alias_1_0_trial_s0  : Q.sample (Q.tone 2) 0 = 1 := Q.doubleZero
#print axioms q_s7_1_alias_1_0_trial_s0
noncomputable abbrev q_s7_1_alias_1_0_s1  : Real := Q.beatHalf
#print axioms q_s7_1_alias_1_0_s1
theorem q_s7_1_alias_1_0_trial_s1  : Q.sample (Q.tone 2) Q.beatHalf = 1 := Q.doubleAtHalf
#print axioms q_s7_1_alias_1_0_trial_s1
noncomputable abbrev q_s7_1_alias_1_0_s2  : Real := Q.beatQuarter
#print axioms q_s7_1_alias_1_0_s2
theorem q_s7_1_alias_1_0_trial_s2  : Q.sample (Q.tone 2) Q.beatQuarter = Q.minusOne := Q.doubleAtQuarter
#print axioms q_s7_1_alias_1_0_trial_s2
noncomputable abbrev q_s7_1_alias_1_0_s3  : ∀ t : Real, Q.sample (Q.tone 0) t = 1 := Q.zeroTone
#print axioms q_s7_1_alias_1_0_s3
theorem q_s7_1_alias_1_0_0  : ∃ t : Real, Q.sample (Q.tone 0) t = 1 ∧ Q.sample (Q.tone 2) t = Q.minusOne := Exists.intro Q.beatQuarter (And.intro (Q.zeroTone Q.beatQuarter) ((show Q.sample (Q.tone 2) Q.beatQuarter = Q.minusOne from Q.doubleAtQuarter)))
#print axioms q_s7_1_alias_1_0_0

-- q_s7_1_alias_2_0
noncomputable abbrev q_s7_1_alias_2_0_s0  : ∃ t : Real, Q.sample (Q.tone 0) t = 1 ∧ Q.sample (Q.tone 2) t = Q.minusOne := q_s7_1_alias_1_0_0
#print axioms q_s7_1_alias_2_0_s0
noncomputable abbrev q_s7_1_alias_2_0_s1  : 1 = Q.minusOne → False := by norm_num [Q.minusOne]
#print axioms q_s7_1_alias_2_0_s1
theorem q_s7_1_alias_2_0_0  : Q.tone 0 = Q.tone 2 → False := fun (h : Q.tone 0 = Q.tone 2) => Exists.elim q_s7_1_alias_1_0_0 (fun (x₂ : Real) => fun (h₂ : Q.sample (Q.tone 0) x₂ = 1 ∧ Q.sample (Q.tone 2) x₂ = Q.minusOne) => (show 1 = Q.minusOne → False from by norm_num [Q.minusOne]) (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => Q.sample w x₂ = 1) (q_03_project_1_0_0 _ _ h₂) h)) (q_03_project_right_0_0 _ _ h₂)))
#print axioms q_s7_1_alias_2_0_0

-- q_s7_1_ortho_1_0
noncomputable abbrev q_s7_1_ortho_1_0_s1 (k m : Int) (hne : m ≠ k) : Q.overlap (Q.tone k) (Q.tone k) = Q.coefficient (Q.tone k) k := Q.overlapCoeff _ _
#print axioms q_s7_1_ortho_1_0_s1
noncomputable abbrev q_s7_1_ortho_1_0_s2 (k m : Int) (hne : m ≠ k) : Q.overlap (Q.tone m) (Q.tone k) = Q.coefficient (Q.tone k) m := Q.overlapCoeff _ _
#print axioms q_s7_1_ortho_1_0_s2
noncomputable abbrev q_s7_1_ortho_1_0_s3 (k m : Int) (hne : m ≠ k) : Q.overlap (Q.tone k) (Q.tone k) = 1 := Q.sameTone k
#print axioms q_s7_1_ortho_1_0_s3
noncomputable abbrev q_s7_1_ortho_1_0_s4 (k m : Int) (hne : m ≠ k) : m ≠ k → Q.overlap (Q.tone m) (Q.tone k) = 0 := Q.crossTone m k
#print axioms q_s7_1_ortho_1_0_s4
theorem q_s7_1_ortho_1_0_0 (k m : Int) (hne : m ≠ k) : Q.coefficient (Q.tone k) k = 1 := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Q.overlapCoeff _ _)) (Q.sameTone k)
#print axioms q_s7_1_ortho_1_0_0
theorem q_s7_1_ortho_1_0_1 (k m : Int) (hne : m ≠ k) : Q.coefficient (Q.tone k) m = 0 := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Q.overlapCoeff _ _)) (Q.crossTone m k hne)
#print axioms q_s7_1_ortho_1_0_1

-- q_s7_2_filter_recover_0
noncomputable abbrev q_s7_2_filter_recover_0_s0 (a b : Complex) : Q.coefficient (Q.mix a b) 1 = a * Q.coefficient (Q.tone 1) 1 + b * Q.coefficient (Q.tone 2) 1 := Q.mixCoeff a b 1
#print axioms q_s7_2_filter_recover_0_s0
noncomputable abbrev q_s7_2_filter_recover_0_s1 (a b : Complex) : Q.coefficient (Q.tone 1) 1 = 1 := q_s7_1_ortho_1_0_0 1 2 (by decide)
#print axioms q_s7_2_filter_recover_0_s1
noncomputable abbrev q_s7_2_filter_recover_0_s2 (a b : Complex) : Q.coefficient (Q.tone 2) 1 = 0 := q_s7_1_ortho_1_0_1 2 1 (by decide)
#print axioms q_s7_2_filter_recover_0_s2
noncomputable abbrev q_s7_2_filter_recover_0_s3 (a b : Complex) : Q.coefficient (Q.tone 2) 2 = 1 := q_s7_1_ortho_1_0_0 2 1 (by decide)
#print axioms q_s7_2_filter_recover_0_s3
noncomputable abbrev q_s7_2_filter_recover_0_s4 (a b : Complex) : a * 1 + b * 0 = a := by ring
#print axioms q_s7_2_filter_recover_0_s4
noncomputable abbrev q_s7_2_filter_recover_0_s5 (a b : Complex) : Q.coefficient (Q.mix a b) 2 = a * Q.coefficient (Q.tone 1) 2 + b * Q.coefficient (Q.tone 2) 2 := Q.mixCoeff a b 2
#print axioms q_s7_2_filter_recover_0_s5
noncomputable abbrev q_s7_2_filter_recover_0_s6 (a b : Complex) : Q.coefficient (Q.tone 1) 2 = 0 := q_s7_1_ortho_1_0_1 1 2 (by decide)
#print axioms q_s7_2_filter_recover_0_s6
noncomputable abbrev q_s7_2_filter_recover_0_s7 (a b : Complex) : a * 0 + b * 1 = b := by ring
#print axioms q_s7_2_filter_recover_0_s7
theorem q_s7_2_filter_recover_0_0 (a b : Complex) : Q.coefficient (Q.mix a b) 1 = a := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.coefficient (Q.mix a b) 1 = a * 1 + b * w) (Eq.rec (motive := fun w _ => Q.coefficient (Q.mix a b) 1 = a * w + b * Q.coefficient (Q.tone 2) 1) (Q.mixCoeff a b 1) (q_s7_1_ortho_1_0_0 1 2 (by decide))) (q_s7_1_ortho_1_0_1 2 1 (by decide))) ((show a * 1 + b * 0 = a from by ring))
#print axioms q_s7_2_filter_recover_0_0
theorem q_s7_2_filter_recover_0_1 (a b : Complex) : Q.coefficient (Q.mix a b) 2 = b := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.coefficient (Q.mix a b) 2 = a * w + b * 1) (Eq.rec (motive := fun w _ => Q.coefficient (Q.mix a b) 2 = a * Q.coefficient (Q.tone 1) 2 + b * w) (Q.mixCoeff a b 2) (q_s7_1_ortho_1_0_0 2 1 (by decide))) (q_s7_1_ortho_1_0_1 1 2 (by decide))) ((show a * 0 + b * 1 = b from by ring))
#print axioms q_s7_2_filter_recover_0_1

-- q_s7_2_synthesis_1_0
noncomputable abbrev q_s7_2_synthesis_1_0_s2 (f g : Q.Wave) (t : Real) (he : Q.coefficient f = Q.coefficient g) (hs : Summable (Q.coefficient f)) : Summable (Q.coefficient f) → HasSum (Q.atSignal (Q.coefficient f) t) (Q.sample f t) := Q.pointwiseSeries f t
#print axioms q_s7_2_synthesis_1_0_s2
noncomputable abbrev q_s7_2_synthesis_1_0_s3 (f g : Q.Wave) (t : Real) (he : Q.coefficient f = Q.coefficient g) (hs : Summable (Q.coefficient f)) : Summable (Q.coefficient g) → HasSum (Q.atSignal (Q.coefficient g) t) (Q.sample g t) := Q.pointwiseSeries g t
#print axioms q_s7_2_synthesis_1_0_s3
noncomputable abbrev q_s7_2_synthesis_1_0_s4 (f g : Q.Wave) (t : Real) (he : Q.coefficient f = Q.coefficient g) (hs : Summable (Q.coefficient f)) : HasSum (Q.atSignal (Q.coefficient f) t) (Q.sample f t) → HasSum (Q.atSignal (Q.coefficient f) t) (Q.sample g t) → Q.sample f t = Q.sample g t := fun h k => h.unique k
#print axioms q_s7_2_synthesis_1_0_s4
theorem q_s7_2_synthesis_1_0_0 (f g : Q.Wave) (t : Real) (he : Q.coefficient f = Q.coefficient g) (hs : Summable (Q.coefficient f)) : Q.sample f t = Q.sample g t := (show HasSum (Q.atSignal (Q.coefficient f) t) (Q.sample f t) → HasSum (Q.atSignal (Q.coefficient f) t) (Q.sample g t) → Q.sample f t = Q.sample g t from fun h k => h.unique k) (Q.pointwiseSeries f t hs) (Eq.rec (motive := fun w _ => HasSum (Q.atSignal w t) (Q.sample g t)) (Q.pointwiseSeries g t (Eq.rec (motive := fun w _ => Summable w) hs he)) (q_05_symm_1_0_0 _ _ _ he))
#print axioms q_s7_2_synthesis_1_0_0

-- q_s7_2_parseval_1_0
noncomputable abbrev q_s7_2_parseval_1_0_s0  : ∀ n : Int, Q.spectralEnergy (Q.coefficient (Q.tone n)) = Q.waveEnergy (Q.tone n) := fun n => Q.parseval (Q.tone n)
#print axioms q_s7_2_parseval_1_0_s0
noncomputable abbrev q_s7_2_parseval_1_0_s1  : ∀ n : Int, Q.spectralEnergy (Q.coefficient (Q.tone n)) = 1 := Q.oneSpike
#print axioms q_s7_2_parseval_1_0_s1
noncomputable abbrev q_s7_2_parseval_1_0_s2  : Int := 0
#print axioms q_s7_2_parseval_1_0_s2
noncomputable abbrev q_s7_2_parseval_1_0_s3  : Int := 2
#print axioms q_s7_2_parseval_1_0_s3
noncomputable abbrev q_s7_2_parseval_1_0_s4  : Q.tone 0 = Q.tone 2 → False := q_s7_1_alias_2_0_0
#print axioms q_s7_2_parseval_1_0_s4
theorem q_s7_2_parseval_1_0_0  : Q.waveEnergy (Q.tone 0) = Q.waveEnergy (Q.tone 2) ∧ (Q.tone 0 = Q.tone 2 → False) := And.intro (Eq.rec (motive := fun w _ => Q.waveEnergy (Q.tone 0) = w) (Eq.rec (motive := fun w _ => w = Q.spectralEnergy (Q.coefficient (Q.tone 2))) (q_05_trans_1_0_0 _ _ _ _ (Q.oneSpike 0) (q_05_symm_1_0_0 _ _ _ (Q.oneSpike 2))) ((show ∀ n : Int, Q.spectralEnergy (Q.coefficient (Q.tone n)) = Q.waveEnergy (Q.tone n) from fun n => Q.parseval (Q.tone n)) 0)) ((show ∀ n : Int, Q.spectralEnergy (Q.coefficient (Q.tone n)) = Q.waveEnergy (Q.tone n) from fun n => Q.parseval (Q.tone n)) 2)) q_s7_1_alias_2_0_0
#print axioms q_s7_2_parseval_1_0_0

-- q_s7_2_basel_1_0
noncomputable abbrev q_s7_2_basel_1_0_s0  : Real := Q.beatHalf
#print axioms q_s7_2_basel_1_0_s0
theorem q_s7_2_basel_1_0_trial_s0  : Q.cosineSeries Q.beatHalf = Q.reciprocalSquares → False := Q.halfReverses
#print axioms q_s7_2_basel_1_0_trial_s0
noncomputable abbrev q_s7_2_basel_1_0_s1  : Real := 0
#print axioms q_s7_2_basel_1_0_s1
theorem q_s7_2_basel_1_0_trial_s1  : 0 ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries 0 = Q.reciprocalSquares ∧ Q.bernoulliTwo 0 = 1 / 6) := Q.baselZero
#print axioms q_s7_2_basel_1_0_trial_s1
noncomputable abbrev q_s7_2_basel_1_0_s2  : Real := 1
#print axioms q_s7_2_basel_1_0_s2
theorem q_s7_2_basel_1_0_trial_s2  : 1 ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries 1 = Q.reciprocalSquares ∧ Q.bernoulliTwo 1 = 1 / 6) := Q.baselOne
#print axioms q_s7_2_basel_1_0_trial_s2
theorem q_s7_2_basel_1_0_0  : ∃ t : Real, t ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries t = Q.reciprocalSquares ∧ Q.bernoulliTwo t = 1 / 6) := Exists.intro 0 ((show 0 ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries 0 = Q.reciprocalSquares ∧ Q.bernoulliTwo 0 = 1 / 6) from Q.baselZero))
#print axioms q_s7_2_basel_1_0_0
theorem q_s7_2_basel_1_0_alt_0  : ∃ t : Real, t ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries t = Q.reciprocalSquares ∧ Q.bernoulliTwo t = 1 / 6) := Exists.intro 1 ((show 1 ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries 1 = Q.reciprocalSquares ∧ Q.bernoulliTwo 1 = 1 / 6) from Q.baselOne))
#print axioms q_s7_2_basel_1_0_alt_0

-- q_s7_2_basel_2_0
noncomputable abbrev q_s7_2_basel_2_0_s0  : ∃ t : Real, t ∈ Set.Icc (0 : Real) 1 ∧ (Q.cosineSeries t = Q.reciprocalSquares ∧ Q.bernoulliTwo t = 1 / 6) := q_s7_2_basel_1_0_0
#print axioms q_s7_2_basel_2_0_s0
noncomputable abbrev q_s7_2_basel_2_0_s1  : ∀ t : Real, t ∈ Set.Icc (0 : Real) 1 → HasSum (Q.cosineSeries t) (Real.pi ^ 2 * Q.bernoulliTwo t) := Q.cosineSum
#print axioms q_s7_2_basel_2_0_s1
noncomputable abbrev q_s7_2_basel_2_0_s2  : Real.pi ^ 2 * (1 / 6) = Real.pi ^ 2 / 6 := by ring
#print axioms q_s7_2_basel_2_0_s2
theorem q_s7_2_basel_2_0_0  : HasSum Q.reciprocalSquares (Real.pi ^ 2 / 6) := Exists.elim q_s7_2_basel_1_0_0 (fun (x : Real) => fun (h : x ∈ Set.Icc (0 : Real) 1 ∧ Q.cosineSeries x = Q.reciprocalSquares ∧ Q.bernoulliTwo x = 1 / 6) => Eq.rec (motive := fun w _ => HasSum Q.reciprocalSquares w) (Eq.rec (motive := fun w _ => HasSum Q.reciprocalSquares (Real.pi ^ 2 * w)) (Eq.rec (motive := fun w _ => HasSum w (Real.pi ^ 2 * Q.bernoulliTwo x)) (Q.cosineSum x (q_03_project_1_0_0 _ _ h)) (q_03_project_1_0_0 _ _ (q_03_project_right_0_0 _ _ h))) (q_03_project_right_0_0 _ _ (q_03_project_right_0_0 _ _ h))) ((show Real.pi ^ 2 * (1 / 6) = Real.pi ^ 2 / 6 from by ring)))
#print axioms q_s7_2_basel_2_0_0

-- q_s7_3_zero_1_0
noncomputable abbrev q_s7_3_zero_1_0_s2 (f g : Real → Complex) (hne : Q.lineIntegral f = Q.lineIntegral g → False) (hi : MeasureTheory.Integrable f ∧ MeasureTheory.Integrable g) : ∀ u : Real → Complex, MeasureTheory.Integrable u → Q.transform u 0 = Q.lineIntegral u := fun u _ => Q.average u
#print axioms q_s7_3_zero_1_0_s2
noncomputable abbrev q_s7_3_zero_1_0_s3 (f g : Real → Complex) (hne : Q.lineIntegral f = Q.lineIntegral g → False) (hi : MeasureTheory.Integrable f ∧ MeasureTheory.Integrable g) : Real → Complex := f
#print axioms q_s7_3_zero_1_0_s3
noncomputable abbrev q_s7_3_zero_1_0_s4 (f g : Real → Complex) (hne : Q.lineIntegral f = Q.lineIntegral g → False) (hi : MeasureTheory.Integrable f ∧ MeasureTheory.Integrable g) : Real → Complex := g
#print axioms q_s7_3_zero_1_0_s4
theorem q_s7_3_zero_1_0_0 (f g : Real → Complex) (hne : Q.lineIntegral f = Q.lineIntegral g → False) (hi : MeasureTheory.Integrable f ∧ MeasureTheory.Integrable g) : Q.transform f = Q.transform g → False := fun (h : Q.transform f = Q.transform g) => hne (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => w 0 = Q.lineIntegral f) ((show ∀ u : Real → Complex, MeasureTheory.Integrable u → Q.transform u 0 = Q.lineIntegral u from fun u _ => Q.average u) f (q_03_project_1_0_0 _ _ hi)) h)) ((show ∀ u : Real → Complex, MeasureTheory.Integrable u → Q.transform u 0 = Q.lineIntegral u from fun u _ => Q.average u) g (q_03_project_right_0_0 _ _ hi)))
#print axioms q_s7_3_zero_1_0_0

-- q_s7_3_convolution_1_0
noncomputable abbrev q_s7_3_convolution_1_0_s3 (f g : Real → Complex) (t : Real) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (ht : Q.transform g t = 0) : MeasureTheory.Integrable f → MeasureTheory.Integrable g → Q.transform (Q.convolution f g) t = Q.transform f t * Q.transform g t := Q.convolved f g t
#print axioms q_s7_3_convolution_1_0_s3
noncomputable abbrev q_s7_3_convolution_1_0_s4 (f g : Real → Complex) (t : Real) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (ht : Q.transform g t = 0) : Q.transform f t * 0 = 0 := mul_zero _
#print axioms q_s7_3_convolution_1_0_s4
theorem q_s7_3_convolution_1_0_0 (f g : Real → Complex) (t : Real) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (ht : Q.transform g t = 0) : Q.transform (Q.convolution f g) t = 0 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.transform (Q.convolution f g) t = Q.transform f t * w) (Q.convolved f g t hf hg) ht) (mul_zero _)
#print axioms q_s7_3_convolution_1_0_0

-- q_s7_3_inverse_1_0
noncomputable abbrev q_s7_3_inverse_1_0_s4 (f g : Real → Complex) (hf : Continuous f ∧ MeasureTheory.Integrable f) (hg : Continuous g ∧ MeasureTheory.Integrable g) (he : Q.transform f = Q.transform g) (hi : MeasureTheory.Integrable (Q.transform f)) : ∀ u : Real → Complex, Continuous u → MeasureTheory.Integrable u → MeasureTheory.Integrable (Q.transform u) → Q.inverseF (Q.transform u) = u := Q.recover
#print axioms q_s7_3_inverse_1_0_s4
noncomputable abbrev q_s7_3_inverse_1_0_s5 (f g : Real → Complex) (hf : Continuous f ∧ MeasureTheory.Integrable f) (hg : Continuous g ∧ MeasureTheory.Integrable g) (he : Q.transform f = Q.transform g) (hi : MeasureTheory.Integrable (Q.transform f)) : Real → Complex := f
#print axioms q_s7_3_inverse_1_0_s5
noncomputable abbrev q_s7_3_inverse_1_0_s6 (f g : Real → Complex) (hf : Continuous f ∧ MeasureTheory.Integrable f) (hg : Continuous g ∧ MeasureTheory.Integrable g) (he : Q.transform f = Q.transform g) (hi : MeasureTheory.Integrable (Q.transform f)) : Real → Complex := g
#print axioms q_s7_3_inverse_1_0_s6
theorem q_s7_3_inverse_1_0_0 (f g : Real → Complex) (hf : Continuous f ∧ MeasureTheory.Integrable f) (hg : Continuous g ∧ MeasureTheory.Integrable g) (he : Q.transform f = Q.transform g) (hi : MeasureTheory.Integrable (Q.transform f)) : f = g := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (Eq.rec (motive := fun w _ => Q.inverseF w = f) (Q.recover f (q_03_project_1_0_0 _ _ hf) (q_03_project_right_0_0 _ _ hf) hi) he)) (Q.recover g (q_03_project_1_0_0 _ _ hg) (q_03_project_right_0_0 _ _ hg) (Eq.rec (motive := fun w _ => MeasureTheory.Integrable w) hi he))
#print axioms q_s7_3_inverse_1_0_0

-- q_s7_3_gaussian_1_0
noncomputable abbrev q_s7_3_gaussian_1_0_s0  : 0 < Complex.re 1 → Q.transform (Q.gaussian 1) = Q.amplitude (Q.scaleGauss 1) (Q.gaussian (Q.inverseWidth 1)) := Q.gaussianFT 1
#print axioms q_s7_3_gaussian_1_0_s0
noncomputable abbrev q_s7_3_gaussian_1_0_s1  : 0 < Complex.re 1 := by simp
#print axioms q_s7_3_gaussian_1_0_s1
noncomputable abbrev q_s7_3_gaussian_1_0_s2  : Q.inverseWidth 1 = 1 := by simp [Q.inverseWidth]
#print axioms q_s7_3_gaussian_1_0_s2
noncomputable abbrev q_s7_3_gaussian_1_0_s3  : Q.scaleGauss 1 = 1 := by simp [Q.scaleGauss]
#print axioms q_s7_3_gaussian_1_0_s3
noncomputable abbrev q_s7_3_gaussian_1_0_s4  : Q.amplitude 1 (Q.gaussian 1) = Q.gaussian 1 := by ext x; simp [Q.amplitude]
#print axioms q_s7_3_gaussian_1_0_s4
theorem q_s7_3_gaussian_1_0_0  : Q.transform (Q.gaussian 1) = Q.gaussian 1 := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.transform (Q.gaussian 1) = Q.amplitude w (Q.gaussian 1)) (Eq.rec (motive := fun w _ => Q.transform (Q.gaussian 1) = Q.amplitude (Q.scaleGauss 1) (Q.gaussian w)) (Q.gaussianFT 1 ((show 0 < Complex.re 1 from by simp))) ((show Q.inverseWidth 1 = 1 from by simp [Q.inverseWidth]))) ((show Q.scaleGauss 1 = 1 from by simp [Q.scaleGauss]))) ((show Q.amplitude 1 (Q.gaussian 1) = Q.gaussian 1 from by ext x; simp [Q.amplitude]))
#print axioms q_s7_3_gaussian_1_0_0

-- q_s7_4_periodize_1_0
noncomputable abbrev q_s7_4_periodize_1_0_s1 (f : Real → Complex) (hd : Continuous f ∧ Q.Decays f) : Continuous f → Q.Decays f → ∃ F : Q.Wave, Q.periodicSum f 0 = Q.sample F 0 ∧ Q.coefficient F = Q.samplesFT f := Q.periodicWave f
#print axioms q_s7_4_periodize_1_0_s1
noncomputable abbrev q_s7_4_periodize_1_0_s2 (f : Real → Complex) (hd : Continuous f ∧ Q.Decays f) : Q.periodicSum f 0 = Q.lattice f := Q.sumZero f
#print axioms q_s7_4_periodize_1_0_s2
noncomputable abbrev q_s7_4_periodize_1_0_s3 (f : Real → Complex) (hd : Continuous f ∧ Q.Decays f) : ∀ F : Q.Wave, Q.waveMean F = Q.coefficient F 0 := Q.meanZeroCoeff
#print axioms q_s7_4_periodize_1_0_s3
noncomputable abbrev q_s7_4_periodize_1_0_s4 (f : Real → Complex) (hd : Continuous f ∧ Q.Decays f) : ∀ F : Q.Wave, Q.coefficient F = Q.samplesFT f → Q.coefficient F 0 = Q.transform f 0 := Q.originFreq f
#print axioms q_s7_4_periodize_1_0_s4
noncomputable abbrev q_s7_4_periodize_1_0_s5 (f : Real → Complex) (hd : Continuous f ∧ Q.Decays f) : Q.transform f 0 = Q.lineIntegral f := Q.average f
#print axioms q_s7_4_periodize_1_0_s5
theorem q_s7_4_periodize_1_0_0 (f : Real → Complex) (hd : Continuous f ∧ Q.Decays f) : ∃ F : Q.Wave, Q.sample F 0 = Q.lattice f ∧ Q.waveMean F = Q.lineIntegral f := Exists.elim (Q.periodicWave f (q_03_project_1_0_0 _ _ hd) (q_03_project_right_0_0 _ _ hd)) (fun (x : Q.Wave) => fun (h : Q.periodicSum f 0 = Q.sample x 0 ∧ Q.coefficient x = Q.samplesFT f) => Exists.intro x (And.intro (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (q_03_project_1_0_0 _ _ h)) (Q.sumZero f)) (q_05_trans_1_0_0 _ _ _ _ (Q.meanZeroCoeff x) (q_05_trans_1_0_0 _ _ _ _ (Q.originFreq f x (q_03_project_right_0_0 _ _ h)) (Q.average f)))))
#print axioms q_s7_4_periodize_1_0_0

-- q_s7_4_poisson_1_0
noncomputable abbrev q_s7_4_poisson_1_0_s3 (f : Real → Complex) (hc : Continuous f) (hf : Q.Decays f) (ht : Q.Decays (Q.transform f)) : Continuous f → Q.Decays f → ∃ F : Q.Wave, Q.periodicSum f 0 = Q.sample F 0 ∧ Q.coefficient F = Q.samplesFT f := Q.periodicWave f
#print axioms q_s7_4_poisson_1_0_s3
noncomputable abbrev q_s7_4_poisson_1_0_s4 (f : Real → Complex) (hc : Continuous f) (hf : Q.Decays f) (ht : Q.Decays (Q.transform f)) : Q.Decays (Q.transform f) → Summable (Q.samplesFT f) := Q.dualSummable f
#print axioms q_s7_4_poisson_1_0_s4
noncomputable abbrev q_s7_4_poisson_1_0_s5 (f : Real → Complex) (hc : Continuous f) (hf : Q.Decays f) (ht : Q.Decays (Q.transform f)) : ∀ F : Q.Wave, Summable (Q.coefficient F) → Q.sample F 0 = Q.rebuild (Q.coefficient F) 0 := fun F h => (Q.pointwiseSeries F 0 h).tsum_eq.symm
#print axioms q_s7_4_poisson_1_0_s5
theorem q_s7_4_poisson_1_0_0 (f : Real → Complex) (hc : Continuous f) (hf : Q.Decays f) (ht : Q.Decays (Q.transform f)) : Q.periodicSum f 0 = Q.rebuild (Q.samplesFT f) 0 := Exists.elim (Q.periodicWave f hc hf) (fun (x : Q.Wave) => fun (h : Q.periodicSum f 0 = Q.sample x 0 ∧ Q.coefficient x = Q.samplesFT f) => q_05_trans_1_0_0 _ _ _ _ (q_03_project_1_0_0 _ _ h) (Eq.rec (motive := fun w _ => Q.sample x 0 = Q.rebuild w 0) ((show ∀ F : Q.Wave, Summable (Q.coefficient F) → Q.sample F 0 = Q.rebuild (Q.coefficient F) 0 from fun F h => (Q.pointwiseSeries F 0 h).tsum_eq.symm) x (Eq.rec (motive := fun w _ => Summable w) (Q.dualSummable f ht) (q_05_symm_1_0_0 _ _ _ (q_03_project_right_0_0 _ _ h)))) (q_03_project_right_0_0 _ _ h)))
#print axioms q_s7_4_poisson_1_0_0

-- q_s7_4_poisson_2_0
noncomputable abbrev q_s7_4_poisson_2_0_s2 (f : Real → Complex) (hc : Continuous f) (h : Q.Decays f ∧ Q.Decays (Q.transform f)) : Continuous f → Q.Decays f → Q.Decays (Q.transform f) → Q.periodicSum f 0 = Q.rebuild (Q.samplesFT f) 0 := q_s7_4_poisson_1_0_0 f
#print axioms q_s7_4_poisson_2_0_s2
noncomputable abbrev q_s7_4_poisson_2_0_s3 (f : Real → Complex) (hc : Continuous f) (h : Q.Decays f ∧ Q.Decays (Q.transform f)) : Q.periodicSum f 0 = Q.lattice f := Q.sumZero f
#print axioms q_s7_4_poisson_2_0_s3
noncomputable abbrev q_s7_4_poisson_2_0_s4 (f : Real → Complex) (hc : Continuous f) (h : Q.Decays f ∧ Q.Decays (Q.transform f)) : Q.rebuild (Q.samplesFT f) 0 = Q.lattice (Q.transform f) := Q.zeroRebuild f
#print axioms q_s7_4_poisson_2_0_s4
theorem q_s7_4_poisson_2_0_0 (f : Real → Complex) (hc : Continuous f) (h : Q.Decays f ∧ Q.Decays (Q.transform f)) : Q.lattice f = Q.lattice (Q.transform f) := Eq.rec (motive := fun w _ => Q.lattice f = w) (Eq.rec (motive := fun w _ => w = Q.rebuild (Q.samplesFT f) 0) (q_s7_4_poisson_1_0_0 f hc (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ h)) (Q.sumZero f)) (Q.zeroRebuild f)
#print axioms q_s7_4_poisson_2_0_0

-- q_s7_4_theta_1_0
noncomputable abbrev q_s7_4_theta_1_0_s1 (b : Complex) (h : 0 < Complex.re b) : Continuous (Q.gaussian b) := by unfold Q.gaussian; fun_prop
#print axioms q_s7_4_theta_1_0_s1
noncomputable abbrev q_s7_4_theta_1_0_s2 (b : Complex) (h : 0 < Complex.re b) : 0 < Complex.re b → Q.Decays (Q.gaussian b) ∧ Q.Decays (Q.transform (Q.gaussian b)) := fun p => ⟨Q.gaussianDecay b p,Q.dualDecay b p⟩
#print axioms q_s7_4_theta_1_0_s2
noncomputable abbrev q_s7_4_theta_1_0_s3 (b : Complex) (h : 0 < Complex.re b) : Continuous (Q.gaussian b) → Q.Decays (Q.gaussian b) ∧ Q.Decays (Q.transform (Q.gaussian b)) → Q.thetaLine b = Q.lattice (Q.transform (Q.gaussian b)) := q_s7_4_poisson_2_0_0 (Q.gaussian b)
#print axioms q_s7_4_theta_1_0_s3
noncomputable abbrev q_s7_4_theta_1_0_s4 (b : Complex) (h : 0 < Complex.re b) : 0 < Complex.re b → Q.transform (Q.gaussian b) = Q.amplitude (Q.scaleGauss b) (Q.gaussian (Q.inverseWidth b)) := Q.gaussianFT b
#print axioms q_s7_4_theta_1_0_s4
noncomputable abbrev q_s7_4_theta_1_0_s5 (b : Complex) (h : 0 < Complex.re b) : Q.lattice (Q.amplitude (Q.scaleGauss b) (Q.gaussian (Q.inverseWidth b))) = Q.scaleGauss b * Q.thetaLine (Q.inverseWidth b) := Q.scaleLattice _ _
#print axioms q_s7_4_theta_1_0_s5
theorem q_s7_4_theta_1_0_0 (b : Complex) (h : 0 < Complex.re b) : Q.thetaLine b = Q.scaleGauss b * Q.thetaLine (Q.inverseWidth b) := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.thetaLine b = Q.lattice w) (q_s7_4_poisson_2_0_0 (Q.gaussian b) ((show Continuous (Q.gaussian b) from by unfold Q.gaussian; fun_prop)) ((show 0 < Complex.re b → Q.Decays (Q.gaussian b) ∧ Q.Decays (Q.transform (Q.gaussian b)) from fun p => ⟨Q.gaussianDecay b p,Q.dualDecay b p⟩) h)) (Q.gaussianFT b h)) (Q.scaleLattice _ _)
#print axioms q_s7_4_theta_1_0_0

-- q_s7_5_gamma_1_0
noncomputable abbrev q_s7_5_gamma_1_0_s1 (s : Complex) (h : 0 < Complex.re s) : 0 < Complex.re s → 0 < Complex.re (s + 1) := fun h => by simpa using (show (0 : Real) < s.re + 1 by linarith)
#print axioms q_s7_5_gamma_1_0_s1
noncomputable abbrev q_s7_5_gamma_1_0_s2 (s : Complex) (h : 0 < Complex.re s) : ∀ z : Complex, 0 < Complex.re z → Complex.Gamma (z + 1) = z * Complex.Gamma z := Q.gammaNext
#print axioms q_s7_5_gamma_1_0_s2
noncomputable abbrev q_s7_5_gamma_1_0_s3 (s : Complex) (h : 0 < Complex.re s) : Complex := s
#print axioms q_s7_5_gamma_1_0_s3
noncomputable abbrev q_s7_5_gamma_1_0_s4 (s : Complex) (h : 0 < Complex.re s) : Complex := s + 1
#print axioms q_s7_5_gamma_1_0_s4
theorem q_s7_5_gamma_1_0_0 (s : Complex) (h : 0 < Complex.re s) : Complex.Gamma (s + 1 + 1) = (s + 1) * (s * Complex.Gamma s) := Eq.rec (motive := fun w _ => Complex.Gamma (s + 1 + 1) = (s + 1) * w) (Q.gammaNext (s + 1) ((show 0 < Complex.re s → 0 < Complex.re (s + 1) from fun h => by simpa using (show (0 : Real) < s.re + 1 by linarith)) h)) (Q.gammaNext s h)
#print axioms q_s7_5_gamma_1_0_0

-- q_s7_5_gamma_2_0
noncomputable abbrev q_s7_5_gamma_2_0_s1 (G : Complex → Complex) (h : G 1 = (1 : Complex)) : Complex := Q.zeroC
#print axioms q_s7_5_gamma_2_0_s1
noncomputable abbrev q_s7_5_gamma_2_0_s2 (G : Complex → Complex) (h : G 1 = (1 : Complex)) : Q.zeroC + 1 = 1 := zero_add _
#print axioms q_s7_5_gamma_2_0_s2
noncomputable abbrev q_s7_5_gamma_2_0_s3 (G : Complex → Complex) (h : G 1 = (1 : Complex)) : Q.zeroC * G Q.zeroC = 0 := zero_mul _
#print axioms q_s7_5_gamma_2_0_s3
noncomputable abbrev q_s7_5_gamma_2_0_s4 (G : Complex → Complex) (h : G 1 = (1 : Complex)) : (1 : Complex) = 0 → False := one_ne_zero
#print axioms q_s7_5_gamma_2_0_s4
theorem q_s7_5_gamma_2_0_0 (G : Complex → Complex) (h : G 1 = (1 : Complex)) : (∀ z : Complex, G (z + 1) = z * G z) → False := fun (h₂ : ∀ z : Complex, G (z + 1) = z * G z) => one_ne_zero (Eq.rec (motive := fun w _ => (1 : Complex) = w) (Eq.rec (motive := fun w _ => w = Q.zeroC * G Q.zeroC) (Eq.rec (motive := fun w _ => G w = Q.zeroC * G Q.zeroC) (h₂ Q.zeroC) (zero_add _)) h) (zero_mul _))
#print axioms q_s7_5_gamma_2_0_0

-- q_s7_5_beta_1_0
noncomputable abbrev q_s7_5_beta_1_0_s1 (s : Complex) (hs : 0 < Complex.re s) : 0 < Complex.re s → Complex.Gamma s * Complex.Gamma 1 = Complex.Gamma (s + 1) * Complex.betaIntegral s 1 := fun h => Complex.Gamma_mul_Gamma_eq_betaIntegral h (by simp)
#print axioms q_s7_5_beta_1_0_s1
noncomputable abbrev q_s7_5_beta_1_0_s2 (s : Complex) (hs : 0 < Complex.re s) : Complex.Gamma s * Complex.Gamma 1 = Complex.Gamma s := by simp
#print axioms q_s7_5_beta_1_0_s2
noncomputable abbrev q_s7_5_beta_1_0_s3 (s : Complex) (hs : 0 < Complex.re s) : 0 < Complex.re s → Complex.Gamma (s + 1) = s * Complex.Gamma s := Q.gammaNext s
#print axioms q_s7_5_beta_1_0_s3
noncomputable abbrev q_s7_5_beta_1_0_s4 (s : Complex) (hs : 0 < Complex.re s) : 0 < Complex.re s → Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos
#print axioms q_s7_5_beta_1_0_s4
noncomputable abbrev q_s7_5_beta_1_0_s5 (s : Complex) (hs : 0 < Complex.re s) : Complex.Gamma s ≠ 0 → Complex.Gamma s = s * Complex.Gamma s * Complex.betaIntegral s 1 → s * Complex.betaIntegral s 1 = 1 := Q.betaCancel s
#print axioms q_s7_5_beta_1_0_s5
theorem q_s7_5_beta_1_0_0 (s : Complex) (hs : 0 < Complex.re s) : s * Complex.betaIntegral s 1 = 1 := Q.betaCancel s (Complex.Gamma_ne_zero_of_re_pos hs) (Eq.rec (motive := fun w _ => Complex.Gamma s = w * Complex.betaIntegral s 1) (Eq.rec (motive := fun w _ => w = Complex.Gamma (s + 1) * Complex.betaIntegral s 1) ((show 0 < Complex.re s → Complex.Gamma s * Complex.Gamma 1 = Complex.Gamma (s + 1) * Complex.betaIntegral s 1 from fun h => Complex.Gamma_mul_Gamma_eq_betaIntegral h (by simp)) hs) ((show Complex.Gamma s * Complex.Gamma 1 = Complex.Gamma s from by simp))) (Q.gammaNext s hs))
#print axioms q_s7_5_beta_1_0_0

-- q_s7_5_mellin_1_0
noncomputable abbrev q_s7_5_mellin_1_0_s2 (a : Real) (s : Complex) (ha : 0 < a) (hs : 0 < Complex.re s) : 0 < a → mellin (Q.scaled Q.expMinus a) s = Q.mellinFactor a s * mellin Q.expMinus s := Q.mellinScale _ _ _
#print axioms q_s7_5_mellin_1_0_s2
noncomputable abbrev q_s7_5_mellin_1_0_s3 (a : Real) (s : Complex) (ha : 0 < a) (hs : 0 < Complex.re s) : mellin Q.expMinus s = Complex.GammaIntegral s := Q.expMellin s
#print axioms q_s7_5_mellin_1_0_s3
noncomputable abbrev q_s7_5_mellin_1_0_s4 (a : Real) (s : Complex) (ha : 0 < a) (hs : 0 < Complex.re s) : 0 < Complex.re s → Complex.Gamma s = Complex.GammaIntegral s := Complex.Gamma_eq_integral
#print axioms q_s7_5_mellin_1_0_s4
theorem q_s7_5_mellin_1_0_0 (a : Real) (s : Complex) (ha : 0 < a) (hs : 0 < Complex.re s) : mellin (Q.scaled Q.expMinus a) s = Q.mellinFactor a s * Complex.Gamma s := Eq.rec (motive := fun w _ => mellin (Q.scaled Q.expMinus a) s = Q.mellinFactor a s * w) (Eq.rec (motive := fun w _ => mellin (Q.scaled Q.expMinus a) s = Q.mellinFactor a s * w) (Q.mellinScale _ _ _ ha) (Q.expMellin s)) (q_05_symm_1_0_0 _ _ _ (Complex.Gamma_eq_integral hs))
#print axioms q_s7_5_mellin_1_0_0

-- q_s7_5_jacobi_1_0
noncomputable abbrev q_s7_5_jacobi_1_0_s1 (b : Complex) (hb : 0 < Complex.re b) : 0 < Complex.re b → Q.thetaLine b = Q.scaleGauss b * Q.thetaLine (Q.inverseWidth b) := q_s7_4_theta_1_0_0 b
#print axioms q_s7_5_jacobi_1_0_s1
noncomputable abbrev q_s7_5_jacobi_1_0_s2 (b : Complex) (hb : 0 < Complex.re b) : ∀ a : Complex, Q.thetaLine a = jacobiTheta (Complex.I * a) := Q.thetaVertical
#print axioms q_s7_5_jacobi_1_0_s2
noncomputable abbrev q_s7_5_jacobi_1_0_s3 (b : Complex) (hb : 0 < Complex.re b) : Complex := b
#print axioms q_s7_5_jacobi_1_0_s3
noncomputable abbrev q_s7_5_jacobi_1_0_s4 (b : Complex) (hb : 0 < Complex.re b) : Complex := Q.inverseWidth b
#print axioms q_s7_5_jacobi_1_0_s4
theorem q_s7_5_jacobi_1_0_0 (b : Complex) (hb : 0 < Complex.re b) : jacobiTheta (Complex.I * b) = Q.scaleGauss b * jacobiTheta (Complex.I * Q.inverseWidth b) := Eq.rec (motive := fun w _ => jacobiTheta (Complex.I * b) = Q.scaleGauss b * w) (Eq.rec (motive := fun w _ => w = Q.scaleGauss b * Q.thetaLine (Q.inverseWidth b)) (q_s7_4_theta_1_0_0 b hb) (Q.thetaVertical b)) (Q.thetaVertical (Q.inverseWidth b))
#print axioms q_s7_5_jacobi_1_0_0

-- q_s8_1_totient_1_0
noncomputable abbrev q_s8_1_totient_1_0_s0  : Nat := 5
#print axioms q_s8_1_totient_1_0_s0
theorem q_s8_1_totient_1_0_trial_s0  : Nat.Coprime 5 5 → False := by decide
#print axioms q_s8_1_totient_1_0_trial_s0
noncomputable abbrev q_s8_1_totient_1_0_s1  : Nat := 6
#print axioms q_s8_1_totient_1_0_s1
theorem q_s8_1_totient_1_0_trial_s1  : Nat.Coprime 6 5 := by decide
#print axioms q_s8_1_totient_1_0_trial_s1
noncomputable abbrev q_s8_1_totient_1_0_s2  : ∀ n : Nat, Nat.Coprime n 5 → Nat.totient (n * 5) = Nat.totient n * Nat.totient 5 := fun _ => Nat.totient_mul
#print axioms q_s8_1_totient_1_0_s2
noncomputable abbrev q_s8_1_totient_1_0_s3  : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
#print axioms q_s8_1_totient_1_0_s3
theorem q_s8_1_totient_1_0_0  : ∃ n : Nat, Nat.Coprime n 5 ∧ Nat.totient (n * 5) = Nat.totient n * 4 := Exists.intro 6 (And.intro ((show Nat.Coprime 6 5 from by decide)) (Eq.rec (motive := fun w _ => Nat.totient (6 * 5) = Nat.totient 6 * w) ((show ∀ n : Nat, Nat.Coprime n 5 → Nat.totient (n * 5) = Nat.totient n * Nat.totient 5 from fun _ => Nat.totient_mul) 6 ((show Nat.Coprime 6 5 from by decide))) (Nat.totient_prime (by decide))))
#print axioms q_s8_1_totient_1_0_0

-- q_s8_1_mobius_1_0
noncomputable abbrev q_s8_1_mobius_1_0_s0  : Nat := 1
#print axioms q_s8_1_mobius_1_0_s0
theorem q_s8_1_mobius_1_0_trial_s0  : Q.mu (1 * 1) = 1 := ArithmeticFunction.moebius_apply_one
#print axioms q_s8_1_mobius_1_0_trial_s0
noncomputable abbrev q_s8_1_mobius_1_0_s1  : Nat := 2
#print axioms q_s8_1_mobius_1_0_s1
theorem q_s8_1_mobius_1_0_trial_s1  : Q.mu (2 * 2) = (0 : Int) := Q.muFour
#print axioms q_s8_1_mobius_1_0_trial_s1
noncomputable abbrev q_s8_1_mobius_1_0_s2  : Q.mu 2 * Q.mu 2 = 1 := Q.muSquare
#print axioms q_s8_1_mobius_1_0_s2
theorem q_s8_1_mobius_1_0_0  : ∃ n : Nat, Q.mu (n * n) = (0 : Int) ∧ Q.mu n * Q.mu n = 1 := Exists.intro 2 (And.intro ((show Q.mu (2 * 2) = (0 : Int) from Q.muFour)) Q.muSquare)
#print axioms q_s8_1_mobius_1_0_0

-- q_s8_1_mobius_2_0
noncomputable abbrev q_s8_1_mobius_2_0_s0  : ∃ n : Nat, Q.mu (n * n) = (0 : Int) ∧ Q.mu n * Q.mu n = 1 := q_s8_1_mobius_1_0_0
#print axioms q_s8_1_mobius_2_0_s0
noncomputable abbrev q_s8_1_mobius_2_0_s1  : (0 : Int) = 1 → False := by decide
#print axioms q_s8_1_mobius_2_0_s1
theorem q_s8_1_mobius_2_0_0  : (∀ m : Nat, ∀ n : Nat, Q.mu (m * n) = Q.mu m * Q.mu n) → False := fun (h : ∀ m : Nat, ∀ n : Nat, Q.mu (m * n) = Q.mu m * Q.mu n) => Exists.elim q_s8_1_mobius_1_0_0 (fun (x₂ : Nat) => fun (h₂ : Q.mu (x₂ * x₂) = (0 : Int) ∧ Q.mu x₂ * Q.mu x₂ = 1) => (show (0 : Int) = 1 → False from by decide) (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (q_03_project_1_0_0 _ _ h₂)) (q_05_trans_1_0_0 _ _ _ _ (h x₂ x₂) (q_03_project_right_0_0 _ _ h₂))))
#print axioms q_s8_1_mobius_2_0_0

-- q_s8_1_weight_1_0
noncomputable abbrev q_s8_1_weight_1_0_s0  : Nat := 0
#print axioms q_s8_1_weight_1_0_s0
theorem q_s8_1_weight_1_0_trial_s0  : 2 ^ 0 = 1 := by decide
#print axioms q_s8_1_weight_1_0_trial_s0
noncomputable abbrev q_s8_1_weight_1_0_s1  : Nat := 3
#print axioms q_s8_1_weight_1_0_s1
theorem q_s8_1_weight_1_0_trial_s1  : 8 = 2 ^ 3 ∧ 3 ≠ 0 := by decide
#print axioms q_s8_1_weight_1_0_trial_s1
noncomputable abbrev q_s8_1_weight_1_0_s2  : ∀ k : Nat, k ≠ 0 → Q.mangoldt (2 ^ k) = Q.mangoldt 2 := Q.primePowerWeight 2
#print axioms q_s8_1_weight_1_0_s2
noncomputable abbrev q_s8_1_weight_1_0_s3  : Q.mangoldt 2 = Real.log 2 := Q.primeWeight 2 Nat.prime_two
#print axioms q_s8_1_weight_1_0_s3
theorem q_s8_1_weight_1_0_0  : ∃ k : Nat, 8 = 2 ^ k ∧ Q.mangoldt 8 = Real.log 2 := Exists.intro 3 (And.intro (q_03_project_1_0_0 _ _ ((show 8 = 2 ^ 3 ∧ 3 ≠ 0 from by decide))) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.mangoldt w = Q.mangoldt 2) (Q.primePowerWeight 2 3 (q_03_project_right_0_0 _ _ ((show 8 = 2 ^ 3 ∧ 3 ≠ 0 from by decide)))) (q_05_symm_1_0_0 _ _ _ (q_03_project_1_0_0 _ _ ((show 8 = 2 ^ 3 ∧ 3 ≠ 0 from by decide))))) (Q.primeWeight 2 Nat.prime_two)))
#print axioms q_s8_1_weight_1_0_0

-- q_s8_1_invert_unique_0
noncomputable abbrev q_s8_1_invert_unique_0_s0 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : ArithmeticFunction.vonMangoldt * Q.divisorOne = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
#print axioms q_s8_1_invert_unique_0_s0
noncomputable abbrev q_s8_1_invert_unique_0_s1 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : ArithmeticFunction.vonMangoldt * Q.divisorOne * Q.mobiusReal = ArithmeticFunction.vonMangoldt * (Q.divisorOne * Q.mobiusReal) := mul_assoc _ _ _
#print axioms q_s8_1_invert_unique_0_s1
noncomputable abbrev q_s8_1_invert_unique_0_s2 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : Q.divisorOne * Q.mobiusReal = Q.deltaDiv := ArithmeticFunction.coe_zeta_mul_coe_moebius
#print axioms q_s8_1_invert_unique_0_s2
noncomputable abbrev q_s8_1_invert_unique_0_s3 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : ArithmeticFunction.vonMangoldt * Q.deltaDiv = ArithmeticFunction.vonMangoldt := mul_one _
#print axioms q_s8_1_invert_unique_0_s3
noncomputable abbrev q_s8_1_invert_unique_0_s5 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : f * Q.divisorOne * Q.mobiusReal = f * (Q.divisorOne * Q.mobiusReal) := mul_assoc _ _ _
#print axioms q_s8_1_invert_unique_0_s5
noncomputable abbrev q_s8_1_invert_unique_0_s6 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : f * Q.deltaDiv = f := mul_one _
#print axioms q_s8_1_invert_unique_0_s6
theorem q_s8_1_invert_unique_0_0 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : ArithmeticFunction.log * Q.mobiusReal = ArithmeticFunction.vonMangoldt := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => ArithmeticFunction.log * Q.mobiusReal = ArithmeticFunction.vonMangoldt * w) (Eq.rec (motive := fun w _ => w * Q.mobiusReal = ArithmeticFunction.vonMangoldt * (Q.divisorOne * Q.mobiusReal)) (mul_assoc _ _ _) ArithmeticFunction.vonMangoldt_mul_zeta) ArithmeticFunction.coe_zeta_mul_coe_moebius) (mul_one _)
#print axioms q_s8_1_invert_unique_0_0
theorem q_s8_1_invert_unique_0_1 (f : ArithmeticFunction Real) (hf : f * Q.divisorOne = ArithmeticFunction.log) : f = ArithmeticFunction.vonMangoldt := q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => ArithmeticFunction.log * Q.mobiusReal = f * w) (Eq.rec (motive := fun w _ => w * Q.mobiusReal = f * (Q.divisorOne * Q.mobiusReal)) (mul_assoc _ _ _) hf) ArithmeticFunction.coe_zeta_mul_coe_moebius) (mul_one _))) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => ArithmeticFunction.log * Q.mobiusReal = ArithmeticFunction.vonMangoldt * w) (Eq.rec (motive := fun w _ => w * Q.mobiusReal = ArithmeticFunction.vonMangoldt * (Q.divisorOne * Q.mobiusReal)) (mul_assoc _ _ _) ArithmeticFunction.vonMangoldt_mul_zeta) ArithmeticFunction.coe_zeta_mul_coe_moebius) (mul_one _))
#print axioms q_s8_1_invert_unique_0_1

-- q_s8_2_term_1_0
noncomputable abbrev q_s8_2_term_1_0_s0  : Nat := 0
#print axioms q_s8_2_term_1_0_s0
theorem q_s8_2_term_1_0_trial_s0  : Q.dirTerm Q.unitSeq 2 0 = 0 := by simp [Q.dirTerm,LSeries.term_def]
#print axioms q_s8_2_term_1_0_trial_s0
noncomputable abbrev q_s8_2_term_1_0_s1  : Nat := 2
#print axioms q_s8_2_term_1_0_s1
theorem q_s8_2_term_1_0_trial_s1  : 2 ≠ 0 ∧ Q.termWeight 2 2 = 4 := by norm_num [Q.termWeight, Complex.cpow_ofNat]
#print axioms q_s8_2_term_1_0_trial_s1
noncomputable abbrev q_s8_2_term_1_0_s2  : ∀ n : Nat, n ≠ 0 → Q.dirTerm Q.unitSeq 2 n = 1 / Q.termWeight n 2 := Q.unitTerm 2
#print axioms q_s8_2_term_1_0_s2
theorem q_s8_2_term_1_0_0  : ∃ n : Nat, n ≠ 0 ∧ Q.dirTerm Q.unitSeq 2 n = 1 / 4 := Exists.intro 2 (And.intro (q_03_project_1_0_0 _ _ ((show 2 ≠ 0 ∧ Q.termWeight 2 2 = 4 from by norm_num [Q.termWeight, Complex.cpow_ofNat]))) (Eq.rec (motive := fun w _ => Q.dirTerm Q.unitSeq 2 2 = 1 / w) (Q.unitTerm 2 2 (q_03_project_1_0_0 _ _ ((show 2 ≠ 0 ∧ Q.termWeight 2 2 = 4 from by norm_num [Q.termWeight, Complex.cpow_ofNat])))) (q_03_project_right_0_0 _ _ ((show 2 ≠ 0 ∧ Q.termWeight 2 2 = 4 from by norm_num [Q.termWeight, Complex.cpow_ofNat])))))
#print axioms q_s8_2_term_1_0_0

-- q_s8_2_boundary_1_0
noncomputable abbrev q_s8_2_boundary_1_0_s0  : Complex := 1
#print axioms q_s8_2_boundary_1_0_s0
theorem q_s8_2_boundary_1_0_trial_s0  : Complex.re 1 = 1 := by simp
#print axioms q_s8_2_boundary_1_0_trial_s0
noncomputable abbrev q_s8_2_boundary_1_0_s1  : Complex := 2
#print axioms q_s8_2_boundary_1_0_s1
theorem q_s8_2_boundary_1_0_trial_s1  : 1 < Complex.re 2 ∧ Complex.re 2 < 3 := by norm_num
#print axioms q_s8_2_boundary_1_0_trial_s1
noncomputable abbrev q_s8_2_boundary_1_0_s2  : Complex := 3
#print axioms q_s8_2_boundary_1_0_s2
theorem q_s8_2_boundary_1_0_trial_s2  : 1 < Complex.re 3 := by norm_num
#print axioms q_s8_2_boundary_1_0_trial_s2
noncomputable abbrev q_s8_2_boundary_1_0_s3  : ∀ z : Complex, 1 < Complex.re z → LSeriesSummable Q.unitSeq z := fun _ => LSeriesSummable_one_iff.mpr
#print axioms q_s8_2_boundary_1_0_s3
theorem q_s8_2_boundary_1_0_0  : ∃ s : Complex, Complex.re s < 3 ∧ LSeriesSummable Q.unitSeq s := Exists.intro 2 (And.intro (q_03_project_right_0_0 _ _ ((show 1 < Complex.re 2 ∧ Complex.re 2 < 3 from by norm_num))) ((show ∀ z : Complex, 1 < Complex.re z → LSeriesSummable Q.unitSeq z from fun _ => LSeriesSummable_one_iff.mpr) 2 (q_03_project_1_0_0 _ _ ((show 1 < Complex.re 2 ∧ Complex.re 2 < 3 from by norm_num)))))
#print axioms q_s8_2_boundary_1_0_0

-- q_s8_2_boundary_2_0
noncomputable abbrev q_s8_2_boundary_2_0_s0  : LSeriesSummable Q.unitSeq 1 → 1 < Complex.re 1 := LSeriesSummable_one_iff.mp
#print axioms q_s8_2_boundary_2_0_s0
noncomputable abbrev q_s8_2_boundary_2_0_s1  : 1 < (1 : Real) → False := lt_irrefl _
#print axioms q_s8_2_boundary_2_0_s1
noncomputable abbrev q_s8_2_boundary_2_0_s2  : Complex.re 1 = (1 : Real) := rfl
#print axioms q_s8_2_boundary_2_0_s2
theorem q_s8_2_boundary_2_0_0  : LSeriesSummable Q.unitSeq 1 → False := fun (h : LSeriesSummable Q.unitSeq 1) => lt_irrefl _ (Eq.rec (motive := fun w _ => 1 < w) (LSeriesSummable_one_iff.mp h) rfl)
#print axioms q_s8_2_boundary_2_0_0

-- q_s8_2_product_1_0
noncomputable abbrev q_s8_2_product_1_0_s4 (f g : Nat → Complex) (a b c : Complex) (ha : LSeriesSummable f a) (hb : LSeriesSummable g b) (hac : Complex.re a ≤ Complex.re c) (hbc : Complex.re b ≤ Complex.re c) : Complex.re a ≤ Complex.re c → LSeriesSummable f a → LSeriesSummable f c := LSeriesSummable.of_re_le_re
#print axioms q_s8_2_product_1_0_s4
noncomputable abbrev q_s8_2_product_1_0_s5 (f g : Nat → Complex) (a b c : Complex) (ha : LSeriesSummable f a) (hb : LSeriesSummable g b) (hac : Complex.re a ≤ Complex.re c) (hbc : Complex.re b ≤ Complex.re c) : Complex.re b ≤ Complex.re c → LSeriesSummable g b → LSeriesSummable g c := LSeriesSummable.of_re_le_re
#print axioms q_s8_2_product_1_0_s5
noncomputable abbrev q_s8_2_product_1_0_s6 (f g : Nat → Complex) (a b c : Complex) (ha : LSeriesSummable f a) (hb : LSeriesSummable g b) (hac : Complex.re a ≤ Complex.re c) (hbc : Complex.re b ≤ Complex.re c) : LSeriesSummable f c → LSeriesSummable g c → LSeries (LSeries.convolution f g) c = LSeries f c * LSeries g c := Q.lprod c f g
#print axioms q_s8_2_product_1_0_s6
theorem q_s8_2_product_1_0_0 (f g : Nat → Complex) (a b c : Complex) (ha : LSeriesSummable f a) (hb : LSeriesSummable g b) (hac : Complex.re a ≤ Complex.re c) (hbc : Complex.re b ≤ Complex.re c) : LSeries (LSeries.convolution f g) c = LSeries f c * LSeries g c := Q.lprod c f g (LSeriesSummable.of_re_le_re hac ha) (LSeriesSummable.of_re_le_re hbc hb)
#print axioms q_s8_2_product_1_0_0

-- q_s8_3_primes_1_0
noncomputable abbrev q_s8_3_primes_1_0_s0  : Summable Q.primeRecip → ∃ k : Nat, Q.blockSum k < 1 / 2 := Q.smallBlock
#print axioms q_s8_3_primes_1_0_s0
noncomputable abbrev q_s8_3_primes_1_0_s1  : ∀ k : Nat, 1 / 2 ≤ Q.blockSum k := Q.bigBlock
#print axioms q_s8_3_primes_1_0_s1
noncomputable abbrev q_s8_3_primes_1_0_s2  : ∀ k : Nat, Q.blockSum k < 1 / 2 → 1 / 2 ≤ Q.blockSum k → False := fun _ => not_le_of_gt
#print axioms q_s8_3_primes_1_0_s2
theorem q_s8_3_primes_1_0_0  : Summable Q.primeRecip → False := fun (h : Summable Q.primeRecip) => Exists.elim (Q.smallBlock h) (fun (x₂ : Nat) => fun (h₂ : Q.blockSum x₂ < 1 / 2) => (show ∀ k : Nat, Q.blockSum k < 1 / 2 → 1 / 2 ≤ Q.blockSum k → False from fun _ => not_le_of_gt) x₂ h₂ (Q.bigBlock x₂))
#print axioms q_s8_3_primes_1_0_0

-- q_s8_3_factors_1_0
noncomputable abbrev q_s8_3_factors_1_0_s1 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.zWeights s 0 = 0 ∧ Q.zWeights s 1 = 1 := Q.weightNormal s
#print axioms q_s8_3_factors_1_0_s1
noncomputable abbrev q_s8_3_factors_1_0_s2 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.multNat (Q.zWeights s) := Q.weightMult s
#print axioms q_s8_3_factors_1_0_s2
noncomputable abbrev q_s8_3_factors_1_0_s3 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.absNat (Q.zWeights s) := Q.weightAbs s
#print axioms q_s8_3_factors_1_0_s3
noncomputable abbrev q_s8_3_factors_1_0_s4 (s : Complex) (hs : 1 < Complex.re s) : (Q.zWeights s 0 = 0 ∧ Q.zWeights s 1 = 1) → Q.multNat (Q.zWeights s) → Q.absNat (Q.zWeights s) → HasProd (Q.primeFactorsOf (Q.zWeights s)) (Q.totalNat (Q.zWeights s)) := Q.generalProduct (Q.zWeights s)
#print axioms q_s8_3_factors_1_0_s4
theorem q_s8_3_factors_1_0_0 (s : Complex) (hs : 1 < Complex.re s) : HasProd (Q.primeFactorsOf (Q.zWeights s)) (Q.totalNat (Q.zWeights s)) := Q.generalProduct (Q.zWeights s) (Q.weightNormal s hs) (Q.weightMult s hs) (Q.weightAbs s hs)
#print axioms q_s8_3_factors_1_0_0

-- q_s8_3_euler_1_0
noncomputable abbrev q_s8_3_euler_1_0_s1 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → HasProd (Q.primeFactorsOf (Q.zWeights s)) (Q.totalNat (Q.zWeights s)) := q_s8_3_factors_1_0_0 s
#print axioms q_s8_3_euler_1_0_s1
noncomputable abbrev q_s8_3_euler_1_0_s2 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.absNat (Q.zWeights s) := Q.weightAbs s
#print axioms q_s8_3_euler_1_0_s2
noncomputable abbrev q_s8_3_euler_1_0_s3 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.absNat (Q.zWeights s) → Q.geometricFactors s = Q.primeFactorsOf (Q.zWeights s) := Q.weightGeom s
#print axioms q_s8_3_euler_1_0_s3
noncomputable abbrev q_s8_3_euler_1_0_s4 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.totalNat (Q.zWeights s) = riemannZeta s := Q.weightTotal s
#print axioms q_s8_3_euler_1_0_s4
theorem q_s8_3_euler_1_0_0 (s : Complex) (hs : 1 < Complex.re s) : HasProd (Q.geometricFactors s) (riemannZeta s) := Eq.rec (motive := fun w _ => HasProd (Q.geometricFactors s) w) (Eq.rec (motive := fun w _ => HasProd w (Q.totalNat (Q.zWeights s))) (q_s8_3_factors_1_0_0 s hs) (q_05_symm_1_0_0 _ _ _ (Q.weightGeom s hs (Q.weightAbs s hs)))) (Q.weightTotal s hs)
#print axioms q_s8_3_euler_1_0_0

-- q_s8_4_inverse_1_0
noncomputable abbrev q_s8_4_inverse_1_0_s1 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → LSeries Q.unitSeq s * LSeries Q.muSeq s = 1 := LSeries_one_mul_Lseries_moebius
#print axioms q_s8_4_inverse_1_0_s1
noncomputable abbrev q_s8_4_inverse_1_0_s2 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → LSeries Q.unitSeq s = riemannZeta s := LSeries_one_eq_riemannZeta
#print axioms q_s8_4_inverse_1_0_s2
noncomputable abbrev q_s8_4_inverse_1_0_s3 (s : Complex) (hs : 1 < Complex.re s) : 0 * LSeries Q.muSeq s = 1 → False := by simp
#print axioms q_s8_4_inverse_1_0_s3
theorem q_s8_4_inverse_1_0_0 (s : Complex) (hs : 1 < Complex.re s) : riemannZeta s = 0 → False := fun (h : riemannZeta s = 0) => (show 0 * LSeries Q.muSeq s = 1 → False from by simp) (Eq.rec (motive := fun w _ => w * LSeries Q.muSeq s = 1) (Eq.rec (motive := fun w _ => w * LSeries Q.muSeq s = 1) (LSeries_one_mul_Lseries_moebius hs) (LSeries_one_eq_riemannZeta hs)) h)
#print axioms q_s8_4_inverse_1_0_0

-- q_s8_4_continue_1_0
noncomputable abbrev q_s8_4_continue_1_0_s0  : Complex := 1
#print axioms q_s8_4_continue_1_0_s0
theorem q_s8_4_continue_1_0_trial_s0  : Complex.re 1 ≤ 1 := by simp
#print axioms q_s8_4_continue_1_0_trial_s0
noncomputable abbrev q_s8_4_continue_1_0_s1  : Complex := 0
#print axioms q_s8_4_continue_1_0_s1
theorem q_s8_4_continue_1_0_trial_s1  : Complex.re 0 ≤ 1 ∧ Q.offPole 0 := by simp [Q.offPole]
#print axioms q_s8_4_continue_1_0_trial_s1
noncomputable abbrev q_s8_4_continue_1_0_s2  : ∀ s : Complex, Complex.re s ≤ 1 → LSeriesSummable Q.unitSeq s → False := fun _ h a => (not_lt_of_ge h) (LSeriesSummable_one_iff.mp a)
#print axioms q_s8_4_continue_1_0_s2
noncomputable abbrev q_s8_4_continue_1_0_s3  : ∀ s : Complex, Q.offPole s → AnalyticAt Complex riemannZeta s := fun _ h => analyticOn_riemannZeta _ h
#print axioms q_s8_4_continue_1_0_s3
noncomputable abbrev q_s8_4_continue_1_0_s4  : riemannZeta 0 = Q.halfNeg := riemannZeta_zero
#print axioms q_s8_4_continue_1_0_s4
theorem q_s8_4_continue_1_0_0  : ∃ s : Complex, (LSeriesSummable Q.unitSeq s → False) ∧ (AnalyticAt Complex riemannZeta s ∧ riemannZeta s = Q.halfNeg) := Exists.intro 0 (And.intro ((show ∀ s : Complex, Complex.re s ≤ 1 → LSeriesSummable Q.unitSeq s → False from fun _ h a => (not_lt_of_ge h) (LSeriesSummable_one_iff.mp a)) 0 (q_03_project_1_0_0 _ _ ((show Complex.re 0 ≤ 1 ∧ Q.offPole 0 from by simp [Q.offPole])))) (And.intro ((show ∀ s : Complex, Q.offPole s → AnalyticAt Complex riemannZeta s from fun _ h => analyticOn_riemannZeta _ h) 0 (q_03_project_right_0_0 _ _ ((show Complex.re 0 ≤ 1 ∧ Q.offPole 0 from by simp [Q.offPole])))) riemannZeta_zero))
#print axioms q_s8_4_continue_1_0_0

-- q_s8_4_pole_1_0
noncomputable abbrev q_s8_4_pole_1_0_s0  : ∀ a : Complex, Q.zetaLimit a → Q.poleLimit 0 := Q.finitePole
#print axioms q_s8_4_pole_1_0_s0
noncomputable abbrev q_s8_4_pole_1_0_s1  : Q.poleLimit 1 := riemannZeta_residue_one
#print axioms q_s8_4_pole_1_0_s1
noncomputable abbrev q_s8_4_pole_1_0_s2  : Q.poleLimit 0 → Q.poleLimit 1 → False := Q.poleClash
#print axioms q_s8_4_pole_1_0_s2
theorem q_s8_4_pole_1_0_0  : ∀ a : Complex, Q.zetaLimit a → False := fun (x : Complex) => fun (h : Q.zetaLimit x) => Q.poleClash (Q.finitePole x h) riemannZeta_residue_one
#print axioms q_s8_4_pole_1_0_0

-- q_s8_4_two_limit_0
noncomputable abbrev q_s8_4_two_limit_0_s0 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : 1 < Complex.re 2 → HasProd (Q.geometricFactors 2) (riemannZeta 2) := q_s8_3_euler_1_0_0 2
#print axioms q_s8_4_two_limit_0_s0
noncomputable abbrev q_s8_4_two_limit_0_s1 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : 1 < Complex.re 2 := by norm_num
#print axioms q_s8_4_two_limit_0_s1
noncomputable abbrev q_s8_4_two_limit_0_s2 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : HasSum Q.reciprocalSquares (Real.pi ^ 2 / 6) := q_s7_2_basel_2_0_0
#print axioms q_s8_4_two_limit_0_s2
noncomputable abbrev q_s8_4_two_limit_0_s3 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : HasSum Q.reciprocalSquares (Real.pi ^ 2 / 6) → riemannZeta 2 = Q.piSquaredSix := Q.baselZeta
#print axioms q_s8_4_two_limit_0_s3
noncomputable abbrev q_s8_4_two_limit_0_s5 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : HasProd (Q.geometricFactors 2) z → HasProd (Q.geometricFactors 2) (riemannZeta 2) → z = riemannZeta 2 := HasProd.unique
#print axioms q_s8_4_two_limit_0_s5
theorem q_s8_4_two_limit_0_0 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : HasProd (Q.geometricFactors 2) Q.piSquaredSix := Eq.rec (motive := fun w _ => HasProd (Q.geometricFactors 2) w) (q_s8_3_euler_1_0_0 2 ((show 1 < Complex.re 2 from by norm_num))) (Q.baselZeta q_s7_2_basel_2_0_0)
#print axioms q_s8_4_two_limit_0_0
theorem q_s8_4_two_limit_0_1 (z : Complex) (hz : HasProd (Q.geometricFactors 2) z) : z = Q.piSquaredSix := q_05_trans_1_0_0 _ _ _ _ (HasProd.unique hz (q_s8_3_euler_1_0_0 2 ((show 1 < Complex.re 2 from by norm_num)))) (Q.baselZeta q_s7_2_basel_2_0_0)
#print axioms q_s8_4_two_limit_0_1

-- q_s8_5_character_1_0
noncomputable abbrev q_s8_5_character_1_0_s0 (c : DirichletCharacter Complex 4) : Nat := 2
#print axioms q_s8_5_character_1_0_s0
theorem q_s8_5_character_1_0_trial_s0 (c : DirichletCharacter Complex 4) : Q.charSeq c 2 = 0 := Q.charTwo c
#print axioms q_s8_5_character_1_0_trial_s0
noncomputable abbrev q_s8_5_character_1_0_s1 (c : DirichletCharacter Complex 4) : Nat := 5
#print axioms q_s8_5_character_1_0_s1
theorem q_s8_5_character_1_0_trial_s1 (c : DirichletCharacter Complex 4) : 1 < 5 ∧ Q.charSeq c 5 = 1 := And.intro (by decide) (Q.charFive c)
#print axioms q_s8_5_character_1_0_trial_s1
theorem q_s8_5_character_1_0_0 (c : DirichletCharacter Complex 4) : ∃ n : Nat, 1 < n ∧ Q.charSeq c n = 1 := Exists.intro 5 ((show 1 < 5 ∧ Q.charSeq c 5 = 1 from And.intro (by decide) (Q.charFive c)))
#print axioms q_s8_5_character_1_0_0

-- q_s8_5_character_even_0
noncomputable abbrev q_s8_5_character_even_0_s0 (c : DirichletCharacter Complex 4) : Nat := 2
#print axioms q_s8_5_character_even_0_s0
theorem q_s8_5_character_even_0_trial_s0 (c : DirichletCharacter Complex 4) : Q.charSeq c 2 = 0 := Q.charTwo c
#print axioms q_s8_5_character_even_0_trial_s0
noncomputable abbrev q_s8_5_character_even_0_s1 (c : DirichletCharacter Complex 4) : Nat := 5
#print axioms q_s8_5_character_even_0_s1
theorem q_s8_5_character_even_0_trial_s1 (c : DirichletCharacter Complex 4) : 1 < 5 ∧ Q.charSeq c 5 = 1 := And.intro (by decide) (Q.charFive c)
#print axioms q_s8_5_character_even_0_trial_s1
noncomputable abbrev q_s8_5_character_even_0_s2 (c : DirichletCharacter Complex 4) : ∀ n : Nat, Q.charSeq c (2 * n) = Q.charSeq c 2 * Q.charSeq c n := by intro n; unfold Q.charSeq; rw [Nat.cast_mul, map_mul]
#print axioms q_s8_5_character_even_0_s2
noncomputable abbrev q_s8_5_character_even_0_s3 (c : DirichletCharacter Complex 4) : ∀ n : Nat, 0 * Q.charSeq c n = 0 := fun n => zero_mul (Q.charSeq c n)
#print axioms q_s8_5_character_even_0_s3
theorem q_s8_5_character_even_0_0 (c : DirichletCharacter Complex 4) : ∀ n : Nat, Q.charSeq c (2 * n) = 0 := fun (x : Nat) => q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.charSeq c (2 * x) = w * Q.charSeq c x) ((show ∀ n : Nat, Q.charSeq c (2 * n) = Q.charSeq c 2 * Q.charSeq c n from by intro n; unfold Q.charSeq; rw [Nat.cast_mul, map_mul]) x) ((show Q.charSeq c 2 = 0 from Q.charTwo c))) ((show ∀ n : Nat, 0 * Q.charSeq c n = 0 from fun n => zero_mul (Q.charSeq c n)) x)
#print axioms q_s8_5_character_even_0_0

-- q_s8_5_twist_1_0
noncomputable abbrev q_s8_5_twist_1_0_s1 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → HasProd (Q.charFactor c s) (LSeries (Q.charSeq c) s) := DirichletCharacter.LSeries_eulerProduct_hasProd c
#print axioms q_s8_5_twist_1_0_s1
noncomputable abbrev q_s8_5_twist_1_0_s2 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → DirichletCharacter.LFunction c s = LSeries (Q.charSeq c) s := DirichletCharacter.LFunction_eq_LSeries c
#print axioms q_s8_5_twist_1_0_s2
noncomputable abbrev q_s8_5_twist_1_0_s3 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → LSeries (Q.charSeq c) s ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re c
#print axioms q_s8_5_twist_1_0_s3
theorem q_s8_5_twist_1_0_0 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (s : Complex) (hs : 1 < Complex.re s) : HasProd (Q.charFactor c s) (DirichletCharacter.LFunction c s) ∧ DirichletCharacter.LFunction c s ≠ 0 := And.intro (Eq.rec (motive := fun w _ => HasProd (Q.charFactor c s) w) (DirichletCharacter.LSeries_eulerProduct_hasProd c hs) (q_05_symm_1_0_0 _ _ _ (DirichletCharacter.LFunction_eq_LSeries c hs))) (Eq.rec (motive := fun w _ => w ≠ 0) (DirichletCharacter.LSeries_ne_zero_of_one_lt_re c hs) (q_05_symm_1_0_0 _ _ _ (DirichletCharacter.LFunction_eq_LSeries c hs)))
#print axioms q_s8_5_twist_1_0_0

-- q_s8_5_twist_2_0
noncomputable abbrev q_s8_5_twist_2_0_s1 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (hc : c ≠ 1) : 1 ≤ Complex.re 1 := by simp
#print axioms q_s8_5_twist_2_0_s1
noncomputable abbrev q_s8_5_twist_2_0_s2 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (hc : c ≠ 1) : (c ≠ 1 ∨ Q.offPole 1) → 1 ≤ Complex.re 1 → DirichletCharacter.LFunction c 1 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re c (s := 1)
#print axioms q_s8_5_twist_2_0_s2
theorem q_s8_5_twist_2_0_0 (q : Nat) [NeZero q] (c : DirichletCharacter Complex q) (hc : c ≠ 1) : DirichletCharacter.LFunction c 1 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re c (s := 1) (Or.inl hc) ((show 1 ≤ Complex.re 1 from by simp))
#print axioms q_s8_5_twist_2_0_0

-- q_s8_5_progression_1_0
noncomputable abbrev q_s8_5_progression_1_0_s2 (q a : Nat) (hq : q ≠ 0) (ha : Nat.Coprime a q) : q ≠ 0 → Nat.Coprime a q → Summable (Q.progressionWeight q a) → False := Q.classDiverges q a
#print axioms q_s8_5_progression_1_0_s2
noncomputable abbrev q_s8_5_progression_1_0_s3 (q a : Nat) (hq : q ≠ 0) (ha : Nat.Coprime a q) : Set.Finite (Q.inAP q a) → Summable (Q.progressionWeight q a) := Q.finiteClass q a
#print axioms q_s8_5_progression_1_0_s3
theorem q_s8_5_progression_1_0_0 (q a : Nat) (hq : q ≠ 0) (ha : Nat.Coprime a q) : Set.Finite (Q.inAP q a) → False := fun (h : Set.Finite (Q.inAP q a)) => Q.classDiverges q a hq ha (Q.finiteClass q a h)
#print axioms q_s8_5_progression_1_0_0

-- q_s8_5_progression_2_0
noncomputable abbrev q_s8_5_progression_2_0_s0  : Nat := 3
#print axioms q_s8_5_progression_2_0_s0
theorem q_s8_5_progression_2_0_trial_s0  : Nat.Coprime 3 6 → False := by decide
#print axioms q_s8_5_progression_2_0_trial_s0
noncomputable abbrev q_s8_5_progression_2_0_s1  : Nat := 5
#print axioms q_s8_5_progression_2_0_s1
theorem q_s8_5_progression_2_0_trial_s1  : Nat.Coprime 5 6 := by decide
#print axioms q_s8_5_progression_2_0_trial_s1
noncomputable abbrev q_s8_5_progression_2_0_s2  : 6 ≠ 0 := by decide
#print axioms q_s8_5_progression_2_0_s2
noncomputable abbrev q_s8_5_progression_2_0_s3  : ∀ a : Nat, 6 ≠ 0 → Nat.Coprime a 6 → Set.Finite (Q.inAP 6 a) → False := q_s8_5_progression_1_0_0 6
#print axioms q_s8_5_progression_2_0_s3
noncomputable abbrev q_s8_5_progression_2_0_s4  : ∀ a : Nat, (Set.Finite (Q.inAP 6 a) → False) → ∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p ∧ Nat.ModEq 6 p a := Q.primesAbove 6
#print axioms q_s8_5_progression_2_0_s4
theorem q_s8_5_progression_2_0_0  : ∃ a : Nat, ∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p ∧ Nat.ModEq 6 p a := Exists.intro 5 (Q.primesAbove 6 5 (q_s8_5_progression_1_0_0 6 5 ((show 6 ≠ 0 from by decide)) ((show Nat.Coprime 5 6 from by decide))))
#print axioms q_s8_5_progression_2_0_0

-- q_s8_6_dual_1_0
noncomputable abbrev q_s8_6_dual_1_0_s0  : Q.thetaEven = Q.thetaReal := Q.evenIsTheta
#print axioms q_s8_6_dual_1_0_s0
noncomputable abbrev q_s8_6_dual_1_0_s1  : Q.thetaCos = Q.thetaReal := Q.cosIsTheta
#print axioms q_s8_6_dual_1_0_s1
noncomputable abbrev q_s8_6_dual_1_0_s2  : Q.thetaEven = Q.thetaCos → Q.swapPair Q.thetaPair = Q.thetaPair := Q.thetaSelfDual
#print axioms q_s8_6_dual_1_0_s2
theorem q_s8_6_dual_1_0_0  : Q.swapPair Q.thetaPair = Q.thetaPair := Q.thetaSelfDual (q_05_trans_1_0_0 _ _ _ _ Q.evenIsTheta (q_05_symm_1_0_0 _ _ _ Q.cosIsTheta))
#print axioms q_s8_6_dual_1_0_0

-- q_s8_6_dual_reverse_0
theorem q_s8_6_dual_reverse_0_0 (A : Type) (a : A) (f : A → A) (twice : ∀ x : A, f (f x) = x) (fixed : f a = a) : ∀ x : A, f x = a → x = a := fun (x : A) => fun (h : f x = a) => q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (twice x)) (q_05_trans_1_0_0 _ _ _ _ (q_05_congr_1_0_0 _ _ _ f _ h) fixed)
#print axioms q_s8_6_dual_reverse_0_0

-- q_s8_6_equation_1_0
noncomputable abbrev q_s8_6_equation_1_0_s0  : Q.swapPair Q.thetaPair = Q.thetaPair := q_s8_6_dual_1_0_0
#print axioms q_s8_6_equation_1_0_s0
noncomputable abbrev q_s8_6_equation_1_0_s1  : ∀ s : Complex, Q.thetaTransform Q.thetaPair (1 - s) = Q.thetaTransform (Q.swapPair Q.thetaPair) s := Q.thetaReciprocity
#print axioms q_s8_6_equation_1_0_s1
noncomputable abbrev q_s8_6_equation_1_0_s2  : ∀ s : Complex, completedRiemannZeta s = Q.thetaTransform Q.thetaPair s := Q.thetaComplete
#print axioms q_s8_6_equation_1_0_s2
noncomputable abbrev q_s8_6_equation_1_0_s3  : ∀ s : Complex, completedRiemannZeta (1 - s) = Q.thetaTransform Q.thetaPair (1 - s) := fun s => Q.thetaComplete (1-s)
#print axioms q_s8_6_equation_1_0_s3
theorem q_s8_6_equation_1_0_0  : ∀ s : Complex, completedRiemannZeta (1 - s) = completedRiemannZeta s := fun (x : Complex) => q_05_trans_1_0_0 _ _ _ _ ((show ∀ s : Complex, completedRiemannZeta (1 - s) = Q.thetaTransform Q.thetaPair (1 - s) from fun s => Q.thetaComplete (1-s)) x) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.thetaTransform Q.thetaPair (1 - x) = Q.thetaTransform w x) (Q.thetaReciprocity x) q_s8_6_dual_1_0_0) (q_05_symm_1_0_0 _ _ _ (Q.thetaComplete x)))
#print axioms q_s8_6_equation_1_0_0

-- q_s8_6_reflect_1_0
noncomputable abbrev q_s8_6_reflect_1_0_s1 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot s → completedRiemannZeta s = 0 := RiemannHypothesisProject.ComplexCompactExhaustion.completedRiemannZeta_eq_zero_of_isNontrivialZetaZero
#print axioms q_s8_6_reflect_1_0_s1
noncomputable abbrev q_s8_6_reflect_1_0_s2 (s : Complex) (h : Q.NontrivRoot s) : completedRiemannZeta (1 - s) = completedRiemannZeta s := q_s8_6_equation_1_0_0 s
#print axioms q_s8_6_reflect_1_0_s2
noncomputable abbrev q_s8_6_reflect_1_0_s3 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot s → 1 - s ≠ 0 := Q.rootMirrorNotZero s
#print axioms q_s8_6_reflect_1_0_s3
noncomputable abbrev q_s8_6_reflect_1_0_s4 (s : Complex) (h : Q.NontrivRoot s) : 1 - s ≠ 0 → completedRiemannZeta (1 - s) = 0 → riemannZeta (1 - s) = 0 := Q.fromCompletedZero (1-s)
#print axioms q_s8_6_reflect_1_0_s4
theorem q_s8_6_reflect_1_0_0 (s : Complex) (h : Q.NontrivRoot s) : riemannZeta (1 - s) = 0 := Q.fromCompletedZero (1-s) (Q.rootMirrorNotZero s h) (q_05_trans_1_0_0 _ _ _ _ (q_s8_6_equation_1_0_0 s) (RiemannHypothesisProject.ComplexCompactExhaustion.completedRiemannZeta_eq_zero_of_isNontrivialZetaZero h))
#print axioms q_s8_6_reflect_1_0_0

-- q_s8_6_xi_1_0
noncomputable abbrev q_s8_6_xi_1_0_s0 (s : Complex) : Q.entirePart (1 - s) = completedRiemannZeta (1 - s) + Q.poleTerms (1 - s) := Q.stripPoles (1-s)
#print axioms q_s8_6_xi_1_0_s0
noncomputable abbrev q_s8_6_xi_1_0_s1 (s : Complex) : Q.entirePart s = completedRiemannZeta s + Q.poleTerms s := Q.stripPoles s
#print axioms q_s8_6_xi_1_0_s1
noncomputable abbrev q_s8_6_xi_1_0_s2 (s : Complex) : completedRiemannZeta (1 - s) = completedRiemannZeta s := q_s8_6_equation_1_0_0 s
#print axioms q_s8_6_xi_1_0_s2
noncomputable abbrev q_s8_6_xi_1_0_s3 (s : Complex) : Q.poleTerms (1 - s) = Q.poleTerms s := Q.poleReflection s
#print axioms q_s8_6_xi_1_0_s3
noncomputable abbrev q_s8_6_xi_1_0_s4 (s : Complex) : Q.xiFactor (1 - s) = Q.xiFactor s := Q.reflectedFactor s
#print axioms q_s8_6_xi_1_0_s4
noncomputable abbrev q_s8_6_xi_1_0_s5 (s : Complex) : Q.xiFactor (1 - s) = Q.xiFactor s → Q.entirePart (1 - s) = Q.entirePart s → Complex.riemannXi (1 - s) = Complex.riemannXi s := fun ha he => by rw [Q.xiFormula, Q.xiFormula, ha, he]
#print axioms q_s8_6_xi_1_0_s5
theorem q_s8_6_xi_1_0_0 (s : Complex) : Q.entirePart (1 - s) = Q.entirePart s ∧ Complex.riemannXi (1 - s) = Complex.riemannXi s := And.intro (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.entirePart (1 - s) = completedRiemannZeta s + w) (Eq.rec (motive := fun w _ => Q.entirePart (1 - s) = w + Q.poleTerms (1 - s)) (Q.stripPoles (1-s)) (q_s8_6_equation_1_0_0 s)) (Q.poleReflection s)) (q_05_symm_1_0_0 _ _ _ (Q.stripPoles s))) ((show Q.xiFactor (1 - s) = Q.xiFactor s → Q.entirePart (1 - s) = Q.entirePart s → Complex.riemannXi (1 - s) = Complex.riemannXi s from fun ha he => by rw [Q.xiFormula, Q.xiFormula, ha, he]) (Q.reflectedFactor s) (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.entirePart (1 - s) = completedRiemannZeta s + w) (Eq.rec (motive := fun w _ => Q.entirePart (1 - s) = w + Q.poleTerms (1 - s)) (Q.stripPoles (1-s)) (q_s8_6_equation_1_0_0 s)) (Q.poleReflection s)) (q_05_symm_1_0_0 _ _ _ (Q.stripPoles s))))
#print axioms q_s8_6_xi_1_0_0

-- q_s8_6_xi_2_0
noncomputable abbrev q_s8_6_xi_2_0_s0  : Complex := 1
#print axioms q_s8_6_xi_2_0_s0
noncomputable abbrev q_s8_6_xi_2_0_s1  : Q.xiFactor 1 = 0 := by simp [Q.xiFactor]
#print axioms q_s8_6_xi_2_0_s1
noncomputable abbrev q_s8_6_xi_2_0_s2  : Complex.riemannXi 1 = (Q.xiFactor 1 * Q.entirePart 1 + 1) / 2 := Q.xiFormula 1
#print axioms q_s8_6_xi_2_0_s2
noncomputable abbrev q_s8_6_xi_2_0_s3  : (0 * Q.entirePart 1 + 1) / 2 = (1 : Complex) / 2 := by ring
#print axioms q_s8_6_xi_2_0_s3
noncomputable abbrev q_s8_6_xi_2_0_s4  : (1 : Complex) / 2 = 0 → False := by norm_num
#print axioms q_s8_6_xi_2_0_s4
theorem q_s8_6_xi_2_0_0  : (∀ s : Complex, Q.xiFactor s = 0 → Complex.riemannXi s = 0) → False := fun (h : ∀ s : Complex, Q.xiFactor s = 0 → Complex.riemannXi s = 0) => (show (1 : Complex) / 2 = 0 → False from by norm_num) (q_05_trans_1_0_0 _ _ _ _ (q_05_symm_1_0_0 _ _ _ (q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Complex.riemannXi 1 = (w * Q.entirePart 1 + 1) / 2) (Q.xiFormula 1) ((show Q.xiFactor 1 = 0 from by simp [Q.xiFactor]))) ((show (0 * Q.entirePart 1 + 1) / 2 = (1 : Complex) / 2 from by ring)))) (h 1 ((show Q.xiFactor 1 = 0 from by simp [Q.xiFactor]))))
#print axioms q_s8_6_xi_2_0_0

-- q_s8_7_count_1_0
noncomputable abbrev q_s8_7_count_1_0_s0  : Nat := 4
#print axioms q_s8_7_count_1_0_s0
theorem q_s8_7_count_1_0_trial_s0  : 3 < 4 ∧ Nat.primeCounting 4 = Nat.primeCounting 3 := by decide
#print axioms q_s8_7_count_1_0_trial_s0
noncomputable abbrev q_s8_7_count_1_0_s1  : Nat := 5
#print axioms q_s8_7_count_1_0_s1
theorem q_s8_7_count_1_0_trial_s1  : Nat.primeCounting 5 ≠ Nat.primeCounting 3 := by decide
#print axioms q_s8_7_count_1_0_trial_s1
noncomputable abbrev q_s8_7_count_1_0_s2  : Q.mangoldt 4 = Q.mangoldt 2 := Q.primePowerWeight 2 2 (by decide)
#print axioms q_s8_7_count_1_0_s2
noncomputable abbrev q_s8_7_count_1_0_s3  : Q.mangoldt 2 = Real.log 2 := Q.primeWeight 2 Nat.prime_two
#print axioms q_s8_7_count_1_0_s3
theorem q_s8_7_count_1_0_0  : ∃ n : Nat, 3 < n ∧ (Nat.primeCounting n = Nat.primeCounting 3 ∧ Q.mangoldt n = Real.log 2) := Exists.intro 4 (And.intro (q_03_project_1_0_0 _ _ ((show 3 < 4 ∧ Nat.primeCounting 4 = Nat.primeCounting 3 from by decide))) (And.intro (q_03_project_right_0_0 _ _ ((show 3 < 4 ∧ Nat.primeCounting 4 = Nat.primeCounting 3 from by decide))) (q_05_trans_1_0_0 _ _ _ _ (Q.primePowerWeight 2 2 (by decide)) (Q.primeWeight 2 Nat.prime_two))))
#print axioms q_s8_7_count_1_0_0

-- q_s8_7_regular_1_0
noncomputable abbrev q_s8_7_regular_1_0_s0  : Complex → Complex := Q.remainderZeta
#print axioms q_s8_7_regular_1_0_s0
noncomputable abbrev q_s8_7_regular_1_0_s1  : Q.boundaryRegular Q.remainderZeta := Q.analyticBoundary
#print axioms q_s8_7_regular_1_0_s1
noncomputable abbrev q_s8_7_regular_1_0_s2  : ∀ s : Complex, 1 < Complex.re s → Q.remainderZeta s = Q.logWeight s - Q.poleMain s := Q.residualLog
#print axioms q_s8_7_regular_1_0_s2
noncomputable abbrev q_s8_7_regular_1_0_s3  : ∀ s : Complex, 1 < Complex.re s → Q.lambdaSeries s = Q.logWeight s := fun _ h => ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h
#print axioms q_s8_7_regular_1_0_s3
theorem q_s8_7_regular_1_0_0  : ∃ g : Complex → Complex, Q.boundaryRegular g ∧ (∀ s : Complex, 1 < Complex.re s → g s = Q.lambdaSeries s - Q.poleMain s) := Exists.intro Q.remainderZeta (And.intro Q.analyticBoundary (fun (x : Complex) => fun (h : 1 < Complex.re x) => Eq.rec (motive := fun w _ => Q.remainderZeta x = w - Q.poleMain x) (Q.residualLog x h) (q_05_symm_1_0_0 _ _ _ ((show ∀ s : Complex, 1 < Complex.re s → Q.lambdaSeries s = Q.logWeight s from fun _ h => ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h) x h))))
#print axioms q_s8_7_regular_1_0_0

-- q_s8_7_ikehara_1_0
noncomputable abbrev q_s8_7_ikehara_1_0_s0  : ∃ g : Complex → Complex, Q.boundaryRegular g ∧ (∀ s : Complex, 1 < Complex.re s → g s = Q.lambdaSeries s - Q.poleMain s) := q_s8_7_regular_1_0_0
#print axioms q_s8_7_ikehara_1_0_s0
noncomputable abbrev q_s8_7_ikehara_1_0_s1  : Q.weightsNonnegative := fun _ => ArithmeticFunction.vonMangoldt_nonneg
#print axioms q_s8_7_ikehara_1_0_s1
noncomputable abbrev q_s8_7_ikehara_1_0_s2  : Q.summableWeights := Q.weightsSum
#print axioms q_s8_7_ikehara_1_0_s2
noncomputable abbrev q_s8_7_ikehara_1_0_s3  : ∀ g : Complex → Complex, Q.weightsNonnegative → Q.summableWeights → Q.boundaryRegular g → (∀ s : Complex, 1 < Complex.re s → g s = Q.lambdaSeries s - Q.poleMain s) → Q.weightLimit := fun g a b c d => Q.transferTauberian g a b c d
#print axioms q_s8_7_ikehara_1_0_s3
noncomputable abbrev q_s8_7_ikehara_1_0_s4  : Q.weightLimit → Q.equivalent Chebyshev.psi Q.identityReal := Q.convertToPsi
#print axioms q_s8_7_ikehara_1_0_s4
theorem q_s8_7_ikehara_1_0_0  : Q.equivalent Chebyshev.psi Q.identityReal := Exists.elim q_s8_7_regular_1_0_0 (fun (x : Complex → Complex) => fun (h : Q.boundaryRegular x ∧ (∀ s : Complex, 1 < Complex.re s → x s = Q.lambdaSeries s - Q.poleMain s)) => Q.convertToPsi ((show ∀ g : Complex → Complex, Q.weightsNonnegative → Q.summableWeights → Q.boundaryRegular g → (∀ s : Complex, 1 < Complex.re s → g s = Q.lambdaSeries s - Q.poleMain s) → Q.weightLimit from fun g a b c d => Q.transferTauberian g a b c d) x ((show Q.weightsNonnegative from fun _ => ArithmeticFunction.vonMangoldt_nonneg)) Q.weightsSum (q_03_project_1_0_0 _ _ h) (q_03_project_right_0_0 _ _ h)))
#print axioms q_s8_7_ikehara_1_0_0

-- q_s8_7_pnt_1_0
noncomputable abbrev q_s8_7_pnt_1_0_s0  : Q.equivalent Chebyshev.psi Q.identityReal := q_s8_7_ikehara_1_0_0
#print axioms q_s8_7_pnt_1_0_s0
noncomputable abbrev q_s8_7_pnt_1_0_s1  : Q.lowerOrder Q.higherPowers Q.identityReal := Q.powersSmall
#print axioms q_s8_7_pnt_1_0_s1
noncomputable abbrev q_s8_7_pnt_1_0_s2  : Q.equivalent Chebyshev.psi Q.identityReal → Q.lowerOrder Q.higherPowers Q.identityReal → Q.equivalent Chebyshev.theta Q.identityReal := Q.skipPowers
#print axioms q_s8_7_pnt_1_0_s2
theorem q_s8_7_pnt_1_0_0  : Q.equivalent Chebyshev.theta Q.identityReal := Q.skipPowers q_s8_7_ikehara_1_0_0 Q.powersSmall
#print axioms q_s8_7_pnt_1_0_0

-- q_s8_7_pnt_2_0
noncomputable abbrev q_s8_7_pnt_2_0_s0  : Q.equivalent Chebyshev.theta Q.identityReal := q_s8_7_pnt_1_0_0
#print axioms q_s8_7_pnt_2_0_s0
noncomputable abbrev q_s8_7_pnt_2_0_s1  : Q.equivalent Chebyshev.theta Q.identityReal → Q.equivalent Q.thetaScaled Q.countModel := Q.removeLog
#print axioms q_s8_7_pnt_2_0_s1
noncomputable abbrev q_s8_7_pnt_2_0_s2  : Q.partialSummation := Q.partialCounts
#print axioms q_s8_7_pnt_2_0_s2
noncomputable abbrev q_s8_7_pnt_2_0_s3  : Q.lowerOrder Q.primeRemainder Q.countModel := Chebyshev.integral_theta_div_log_sq_isLittleO
#print axioms q_s8_7_pnt_2_0_s3
noncomputable abbrev q_s8_7_pnt_2_0_s4  : Q.equivalent Q.thetaScaled Q.countModel → Q.lowerOrder Q.primeRemainder Q.countModel → Q.partialSummation → Q.equivalent Q.primeCount Q.countModel := Q.endCounts
#print axioms q_s8_7_pnt_2_0_s4
noncomputable abbrev q_s8_7_pnt_2_0_s5  : Q.lowerOrder Q.higherPowers Q.identityReal := Q.powersSmall
#print axioms q_s8_7_pnt_2_0_s5
theorem q_s8_7_pnt_2_0_0  : Q.equivalent Q.primeCount Q.countModel := Q.endCounts (Q.removeLog q_s8_7_pnt_1_0_0) Chebyshev.integral_theta_div_log_sq_isLittleO Q.partialCounts
#print axioms q_s8_7_pnt_2_0_0

-- q_s8_8_perron_1_0
noncomputable abbrev q_s8_8_perron_1_0_s1 (c : Real) (hc : 0 < c) : Real := Q.beatHalf
#print axioms q_s8_8_perron_1_0_s1
theorem q_s8_8_perron_1_0_trial_s1 (c : Real) (hc : 0 < c) : 0 < Q.beatHalf ∧ Q.beatHalf < 1 := by norm_num [Q.beatHalf]
#print axioms q_s8_8_perron_1_0_trial_s1
noncomputable abbrev q_s8_8_perron_1_0_s2 (c : Real) (hc : 0 < c) : Real := 2
#print axioms q_s8_8_perron_1_0_s2
theorem q_s8_8_perron_1_0_trial_s2 (c : Real) (hc : 0 < c) : 1 < (2 : Real) ∧ Q.ramp 2 = 1 / 2 := by norm_num [Q.ramp]
#print axioms q_s8_8_perron_1_0_trial_s2
noncomputable abbrev q_s8_8_perron_1_0_s3 (c : Real) (hc : 0 < c) : 0 < Q.beatHalf → Q.beatHalf < 1 → 0 < c → Q.perronKernel Q.beatHalf c = 0 := Q.perronBelow _ _
#print axioms q_s8_8_perron_1_0_s3
noncomputable abbrev q_s8_8_perron_1_0_s4 (c : Real) (hc : 0 < c) : 1 < (2 : Real) → 0 < c → Q.perronKernel 2 c = Q.ramp 2 := Q.perronAbove _ _
#print axioms q_s8_8_perron_1_0_s4
theorem q_s8_8_perron_1_0_0 (c : Real) (hc : 0 < c) : Q.perronKernel Q.beatHalf c = 0 ∧ Q.perronKernel 2 c = 1 / 2 := And.intro (Q.perronBelow _ _ (q_03_project_1_0_0 _ _ ((show 0 < Q.beatHalf ∧ Q.beatHalf < 1 from by norm_num [Q.beatHalf]))) (q_03_project_right_0_0 _ _ ((show 0 < Q.beatHalf ∧ Q.beatHalf < 1 from by norm_num [Q.beatHalf]))) hc) (q_05_trans_1_0_0 _ _ _ _ (Q.perronAbove _ _ (q_03_project_1_0_0 _ _ ((show 1 < (2 : Real) ∧ Q.ramp 2 = 1 / 2 from by norm_num [Q.ramp]))) hc) (q_03_project_right_0_0 _ _ ((show 1 < (2 : Real) ∧ Q.ramp 2 = 1 / 2 from by norm_num [Q.ramp]))))
#print axioms q_s8_8_perron_1_0_0

-- q_s8_8_zeros_1_0
noncomputable abbrev q_s8_8_zeros_1_0_s1 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Complex.riemannXi s ≠ 0 := Q.xiRight s
#print axioms q_s8_8_zeros_1_0_s1
noncomputable abbrev q_s8_8_zeros_1_0_s2 (s : Complex) (hs : 1 < Complex.re s) : Complex.riemannXi s ≠ 0 → Q.awayXi s := Q.xiAvoids s
#print axioms q_s8_8_zeros_1_0_s2
noncomputable abbrev q_s8_8_zeros_1_0_s3 (s : Complex) (hs : 1 < Complex.re s) : Q.awayXi s → Summable (Q.zeroTerm s) := Q.xiSeriesSum s
#print axioms q_s8_8_zeros_1_0_s3
noncomputable abbrev q_s8_8_zeros_1_0_s4 (s : Complex) (hs : 1 < Complex.re s) : Q.awayXi s → Q.xiDerivative s = Q.xiDerivative 0 + Q.zeroSeries s := Q.xiSeries s
#print axioms q_s8_8_zeros_1_0_s4
noncomputable abbrev q_s8_8_zeros_1_0_s5 (s : Complex) (hs : 1 < Complex.re s) : 1 < Complex.re s → Q.lambdaSeries s = Q.archTerms s - Q.xiDerivative s := Q.derivativeSeries s
#print axioms q_s8_8_zeros_1_0_s5
theorem q_s8_8_zeros_1_0_0 (s : Complex) (hs : 1 < Complex.re s) : Summable (Q.zeroTerm s) ∧ Q.lambdaSeries s = Q.archTerms s - (Q.xiDerivative 0 + Q.zeroSeries s) := And.intro (Q.xiSeriesSum s (Q.xiAvoids s (Q.xiRight s hs))) (Eq.rec (motive := fun w _ => Q.lambdaSeries s = Q.archTerms s - w) (Q.derivativeSeries s hs) (Q.xiSeries s (Q.xiAvoids s (Q.xiRight s hs))))
#print axioms q_s8_8_zeros_1_0_0

-- q_s8_8_explicit_1_0
noncomputable abbrev q_s8_8_explicit_1_0_s5 (x : Real) (y : Nat → Real) (hx : 1 < x) (hni : Q.nonIntegral x) (hy : Q.goodHeights y) (hv : 1 < x → Q.nonIntegral x → Q.goodHeights y → Q.seqLimit (Q.verticalCut x y) (Q.psiValue x)) (he : Q.seqLimit (Q.otherEdges x y) 0) : Q.seqLimit (Q.verticalCut x y) (Q.psiValue x) → Q.seqLimit (Q.otherEdges x y) 0 → Q.seqLimit (Q.contourCut x y) (Q.psiValue x) := Q.edgeLimits x y
#print axioms q_s8_8_explicit_1_0_s5
theorem q_s8_8_explicit_1_0_0 (x : Real) (y : Nat → Real) (hx : 1 < x) (hni : Q.nonIntegral x) (hy : Q.goodHeights y) (hv : 1 < x → Q.nonIntegral x → Q.goodHeights y → Q.seqLimit (Q.verticalCut x y) (Q.psiValue x)) (he : Q.seqLimit (Q.otherEdges x y) 0) : Q.seqLimit (Q.contourCut x y) (Q.psiValue x) := Q.edgeLimits x y (hv hx hni hy) he
#print axioms q_s8_8_explicit_1_0_0

-- q_s8_8_explicit_2_0
noncomputable abbrev q_s8_8_explicit_2_0_s1 (x : Real) (y : Nat → Real) (hd : Q.perronData x y) (hr : Q.residueBalance x y) : Q.perronData x y → 1 < x := fun h => h.1
#print axioms q_s8_8_explicit_2_0_s1
noncomputable abbrev q_s8_8_explicit_2_0_s2 (x : Real) (y : Nat → Real) (hd : Q.perronData x y) (hr : Q.residueBalance x y) : Q.perronData x y → Q.seqLimit (Q.contourCut x y) (Q.psiValue x) := fun d => q_s8_8_explicit_1_0_0 x y d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
#print axioms q_s8_8_explicit_2_0_s2
noncomputable abbrev q_s8_8_explicit_2_0_s4 (x : Real) (y : Nat → Real) (hd : Q.perronData x y) (hr : Q.residueBalance x y) : 1 < x → Q.seqLimit (Q.trivialPart x) (Q.trivialValue x) := Q.sumTrivial x
#print axioms q_s8_8_explicit_2_0_s4
noncomputable abbrev q_s8_8_explicit_2_0_s5 (x : Real) (y : Nat → Real) (hd : Q.perronData x y) (hr : Q.residueBalance x y) : Q.residueBalance x y → Q.seqLimit (Q.trivialPart x) (Q.trivialValue x) → Q.seqLimit (Q.contourCut x y) (Q.psiValue x) → Q.seqLimit (Q.cutZeros x y) (Q.constantTerms x + Q.trivialValue x - Q.psiValue x) := Q.zeroLimits x y
#print axioms q_s8_8_explicit_2_0_s5
theorem q_s8_8_explicit_2_0_0 (x : Real) (y : Nat → Real) (hd : Q.perronData x y) (hr : Q.residueBalance x y) : Q.seqLimit (Q.cutZeros x y) (Q.constantTerms x + Q.trivialValue x - Q.psiValue x) := Q.zeroLimits x y hr (Q.sumTrivial x ((show Q.perronData x y → 1 < x from fun h => h.1) hd)) ((show Q.perronData x y → Q.seqLimit (Q.contourCut x y) (Q.psiValue x) from fun d => q_s8_8_explicit_1_0_0 x y d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) hd)
#print axioms q_s8_8_explicit_2_0_0

-- q_s8_8_size_equal_0
noncomputable abbrev q_s8_8_size_equal_0_s2 (x : Real) (s t : Complex) (hx : 0 < x) (hs : Complex.re s = 1 / 2) (he : Complex.re s = Complex.re t) : 0 < x → Q.normPower x s = Q.realPower x (Complex.re s) := Q.sizeOfPower x s
#print axioms q_s8_8_size_equal_0_s2
noncomputable abbrev q_s8_8_size_equal_0_s3 (x : Real) (s t : Complex) (hx : 0 < x) (hs : Complex.re s = 1 / 2) (he : Complex.re s = Complex.re t) : Q.realPower x (1 / 2) = Real.sqrt x := Q.onLineSize x
#print axioms q_s8_8_size_equal_0_s3
noncomputable abbrev q_s8_8_size_equal_0_s5 (x : Real) (s t : Complex) (hx : 0 < x) (hs : Complex.re s = 1 / 2) (he : Complex.re s = Complex.re t) : 0 < x → Q.normPower x t = Q.realPower x (Complex.re t) := Q.sizeOfPower x t
#print axioms q_s8_8_size_equal_0_s5
theorem q_s8_8_size_equal_0_0 (x : Real) (s t : Complex) (hx : 0 < x) (hs : Complex.re s = 1 / 2) (he : Complex.re s = Complex.re t) : Q.normPower x s = Q.normPower x t := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.normPower x s = Q.realPower x w) (Q.sizeOfPower x s hx) he) (q_05_symm_1_0_0 _ _ _ (Q.sizeOfPower x t hx))
#print axioms q_s8_8_size_equal_0_0
theorem q_s8_8_size_equal_0_1 (x : Real) (s t : Complex) (hx : 0 < x) (hs : Complex.re s = 1 / 2) (he : Complex.re s = Complex.re t) : Q.normPower x t = Real.sqrt x := q_05_trans_1_0_0 _ _ _ _ (Eq.rec (motive := fun w _ => Q.normPower x t = Q.realPower x w) (Eq.rec (motive := fun w _ => Q.normPower x t = Q.realPower x w) (Q.sizeOfPower x t hx) (q_05_symm_1_0_0 _ _ _ he)) hs) (Q.onLineSize x)
#print axioms q_s8_8_size_equal_0_1

-- q_s8_9_trivial_1_0
noncomputable abbrev q_s8_9_trivial_1_0_s0 (s : Complex) : ∀ n : Nat, riemannZeta (Q.negEven n) = 0 := riemannZeta_neg_two_mul_nat_add_one
#print axioms q_s8_9_trivial_1_0_s0
noncomputable abbrev q_s8_9_trivial_1_0_s1 (s : Complex) : riemannZeta 0 = Q.halfNeg := riemannZeta_zero
#print axioms q_s8_9_trivial_1_0_s1
theorem q_s8_9_trivial_1_0_0 (s : Complex) : (∃ n : Nat, s = Q.negEven n) → riemannZeta s = 0 := fun (h : ∃ n : Nat, s = Q.negEven n) => Exists.elim h (fun (x₂ : Nat) => fun (h₂ : s = Q.negEven x₂) => Eq.rec (motive := fun w _ => riemannZeta w = 0) (riemannZeta_neg_two_mul_nat_add_one x₂) (q_05_symm_1_0_0 _ _ _ h₂))
#print axioms q_s8_9_trivial_1_0_0

-- q_s8_9_window_1_0
noncomputable abbrev q_s8_9_window_1_0_s0 (a t : Real) : Q.rightCount a t ≤ Q.distinctCount t := Q.rightSubset a t
#print axioms q_s8_9_window_1_0_s0
noncomputable abbrev q_s8_9_window_1_0_s1 (a t : Real) : Q.distinctCount t ≤ Q.zeroCount t := RiemannHypothesisProject.ComplexCompactExhaustion.canonicalPositiveOrdinateZetaZeroCount_le_multiplicityCount t
#print axioms q_s8_9_window_1_0_s1
theorem q_s8_9_window_1_0_0 (a t : Real) : Q.rightCount a t ≤ Q.zeroCount t := q_s2_3_minimum_chain_0_0 _ _ _ _ (Q.rightSubset a t) (RiemannHypothesisProject.ComplexCompactExhaustion.canonicalPositiveOrdinateZetaZeroCount_le_multiplicityCount t)
#print axioms q_s8_9_window_1_0_0

-- q_s8_9_window_2_0
noncomputable abbrev q_s8_9_window_2_0_s0  : ∃ c : Real, 0 < c ∧ (∀ t : Real, 0 ≤ t → Q.zeroCount t ≤ c * Q.countScale t) := Q.countMajorant
#print axioms q_s8_9_window_2_0_s0
noncomputable abbrev q_s8_9_window_2_0_s1  : ∀ a : Real, ∀ t : Real, Q.rightCount a t ≤ Q.zeroCount t := q_s8_9_window_1_0_0
#print axioms q_s8_9_window_2_0_s1
theorem q_s8_9_window_2_0_0  : ∃ c : Real, 0 < c ∧ (∀ a : Real, ∀ t : Real, 0 ≤ t → Q.rightCount a t ≤ c * Q.countScale t) := Exists.elim Q.countMajorant (fun (x : Real) => fun (h : 0 < x ∧ (∀ t : Real, 0 ≤ t → Q.zeroCount t ≤ x * Q.countScale t)) => Exists.intro x (And.intro (q_03_project_1_0_0 _ _ h) (fun (x₃ : Real) => fun (x₄ : Real) => fun (h₂ : 0 ≤ x₄) => q_s2_3_minimum_chain_0_0 _ _ _ _ (q_s8_9_window_1_0_0 x₃ x₄) (q_03_project_right_0_0 _ _ h x₄ h₂))))
#print axioms q_s8_9_window_2_0_0

-- q_s8_9_margin_1_0
noncomputable abbrev q_s8_9_margin_1_0_s0  : ∀ s : Complex, 1 ≤ Complex.re s → riemannZeta s = 0 → False := Q.excludeRight
#print axioms q_s8_9_margin_1_0_s0
noncomputable abbrev q_s8_9_margin_1_0_s1  : ∀ s : Complex, (1 ≤ Complex.re s → False) → Complex.re s < 1 := fun _ => lt_of_not_ge
#print axioms q_s8_9_margin_1_0_s1
theorem q_s8_9_margin_1_0_0  : ∀ s : Complex, riemannZeta s = 0 → Complex.re s < 1 := fun (x : Complex) => fun (h : riemannZeta x = 0) => (show ∀ s : Complex, (1 ≤ Complex.re s → False) → Complex.re s < 1 from fun _ => lt_of_not_ge) x (fun (h₂ : 1 ≤ Complex.re x) => Q.excludeRight x h₂ h)
#print axioms q_s8_9_margin_1_0_0

-- q_s8_9_margin_2_0
noncomputable abbrev q_s8_9_margin_2_0_s0  : ∀ s : Complex, riemannZeta s = 0 → Complex.re s < 1 := q_s8_9_margin_1_0_0
#print axioms q_s8_9_margin_2_0_s0
noncomputable abbrev q_s8_9_margin_2_0_s1  : ∀ t : Real, (∀ s : Complex, riemannZeta s = 0 → Complex.re s < 1) → ∃ a : Real, a < 1 ∧ Q.locationBound t a := Q.windowMax
#print axioms q_s8_9_margin_2_0_s1
noncomputable abbrev q_s8_9_margin_2_0_s2  : ∀ a : Real, ∀ t : Real, Q.locationBound t a → Q.rightCount a t = 0 := Q.emptyEdge
#print axioms q_s8_9_margin_2_0_s2
theorem q_s8_9_margin_2_0_0  : ∀ t : Real, ∃ a : Real, a < 1 ∧ Q.rightCount a t = 0 := fun (x : Real) => Exists.elim (Q.windowMax x q_s8_9_margin_1_0_0) (fun (x₂ : Real) => fun (h : x₂ < 1 ∧ Q.locationBound x x₂) => Exists.intro x₂ (And.intro (q_03_project_1_0_0 _ _ h) (Q.emptyEdge x₂ x (q_03_project_right_0_0 _ _ h))))
#print axioms q_s8_9_margin_2_0_0

-- q_s8_9_hardy_1_0
noncomputable abbrev q_s8_9_hardy_1_0_s0 (b : Real) : Real := 1
#print axioms q_s8_9_hardy_1_0_s0
theorem q_s8_9_hardy_1_0_trial_s0 (b : Real) : Q.upperZ 1 := Q.upperLinear
#print axioms q_s8_9_hardy_1_0_trial_s0
noncomputable abbrev q_s8_9_hardy_1_0_s1 (b : Real) : Real := Q.threeQuarters
#print axioms q_s8_9_hardy_1_0_s1
theorem q_s8_9_hardy_1_0_trial_s1 (b : Real) : Q.upperZ Q.threeQuarters := RiemannHypothesisProject.Hardy.exists_hardyUpperIntegralBound
#print axioms q_s8_9_hardy_1_0_trial_s1
noncomputable abbrev q_s8_9_hardy_1_0_s2 (b : Real) : Q.threeQuarters < 1 := by norm_num [Q.threeQuarters]
#print axioms q_s8_9_hardy_1_0_s2
noncomputable abbrev q_s8_9_hardy_1_0_s3 (b : Real) : Q.lowerZ := RiemannHypothesisProject.Hardy.exists_hardyLowerIntegralBound
#print axioms q_s8_9_hardy_1_0_s3
noncomputable abbrev q_s8_9_hardy_1_0_s4 (b : Real) : ∀ p : Real, p < 1 → Q.lowerZ → Q.upperZ p → ∃ t : Real, b ≤ t ∧ Q.signedZ t < Q.absZ t := Q.hardyGap b
#print axioms q_s8_9_hardy_1_0_s4
theorem q_s8_9_hardy_1_0_0 (b : Real) : ∃ t : Real, b ≤ t ∧ Q.signedZ t < Q.absZ t := Q.hardyGap b Q.threeQuarters ((show Q.threeQuarters < 1 from by norm_num [Q.threeQuarters])) RiemannHypothesisProject.Hardy.exists_hardyLowerIntegralBound ((show Q.upperZ Q.threeQuarters from RiemannHypothesisProject.Hardy.exists_hardyUpperIntegralBound))
#print axioms q_s8_9_hardy_1_0_0

-- q_s8_9_hardy_2_0
noncomputable abbrev q_s8_9_hardy_2_0_s0  : Q.finiteHardy → ∃ b : Real, 2 ≤ b ∧ (∀ t : Real, b ≤ t → Q.signedZ t = Q.absZ t) := RiemannHypothesisProject.Hardy.eventually_abs_integral_hardyFunctionReal_eq_integral_abs
#print axioms q_s8_9_hardy_2_0_s0
noncomputable abbrev q_s8_9_hardy_2_0_s1  : ∀ b : Real, ∃ t : Real, b ≤ t ∧ Q.signedZ t < Q.absZ t := q_s8_9_hardy_1_0_0
#print axioms q_s8_9_hardy_2_0_s1
noncomputable abbrev q_s8_9_hardy_2_0_s2  : ∀ t : Real, Q.signedZ t < Q.absZ t → Q.signedZ t = Q.absZ t → False := fun _ => ne_of_lt
#print axioms q_s8_9_hardy_2_0_s2
theorem q_s8_9_hardy_2_0_0  : Q.finiteHardy → False := fun (h : Q.finiteHardy) => Exists.elim (RiemannHypothesisProject.Hardy.eventually_abs_integral_hardyFunctionReal_eq_integral_abs h) (fun (x₂ : Real) => fun (h₂ : 2 ≤ x₂ ∧ (∀ t : Real, x₂ ≤ t → Q.signedZ t = Q.absZ t)) => Exists.elim (q_s8_9_hardy_1_0_0 x₂) (fun (x₄ : Real) => fun (h₃ : x₂ ≤ x₄ ∧ Q.signedZ x₄ < Q.absZ x₄) => (show ∀ t : Real, Q.signedZ t < Q.absZ t → Q.signedZ t = Q.absZ t → False from fun _ => ne_of_lt) x₄ (q_03_project_right_0_0 _ _ h₃) (q_03_project_right_0_0 _ _ h₂ x₄ (q_03_project_1_0_0 _ _ h₃))))
#print axioms q_s8_9_hardy_2_0_0

-- q_s8_9_hardy_3_0
noncomputable abbrev q_s8_9_hardy_3_0_s0  : Q.finiteHardy → False := q_s8_9_hardy_2_0_0
#print axioms q_s8_9_hardy_3_0_s0
noncomputable abbrev q_s8_9_hardy_3_0_s1  : (Q.finiteHardy → False) → Set.Infinite Q.hardyImage := Q.hardyToImage
#print axioms q_s8_9_hardy_3_0_s1
noncomputable abbrev q_s8_9_hardy_3_0_s2  : Q.hardyImage ⊆ Q.lineZeros := Q.hardySubset
#print axioms q_s8_9_hardy_3_0_s2
noncomputable abbrev q_s8_9_hardy_3_0_s3  : Q.hardyImage ⊆ Q.lineZeros → Set.Infinite Q.hardyImage → Set.Infinite Q.lineZeros := fun h hi => hi.mono h
#print axioms q_s8_9_hardy_3_0_s3
theorem q_s8_9_hardy_3_0_0  : Set.Infinite Q.lineZeros := (show Q.hardyImage ⊆ Q.lineZeros → Set.Infinite Q.hardyImage → Set.Infinite Q.lineZeros from fun h hi => hi.mono h) Q.hardySubset (Q.hardyToImage q_s8_9_hardy_2_0_0)
#print axioms q_s8_9_hardy_3_0_0

-- q_s9_1_strip_1_0
noncomputable abbrev q_s9_1_strip_1_0_s1 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot s → riemannZeta s = 0 := fun h => h.1
#print axioms q_s9_1_strip_1_0_s1
noncomputable abbrev q_s9_1_strip_1_0_s2 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot s → riemannZeta (1 - s) = 0 := q_s8_6_reflect_1_0_0 s
#print axioms q_s9_1_strip_1_0_s2
noncomputable abbrev q_s9_1_strip_1_0_s3 (s : Complex) (h : Q.NontrivRoot s) : riemannZeta s = 0 → Complex.re s < 1 := q_s8_9_margin_1_0_0 s
#print axioms q_s9_1_strip_1_0_s3
noncomputable abbrev q_s9_1_strip_1_0_s4 (s : Complex) (h : Q.NontrivRoot s) : riemannZeta (1 - s) = 0 → Complex.re (1 - s) < 1 := q_s8_9_margin_1_0_0 (1-s)
#print axioms q_s9_1_strip_1_0_s4
noncomputable abbrev q_s9_1_strip_1_0_s5 (s : Complex) (h : Q.NontrivRoot s) : Complex.re (1 - s) < 1 → 0 < Complex.re s := Q.reflectedPositive s
#print axioms q_s9_1_strip_1_0_s5
theorem q_s9_1_strip_1_0_0 (s : Complex) (h : Q.NontrivRoot s) : 0 < Complex.re s ∧ Complex.re s < 1 := And.intro (Q.reflectedPositive s (q_s8_9_margin_1_0_0 (1-s) (q_s8_6_reflect_1_0_0 s h))) (q_s8_9_margin_1_0_0 s ((show Q.NontrivRoot s → riemannZeta s = 0 from fun h => h.1) h))
#print axioms q_s9_1_strip_1_0_0

-- q_s9_1_quartet_1_0
noncomputable abbrev q_s9_1_quartet_1_0_s1 (s : Complex) (h : Q.NontrivRoot s) : Complex := s
#print axioms q_s9_1_quartet_1_0_s1
noncomputable abbrev q_s9_1_quartet_1_0_s2 (s : Complex) (h : Q.NontrivRoot s) : ∀ s : Complex, Q.NontrivRoot s → Q.NontrivRoot (Q.conjugate s) := Q.conjugateRoot
#print axioms q_s9_1_quartet_1_0_s2
noncomputable abbrev q_s9_1_quartet_1_0_s3 (s : Complex) (h : Q.NontrivRoot s) : ∀ s : Complex, Q.NontrivRoot s → Q.NontrivRoot (1 - s) := fun _ => RiemannHypothesisProject.ComplexCompactExhaustion.isNontrivialZetaZero_one_sub
#print axioms q_s9_1_quartet_1_0_s3
theorem q_s9_1_quartet_1_0_0 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot (Q.conjugate s) ∧ Q.NontrivRoot (1 - s) := And.intro (Q.conjugateRoot s h) ((show ∀ s : Complex, Q.NontrivRoot s → Q.NontrivRoot (1 - s) from fun _ => RiemannHypothesisProject.ComplexCompactExhaustion.isNontrivialZetaZero_one_sub) s h)
#print axioms q_s9_1_quartet_1_0_0

-- q_s9_1_quartet_2_0
noncomputable abbrev q_s9_1_quartet_2_0_s1 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot s → Q.NontrivRoot (Q.conjugate s) ∧ Q.NontrivRoot (1 - s) := q_s9_1_quartet_1_0_0 s
#print axioms q_s9_1_quartet_2_0_s1
noncomputable abbrev q_s9_1_quartet_2_0_s2 (s : Complex) (h : Q.NontrivRoot s) : Complex := Q.conjugate s
#print axioms q_s9_1_quartet_2_0_s2
noncomputable abbrev q_s9_1_quartet_2_0_s3 (s : Complex) (h : Q.NontrivRoot s) : ∀ s : Complex, Q.NontrivRoot s → Q.NontrivRoot (1 - s) := fun _ => RiemannHypothesisProject.ComplexCompactExhaustion.isNontrivialZetaZero_one_sub
#print axioms q_s9_1_quartet_2_0_s3
noncomputable abbrev q_s9_1_quartet_2_0_s4 (s : Complex) (h : Q.NontrivRoot s) : Complex.im (1 - Q.conjugate s) = Complex.im s := Q.sameHeight s
#print axioms q_s9_1_quartet_2_0_s4
theorem q_s9_1_quartet_2_0_0 (s : Complex) (h : Q.NontrivRoot s) : Q.NontrivRoot (1 - Q.conjugate s) ∧ Complex.im (1 - Q.conjugate s) = Complex.im s := And.intro ((show ∀ s : Complex, Q.NontrivRoot s → Q.NontrivRoot (1 - s) from fun _ => RiemannHypothesisProject.ComplexCompactExhaustion.isNontrivialZetaZero_one_sub) (Q.conjugate s) (q_03_project_1_0_0 _ _ (q_s9_1_quartet_1_0_0 s h))) (Q.sameHeight s)
#print axioms q_s9_1_quartet_2_0_0

-- q_s9_1_model_1_0
noncomputable abbrev q_s9_1_model_1_0_s0  : Set.Infinite Q.lineZeros := q_s8_9_hardy_3_0_0
#print axioms q_s9_1_model_1_0_s0
noncomputable abbrev q_s9_1_model_1_0_s1  : Q.lineZeros ⊆ Q.middle Q.toySet := Q.middleContains
#print axioms q_s9_1_model_1_0_s1
noncomputable abbrev q_s9_1_model_1_0_s2  : Set.Infinite Q.lineZeros → Q.lineZeros ⊆ Q.middle Q.toySet → Set.Infinite (Q.middle Q.toySet) := fun hi h => hi.mono h
#print axioms q_s9_1_model_1_0_s2
noncomputable abbrev q_s9_1_model_1_0_s3  : Q.symmetricSet Q.toySet := Q.toySymmetric
#print axioms q_s9_1_model_1_0_s3
theorem q_s9_1_model_1_0_0  : Q.symmetricSet Q.toySet ∧ Set.Infinite (Q.middle Q.toySet) := And.intro Q.toySymmetric ((show Set.Infinite Q.lineZeros → Q.lineZeros ⊆ Q.middle Q.toySet → Set.Infinite (Q.middle Q.toySet) from fun hi h => hi.mono h) q_s8_9_hardy_3_0_0 Q.middleContains)
#print axioms q_s9_1_model_1_0_0

-- q_s9_1_model_2_0
noncomputable abbrev q_s9_1_model_2_0_s0  : Set Complex := Q.toySet
#print axioms q_s9_1_model_2_0_s0
noncomputable abbrev q_s9_1_model_2_0_s1  : Q.symmetricSet Q.toySet ∧ Set.Infinite (Q.middle Q.toySet) := q_s9_1_model_1_0_0
#print axioms q_s9_1_model_2_0_s1
noncomputable abbrev q_s9_1_model_2_0_s2  : Complex := Q.midSample
#print axioms q_s9_1_model_2_0_s2
theorem q_s9_1_model_2_0_trial_s2  : Complex.re Q.midSample = 1 / 2 := Q.midOnLine
#print axioms q_s9_1_model_2_0_trial_s2
noncomputable abbrev q_s9_1_model_2_0_s3  : Complex := Q.offSample
#print axioms q_s9_1_model_2_0_s3
theorem q_s9_1_model_2_0_trial_s3  : Q.offSample ∈ Q.toySet := Q.offInToy
#print axioms q_s9_1_model_2_0_trial_s3
noncomputable abbrev q_s9_1_model_2_0_s4  : Complex.re Q.offSample = 1 / 2 → False := Q.offNotMiddle
#print axioms q_s9_1_model_2_0_s4
theorem q_s9_1_model_2_0_0  : (∀ a : Set Complex, Q.symmetricSet a ∧ Set.Infinite (Q.middle a) → ∀ s : Complex, s ∈ a → Complex.re s = 1 / 2) → False := fun (h : ∀ a : Set Complex, Q.symmetricSet a ∧ Set.Infinite (Q.middle a) → (∀ s : Complex, s ∈ a → Complex.re s = 1 / 2)) => Q.offNotMiddle (h Q.toySet q_s9_1_model_1_0_0 Q.offSample ((show Q.offSample ∈ Q.toySet from Q.offInToy)))
#print axioms q_s9_1_model_2_0_0

-- q_s9_2_half_1_0
noncomputable abbrev q_s9_2_half_1_0_s2 (s : Complex) (h : Q.NontrivRoot s) (hb : ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) : Complex := s
#print axioms q_s9_2_half_1_0_s2
noncomputable abbrev q_s9_2_half_1_0_s3 (s : Complex) (h : Q.NontrivRoot s) (hb : ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) : Complex := 1 - s
#print axioms q_s9_2_half_1_0_s3
noncomputable abbrev q_s9_2_half_1_0_s4 (s : Complex) (h : Q.NontrivRoot s) (hb : ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) : Q.NontrivRoot s → Q.NontrivRoot (1 - s) := RiemannHypothesisProject.ComplexCompactExhaustion.isNontrivialZetaZero_one_sub
#print axioms q_s9_2_half_1_0_s4
noncomputable abbrev q_s9_2_half_1_0_s5 (s : Complex) (h : Q.NontrivRoot s) (hb : ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) : 1 / 2 ≤ Complex.re (1 - s) → Complex.re s ≤ 1 / 2 := Q.reflectedUpper s
#print axioms q_s9_2_half_1_0_s5
theorem q_s9_2_half_1_0_0 (s : Complex) (h : Q.NontrivRoot s) (hb : ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) : Complex.re s = 1 / 2 := q_s2_3_minimum_1_0_0 _ _ _ (Q.reflectedUpper s (hb (1 - s) (RiemannHypothesisProject.ComplexCompactExhaustion.isNontrivialZetaZero_one_sub h))) (hb s h)
#print axioms q_s9_2_half_1_0_0

-- q_s9_2_half_2_0
noncomputable abbrev q_s9_2_half_2_0_s0  : RiemannHypothesis → ∀ s : Complex, Q.NontrivRoot s → Complex.re s = 1 / 2 := RiemannHypothesisProject.RHStatement_iff_mathlib.mpr
#print axioms q_s9_2_half_2_0_s0
noncomputable abbrev q_s9_2_half_2_0_s1  : (∀ s : Complex, Q.NontrivRoot s → Complex.re s = 1 / 2) → RiemannHypothesis := RiemannHypothesisProject.RHStatement_iff_mathlib.mp
#print axioms q_s9_2_half_2_0_s1
noncomputable abbrev q_s9_2_half_2_0_s2  : ∀ s : Complex, Complex.re s = 1 / 2 → 1 / 2 ≤ Complex.re s := fun _ h => le_of_eq h.symm
#print axioms q_s9_2_half_2_0_s2
noncomputable abbrev q_s9_2_half_2_0_s3  : ∀ s : Complex, Q.NontrivRoot s → (∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) → Complex.re s = 1 / 2 := q_s9_2_half_1_0_0
#print axioms q_s9_2_half_2_0_s3
theorem q_s9_2_half_2_0_0  : (RiemannHypothesis → (∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s)) ∧ ((∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) → RiemannHypothesis) := And.intro (fun (h : RiemannHypothesis) => fun (x₂ : Complex) => fun (h₂ : Q.NontrivRoot x₂) => (show ∀ s : Complex, Complex.re s = 1 / 2 → 1 / 2 ≤ Complex.re s from fun _ h => le_of_eq h.symm) x₂ (RiemannHypothesisProject.RHStatement_iff_mathlib.mpr h x₂ h₂)) (fun (h₃ : ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) => RiemannHypothesisProject.RHStatement_iff_mathlib.mp (fun (x₅ : Complex) => fun (h₄ : Q.NontrivRoot x₅) => q_s9_2_half_1_0_0 x₅ h₄ h₃))
#print axioms q_s9_2_half_2_0_0

-- q_s9_2_error_1_0
noncomputable abbrev q_s9_2_error_1_0_s0  : Q.lowerOrder Q.errorScale Q.slower := Q.errorSmaller
#print axioms q_s9_2_error_1_0_s0
noncomputable abbrev q_s9_2_error_1_0_s1  : Q.lowerOrder Q.slower Q.identityReal := Q.slowerSmall
#print axioms q_s9_2_error_1_0_s1
noncomputable abbrev q_s9_2_error_1_0_s2  : Q.lowerOrder Q.errorScale Q.slower → Q.lowerOrder Q.slower Q.identityReal → Q.lowerOrder Q.errorScale Q.identityReal := fun h k => Asymptotics.IsLittleO.trans h k
#print axioms q_s9_2_error_1_0_s2
noncomputable abbrev q_s9_2_error_1_0_s3  : Q.bigBound Q.psiError Q.errorScale → Q.lowerOrder Q.errorScale Q.identityReal → Q.lowerOrder Q.psiError Q.identityReal := Q.compareErrors _ _
#print axioms q_s9_2_error_1_0_s3
noncomputable abbrev q_s9_2_error_1_0_s4  : Q.lowerOrder Q.psiError Q.identityReal → Q.equivalent Chebyshev.psi Q.identityReal := fun h => h
#print axioms q_s9_2_error_1_0_s4
theorem q_s9_2_error_1_0_0  : Q.bigBound Q.psiError Q.errorScale → Q.equivalent Chebyshev.psi Q.identityReal := fun (h : Q.bigBound Q.psiError Q.errorScale) => (show Q.lowerOrder Q.psiError Q.identityReal → Q.equivalent Chebyshev.psi Q.identityReal from fun h => h) (Q.compareErrors _ _ h ((show Q.lowerOrder Q.errorScale Q.slower → Q.lowerOrder Q.slower Q.identityReal → Q.lowerOrder Q.errorScale Q.identityReal from fun h k => Asymptotics.IsLittleO.trans h k) Q.errorSmaller Q.slowerSmall))
#print axioms q_s9_2_error_1_0_0

-- q_s9_2_error_2_0
noncomputable abbrev q_s9_2_error_2_0_s0  : Real → Real := Q.errorScale
#print axioms q_s9_2_error_2_0_s0
noncomputable abbrev q_s9_2_error_2_0_s1  : Real → Real := Q.slower
#print axioms q_s9_2_error_2_0_s1
noncomputable abbrev q_s9_2_error_2_0_s2  : Q.lowerOrder Q.slower Q.identityReal := Q.slowerSmall
#print axioms q_s9_2_error_2_0_s2
noncomputable abbrev q_s9_2_error_2_0_s3  : Q.lowerOrder Q.errorScale Q.slower := Q.errorSmaller
#print axioms q_s9_2_error_2_0_s3
noncomputable abbrev q_s9_2_error_2_0_s4  : Q.lowerOrder Q.errorScale Q.slower → Q.bigBound Q.slower Q.errorScale → False := Q.slowerNotBounded
#print axioms q_s9_2_error_2_0_s4
theorem q_s9_2_error_2_0_0  : ∃ f : Real → Real, Q.lowerOrder f Q.identityReal ∧ (Q.bigBound f Q.errorScale → False) := Exists.intro Q.slower (And.intro Q.slowerSmall (Q.slowerNotBounded Q.errorSmaller))
#print axioms q_s9_2_error_2_0_0

-- q_s9_2_li_1_0
noncomputable abbrev q_s9_2_li_1_0_s0  : RiemannHypothesis → ∀ s : Complex, Q.NontrivRoot s → Complex.re s = 1 / 2 := RiemannHypothesisProject.RHStatement_iff_mathlib.mpr
#print axioms q_s9_2_li_1_0_s0
noncomputable abbrev q_s9_2_li_1_0_s1  : ∀ s : Complex, Complex.re s = 1 / 2 → Q.liRadius s = 1 := Q.lineRadius
#print axioms q_s9_2_li_1_0_s1
noncomputable abbrev q_s9_2_li_1_0_s2  : ∀ s : Complex, ∀ n : Nat, Q.liRadius s = 1 → 0 ≤ Q.liTerm s n := Q.termPositive
#print axioms q_s9_2_li_1_0_s2
noncomputable abbrev q_s9_2_li_1_0_s3  : ∀ n : Nat, (∀ s : Complex, Q.NontrivRoot s → 0 ≤ Q.liTerm s n) → 0 ≤ Q.liValue n := Q.liSum
#print axioms q_s9_2_li_1_0_s3
theorem q_s9_2_li_1_0_0  : RiemannHypothesis → ∀ n : Nat, 0 < n → 0 ≤ Q.liValue n := fun (h : RiemannHypothesis) => fun (x₂ : Nat) => fun (h₂ : 0 < x₂) => Q.liSum x₂ (fun (x₄ : Complex) => fun (h₃ : Q.NontrivRoot x₄) => Q.termPositive x₄ x₂ (Q.lineRadius x₄ (RiemannHypothesisProject.RHStatement_iff_mathlib.mpr h x₄ h₃)))
#print axioms q_s9_2_li_1_0_0

-- q_s9_2_li_2_0
noncomputable abbrev q_s9_2_li_2_0_s0  : RiemannHypothesis → ∀ n : Nat, 0 < n → 0 ≤ Q.liValue n := q_s9_2_li_1_0_0
#print axioms q_s9_2_li_2_0_s0
noncomputable abbrev q_s9_2_li_2_0_s1  : (∀ n : Nat, 0 < n → 0 ≤ Q.liValue n) → ∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s := fun h _ => RiemannHypothesisProject.ComplexCompactExhaustion.one_half_le_re_of_fullZetaLiCoefficient_nonneg h
#print axioms q_s9_2_li_2_0_s1
noncomputable abbrev q_s9_2_li_2_0_s2  : (RiemannHypothesis → (∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s)) ∧ ((∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) → RiemannHypothesis) := q_s9_2_half_2_0_0
#print axioms q_s9_2_li_2_0_s2
theorem q_s9_2_li_2_0_0  : (RiemannHypothesis → (∀ n : Nat, 0 < n → 0 ≤ Q.liValue n)) ∧ ((∀ n : Nat, 0 < n → 0 ≤ Q.liValue n) → RiemannHypothesis) := And.intro q_s9_2_li_1_0_0 (fun (h : ∀ n : Nat, 0 < n → 0 ≤ Q.liValue n) => q_03_project_right_0_0 _ _ q_s9_2_half_2_0_0 ((show (∀ n : Nat, 0 < n → 0 ≤ Q.liValue n) → (∀ s : Complex, Q.NontrivRoot s → 1 / 2 ≤ Complex.re s) from fun h _ => RiemannHypothesisProject.ComplexCompactExhaustion.one_half_le_re_of_fullZetaLiCoefficient_nonneg h) h))
#print axioms q_s9_2_li_2_0_0

-- q_s9_2_weil_1_0
noncomputable abbrev q_s9_2_weil_1_0_s0  : ∀ n : Nat, Q.weilValue n = 2 * Q.liValue n := Q.weilValueEq
#print axioms q_s9_2_weil_1_0_s0
noncomputable abbrev q_s9_2_weil_1_0_s1  : ∀ n : Nat, 0 ≤ 2 * Q.liValue n → 0 ≤ Q.liValue n := fun n h => nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 2)
#print axioms q_s9_2_weil_1_0_s1
theorem q_s9_2_weil_1_0_0  : (∀ n : Nat, 0 < n → 0 ≤ Q.weilValue n) → ∀ n : Nat, 0 < n → 0 ≤ Q.liValue n := fun (h : ∀ n : Nat, 0 < n → 0 ≤ Q.weilValue n) => fun (x₂ : Nat) => fun (h₂ : 0 < x₂) => (show ∀ n : Nat, 0 ≤ 2 * Q.liValue n → 0 ≤ Q.liValue n from fun n h => nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 2)) x₂ (Eq.rec (motive := fun w _ => 0 ≤ w) (h x₂ h₂) (Q.weilValueEq x₂))
#print axioms q_s9_2_weil_1_0_0

-- q_s9_2_weil_2_0
noncomputable abbrev q_s9_2_weil_2_0_s0  : (RiemannHypothesis → (∀ n : Nat, 0 < n → 0 ≤ Q.liValue n)) ∧ ((∀ n : Nat, 0 < n → 0 ≤ Q.liValue n) → RiemannHypothesis) := q_s9_2_li_2_0_0
#print axioms q_s9_2_weil_2_0_s0
noncomputable abbrev q_s9_2_weil_2_0_s1  : (∀ n : Nat, 0 < n → 0 ≤ Q.weilValue n) → ∀ n : Nat, 0 < n → 0 ≤ Q.liValue n := q_s9_2_weil_1_0_0
#print axioms q_s9_2_weil_2_0_s1
noncomputable abbrev q_s9_2_weil_2_0_s2  : ∀ n : Nat, 0 ≤ Q.liValue n → 0 ≤ 2 * Q.liValue n := fun _ h => mul_nonneg (by norm_num) h
#print axioms q_s9_2_weil_2_0_s2
noncomputable abbrev q_s9_2_weil_2_0_s3  : ∀ n : Nat, Q.weilValue n = 2 * Q.liValue n := Q.weilValueEq
#print axioms q_s9_2_weil_2_0_s3
theorem q_s9_2_weil_2_0_0  : (RiemannHypothesis → (∀ n : Nat, 0 < n → 0 ≤ Q.weilValue n)) ∧ ((∀ n : Nat, 0 < n → 0 ≤ Q.weilValue n) → RiemannHypothesis) := And.intro (fun (h : RiemannHypothesis) => fun (x₂ : Nat) => fun (h₂ : 0 < x₂) => Eq.rec (motive := fun w _ => 0 ≤ w) ((show ∀ n : Nat, 0 ≤ Q.liValue n → 0 ≤ 2 * Q.liValue n from fun _ h => mul_nonneg (by norm_num) h) x₂ (q_03_project_1_0_0 _ _ q_s9_2_li_2_0_0 h x₂ h₂)) (q_05_symm_1_0_0 _ _ _ (Q.weilValueEq x₂))) (fun (h₃ : ∀ n : Nat, 0 < n → 0 ≤ Q.weilValue n) => q_03_project_right_0_0 _ _ q_s9_2_li_2_0_0 (q_s9_2_weil_1_0_0 h₃))
#print axioms q_s9_2_weil_2_0_0

-- q_s9_3_test_1_0
noncomputable abbrev q_s9_3_test_1_0_s1 (p : Polynomial Real) (hg : Q.gwGamma p = 0 → False) : Q.gwLimit p (Q.gwRoots p) := Q.gwExhaust p
#print axioms q_s9_3_test_1_0_s1
noncomputable abbrev q_s9_3_test_1_0_s2 (p : Polynomial Real) (hg : Q.gwGamma p = 0 → False) : Q.gwRoots p = Q.gwPrimes p + Q.gwPoles p + Q.gwGamma p := Q.gwIdentity p
#print axioms q_s9_3_test_1_0_s2
noncomputable abbrev q_s9_3_test_1_0_s3 (p : Polynomial Real) (hg : Q.gwGamma p = 0 → False) : Q.gwLimit p (Q.gwPrimes p + Q.gwPoles p + Q.gwGamma p) → Q.gwLimit p (Q.gwPrimes p + Q.gwPoles p) → Q.gwPrimes p + Q.gwPoles p + Q.gwGamma p = Q.gwPrimes p + Q.gwPoles p := Q.gwUnique p _ _
#print axioms q_s9_3_test_1_0_s3
noncomputable abbrev q_s9_3_test_1_0_s4 (p : Polynomial Real) (hg : Q.gwGamma p = 0 → False) : Q.gwPrimes p + Q.gwPoles p + Q.gwGamma p = Q.gwPrimes p + Q.gwPoles p → Q.gwGamma p = 0 := Q.extraZero _ _
#print axioms q_s9_3_test_1_0_s4
theorem q_s9_3_test_1_0_0 (p : Polynomial Real) (hg : Q.gwGamma p = 0 → False) : Q.gwLimit p (Q.gwPrimes p + Q.gwPoles p) → False := fun (h : Q.gwLimit p (Q.gwPrimes p + Q.gwPoles p)) => hg (Q.extraZero _ _ (Q.gwUnique p _ _ (Eq.rec (motive := fun w _ => Q.gwLimit p w) (Q.gwExhaust p) (Q.gwIdentity p)) h))
#print axioms q_s9_3_test_1_0_0

-- q_s9_3_spectrum_1_0
noncomputable abbrev q_s9_3_spectrum_1_0_s3 (E : Type) [NormedAddCommGroup E] [InnerProductSpace Complex E] (u : Module.End Complex E) (s z : Complex) (hu : Q.symmetricOp u) (hz : Q.eigen u z) (hs : s = Q.shift z) : Q.symmetricOp u → Q.eigen u z → ∃ t : Real, Complex.ofReal t = z := Q.realEigen u z
#print axioms q_s9_3_spectrum_1_0_s3
noncomputable abbrev q_s9_3_spectrum_1_0_s4 (E : Type) [NormedAddCommGroup E] [InnerProductSpace Complex E] (u : Module.End Complex E) (s z : Complex) (hu : Q.symmetricOp u) (hz : Q.eigen u z) (hs : s = Q.shift z) : ∀ t : Real, Complex.re (Q.shift (Complex.ofReal t)) = 1 / 2 := Q.shiftedReal
#print axioms q_s9_3_spectrum_1_0_s4
theorem q_s9_3_spectrum_1_0_0 (E : Type) [NormedAddCommGroup E] [InnerProductSpace Complex E] (u : Module.End Complex E) (s z : Complex) (hu : Q.symmetricOp u) (hz : Q.eigen u z) (hs : s = Q.shift z) : Complex.re s = 1 / 2 := Exists.elim (Q.realEigen u z hu hz) (fun (x : Real) => fun (h : Complex.ofReal x = z) => Eq.rec (motive := fun w _ => Complex.re w = 1 / 2) (Eq.rec (motive := fun w _ => Complex.re (Q.shift w) = 1 / 2) (Q.shiftedReal x) h) (q_05_symm_1_0_0 _ _ _ hs))
#print axioms q_s9_3_spectrum_1_0_0

-- q_s9_3_spectrum_2_0
noncomputable abbrev q_s9_3_spectrum_2_0_s2 (E : Type) [NormedAddCommGroup E] [InnerProductSpace Complex E] (u : Module.End Complex E) (hu : Q.symmetricOp u) (hc : ∀ s : Complex, Q.NontrivRoot s → ∃ z : Complex, Q.eigen u z ∧ s = Q.shift z) : ∀ s : Complex, ∀ z : Complex, Q.symmetricOp u → Q.eigen u z → s = Q.shift z → Complex.re s = 1 / 2 := q_s9_3_spectrum_1_0_0 E u
#print axioms q_s9_3_spectrum_2_0_s2
noncomputable abbrev q_s9_3_spectrum_2_0_s3 (E : Type) [NormedAddCommGroup E] [InnerProductSpace Complex E] (u : Module.End Complex E) (hu : Q.symmetricOp u) (hc : ∀ s : Complex, Q.NontrivRoot s → ∃ z : Complex, Q.eigen u z ∧ s = Q.shift z) : (∀ s : Complex, Q.NontrivRoot s → Complex.re s = 1 / 2) → RiemannHypothesis := RiemannHypothesisProject.RHStatement_iff_mathlib.mp
#print axioms q_s9_3_spectrum_2_0_s3
theorem q_s9_3_spectrum_2_0_0 (E : Type) [NormedAddCommGroup E] [InnerProductSpace Complex E] (u : Module.End Complex E) (hu : Q.symmetricOp u) (hc : ∀ s : Complex, Q.NontrivRoot s → ∃ z : Complex, Q.eigen u z ∧ s = Q.shift z) : RiemannHypothesis := RiemannHypothesisProject.RHStatement_iff_mathlib.mp (fun (x : Complex) => fun (h : Q.NontrivRoot x) => Exists.elim (hc x h) (fun (x₃ : Complex) => fun (h₂ : Q.eigen u x₃ ∧ x = Q.shift x₃) => q_s9_3_spectrum_1_0_0 E u x x₃ hu (q_03_project_1_0_0 _ _ h₂) (q_03_project_right_0_0 _ _ h₂)))
#print axioms q_s9_3_spectrum_2_0_0

-- q_s9_3_ideals_1_0
noncomputable abbrev q_s9_3_ideals_1_0_s1 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (hr : Q.fieldResidue K = Q.fieldResidue L → False) : Q.residueLimit (Q.fieldZeta K) (Q.fieldResidue K) := Q.fieldLimit K
#print axioms q_s9_3_ideals_1_0_s1
noncomputable abbrev q_s9_3_ideals_1_0_s2 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (hr : Q.fieldResidue K = Q.fieldResidue L → False) : Q.residueLimit (Q.fieldZeta L) (Q.fieldResidue L) := Q.fieldLimit L
#print axioms q_s9_3_ideals_1_0_s2
noncomputable abbrev q_s9_3_ideals_1_0_s3 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (hr : Q.fieldResidue K = Q.fieldResidue L → False) : Q.residueLimit (Q.fieldZeta L) (Q.fieldResidue K) → Q.residueLimit (Q.fieldZeta L) (Q.fieldResidue L) → Q.fieldResidue K = Q.fieldResidue L := Q.uniqueResidue _ _ _
#print axioms q_s9_3_ideals_1_0_s3
theorem q_s9_3_ideals_1_0_0 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (hr : Q.fieldResidue K = Q.fieldResidue L → False) : Q.fieldZeta K = Q.fieldZeta L → False := fun (h : Q.fieldZeta K = Q.fieldZeta L) => hr (Q.uniqueResidue _ _ _ (Eq.rec (motive := fun w _ => Q.residueLimit w (Q.fieldResidue K)) (Q.fieldLimit K) h) (Q.fieldLimit L))
#print axioms q_s9_3_ideals_1_0_0

-- q_s9_3_gaps_1_0
noncomputable abbrev q_s9_3_gaps_1_0_s0  : Q.Sample := Q.refSample
#print axioms q_s9_3_gaps_1_0_s0
theorem q_s9_3_gaps_1_0_trial_s0  : Q.onSample Q.refSample := Q.referenceOn
#print axioms q_s9_3_gaps_1_0_trial_s0
noncomputable abbrev q_s9_3_gaps_1_0_s1  : Q.Sample := Q.displaced
#print axioms q_s9_3_gaps_1_0_s1
theorem q_s9_3_gaps_1_0_trial_s1  : Q.onSample Q.displaced → False := Q.displacedOff
#print axioms q_s9_3_gaps_1_0_trial_s1
noncomputable abbrev q_s9_3_gaps_1_0_s2  : Q.heights Q.displaced = Q.heights Q.refSample := Q.sameHeights
#print axioms q_s9_3_gaps_1_0_s2
noncomputable abbrev q_s9_3_gaps_1_0_s3  : ∀ a : Q.Sample, Q.heights a = Q.heights Q.refSample → Q.pairStatistic (Q.heights a) = Q.pairStatistic (Q.heights Q.refSample) := fun _ => congrArg Q.pairStatistic
#print axioms q_s9_3_gaps_1_0_s3
theorem q_s9_3_gaps_1_0_0  : (∀ a : Q.Sample, Q.pairStatistic (Q.heights a) = Q.pairStatistic (Q.heights Q.refSample) → Q.onSample a) → False := fun (h : ∀ a : Q.Sample, Q.pairStatistic (Q.heights a) = Q.pairStatistic (Q.heights Q.refSample) → Q.onSample a) => (show Q.onSample Q.displaced → False from Q.displacedOff) (h Q.displaced ((show ∀ a : Q.Sample, Q.heights a = Q.heights Q.refSample → Q.pairStatistic (Q.heights a) = Q.pairStatistic (Q.heights Q.refSample) from fun _ => congrArg Q.pairStatistic) Q.displaced Q.sameHeights))
#print axioms q_s9_3_gaps_1_0_0

-- q_s9_4_prefix_1_0
noncomputable abbrev q_s9_4_prefix_1_0_s0 (k : Nat) : Nat → Real := Q.truncatedTest k
#print axioms q_s9_4_prefix_1_0_s0
noncomputable abbrev q_s9_4_prefix_1_0_s1 (k : Nat) : Q.prefixOK (Q.truncatedTest k) k := Q.finiteTest k
#print axioms q_s9_4_prefix_1_0_s1
noncomputable abbrev q_s9_4_prefix_1_0_s2 (k : Nat) : Nat := k + 1
#print axioms q_s9_4_prefix_1_0_s2
noncomputable abbrev q_s9_4_prefix_1_0_s3 (k : Nat) : 0 < k + 1 := Nat.succ_pos k
#print axioms q_s9_4_prefix_1_0_s3
noncomputable abbrev q_s9_4_prefix_1_0_s4 (k : Nat) : 0 ≤ Q.truncatedTest k (k + 1) → False := Q.nextTest k
#print axioms q_s9_4_prefix_1_0_s4
theorem q_s9_4_prefix_1_0_0 (k : Nat) : (∀ f : Nat → Real, Q.prefixOK f k → ∀ n : Nat, 0 < n → 0 ≤ f n) → False := fun (h : ∀ f : Nat → Real, Q.prefixOK f k → (∀ n : Nat, 0 < n → 0 ≤ f n)) => Q.nextTest k (h (Q.truncatedTest k) (Q.finiteTest k) (k + 1) (Nat.succ_pos k))
#print axioms q_s9_4_prefix_1_0_0

-- q_s9_4_prefix_2_0
noncomputable abbrev q_s9_4_prefix_2_0_s0  : ∀ n : Nat, ∀ k : Nat, Q.prefixOK Q.liValue k → 0 < n → n ≤ k → 0 ≤ Q.liValue n := fun n _ h hn hnk => h n hn hnk
#print axioms q_s9_4_prefix_2_0_s0
noncomputable abbrev q_s9_4_prefix_2_0_s1  : ∀ n : Nat, n ≤ n := fun _ => le_rfl
#print axioms q_s9_4_prefix_2_0_s1
noncomputable abbrev q_s9_4_prefix_2_0_s2  : (RiemannHypothesis → (∀ n : Nat, 0 < n → 0 ≤ Q.liValue n)) ∧ ((∀ n : Nat, 0 < n → 0 ≤ Q.liValue n) → RiemannHypothesis) := q_s9_2_li_2_0_0
#print axioms q_s9_4_prefix_2_0_s2
theorem q_s9_4_prefix_2_0_0  : (∀ k : Nat, Q.prefixOK Q.liValue k) → RiemannHypothesis := fun (h : ∀ k : Nat, Q.prefixOK Q.liValue k) => q_03_project_right_0_0 _ _ q_s9_2_li_2_0_0 (fun (x₂ : Nat) => fun (h₂ : 0 < x₂) => (show ∀ n : Nat, ∀ k : Nat, Q.prefixOK Q.liValue k → 0 < n → n ≤ k → 0 ≤ Q.liValue n from fun n _ h hn hnk => h n hn hnk) x₂ x₂ (h x₂) h₂ ((show ∀ n : Nat, n ≤ n from fun _ => le_rfl) x₂))
#print axioms q_s9_4_prefix_2_0_0

-- q_s9_4_circle_1_0
noncomputable abbrev q_s9_4_circle_1_0_s0  : Prop := True
#print axioms q_s9_4_circle_1_0_s0
noncomputable abbrev q_s9_4_circle_1_0_s1  : Prop := False
#print axioms q_s9_4_circle_1_0_s1
theorem q_s9_4_circle_1_0_0  : (∀ p : Prop, ∀ r : Prop, (p → r) ∧ (r → p) → p) → False := fun (h : ∀ p : Prop, ∀ r : Prop, (p → r) ∧ (r → p) → p) => h False False (And.intro (fun (h₂ : False) => h₂) (fun (h₂ : False) => h₂))
#print axioms q_s9_4_circle_1_0_0

-- q_s9_4_audit_1_0
noncomputable abbrev q_s9_4_audit_1_0_s0 (P R : Prop) : Q.Draft P R := Q.draftA P R
#print axioms q_s9_4_audit_1_0_s0
noncomputable abbrev q_s9_4_audit_1_0_s1 (P R : Prop) : Q.Draft P R := Q.draftB P R
#print axioms q_s9_4_audit_1_0_s1
noncomputable abbrev q_s9_4_audit_1_0_s2 (P R : Prop) : ∀ a : Q.Draft P R, ∀ b : Q.Draft P R, a = b := Q.sameProof
#print axioms q_s9_4_audit_1_0_s2
theorem q_s9_4_audit_1_0_0 (P R : Prop) : Q.draftA P R = Q.draftB P R := Q.sameProof (Q.draftA P R) (Q.draftB P R)
#print axioms q_s9_4_audit_1_0_0

-- q_s9_4_audit_2_0
noncomputable abbrev q_s9_4_audit_2_0_s2 (P R : Prop) (h : ((P ∨ R → False) → False)) (hp : P → False) : ((P ∨ R → False) → False) → (P → False) → (R → False) → False := Q.draftA P R
#print axioms q_s9_4_audit_2_0_s2
noncomputable abbrev q_s9_4_audit_2_0_s3 (P R : Prop) (h : ((P ∨ R → False) → False)) (hp : P → False) : ((P ∨ R → False) → False) → (P → False) → (R → False) → False := Q.draftB P R
#print axioms q_s9_4_audit_2_0_s3
theorem q_s9_4_audit_2_0_0 (P R : Prop) (h : ((P ∨ R → False) → False)) (hp : P → False) : (R → False) → False := Q.draftB P R h hp
#print axioms q_s9_4_audit_2_0_0

-- q_s9_4_audit_3_0
noncomputable abbrev q_s9_4_audit_3_0_s2 (P R : Prop) (h : ((P ∨ R → False) → False)) (hp : P → False) : ((P ∨ R → False) → False) → P ∨ R := Q.extractOr P R
#print axioms q_s9_4_audit_3_0_s2
theorem q_s9_4_audit_3_0_0 (P R : Prop) (h : ((P ∨ R → False) → False)) (hp : P → False) : (R → False) → False := fun (h₂ : R → False) => h ((fun z₀ => Or.elim z₀ hp h₂))
#print axioms q_s9_4_audit_3_0_0
