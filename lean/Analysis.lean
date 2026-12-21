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
