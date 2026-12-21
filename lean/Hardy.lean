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
