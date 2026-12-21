noncomputable section
namespace Q
open Complex ComplexConjugate Set MeasureTheory Filter TauCeti TauCeti.LFunctions
open scoped Real Topology Interval

-- Use the right-continuous count, including the upper endpoint with multiplicity.
def countZeta (T : ℝ) : ℝ := riemannZetaData.zeroCountingFunction T
def mainTerm (T : ℝ) := T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))
def goodHeight (T : ℝ) := ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0
def phase (T : ℝ) := riemannSiegelTheta T / π + 1
def fluctuation := riemannZetaS

-- A single logarithm of the elementary and gamma factors along the upper path.
private def zone := {s : ℂ | 0 < s.re ∧ s - 1 ∈ slitPlane}
private theorem zoneOpen : IsOpen zone :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter
    (isOpen_slitPlane.preimage (continuous_id.sub (continuous_const (y := (1 : ℂ)))))

private def logFactor (s : ℂ) :=
  log s + log (s - 1) + (Real.log π : ℂ) * (-s / 2) + logGamma (s / 2)

private theorem zoneHalf {s : ℂ} (h : s ∈ zone) : s / 2 ∈ slitPlane :=
  Or.inl (by simpa using half_pos h.1)

private theorem logFactorDiff : DifferentiableOn ℂ logFactor zone := by
  intro z hz
  have h₁ : DifferentiableAt ℂ (fun s : ℂ ↦ log s) z :=
    differentiableAt_id.clog (Or.inl hz.1)
  have h₂ : DifferentiableAt ℂ (fun s : ℂ ↦ log (s - 1)) z :=
    (differentiableAt_id.sub_const 1).clog hz.2
  have h₃ : DifferentiableAt ℂ (fun s : ℂ ↦ logGamma (s / 2)) z :=
    (hasDerivAt_logGamma (zoneHalf hz)).differentiableAt.comp z
      (differentiableAt_id.div_const 2)
  exact (((h₁.add h₂).add ((differentiableAt_id.neg.div_const 2).const_mul
    (Real.log π : ℂ))).add h₃).differentiableWithinAt

private theorem completion_eq {s : ℂ} (h : s ∈ zone) :
    zetaEntireCompletion s = exp (logFactor s) * riemannZeta s := by
  have hs : s ≠ 0 := ne_of_apply_ne Complex.re (ne_of_gt h.1)
  have ht : s - 1 ≠ 0 := slitPlane_ne_zero h.2
  have he : exp (logFactor s) = s * (s - 1) * Gammaℝ s := by
    rw [logFactor, exp_add, exp_add, exp_add, exp_log hs, exp_log ht,
      exp_logGamma (zoneHalf h), Gammaℝ_def, cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
      ofReal_log Real.pi_pos.le, mul_assoc]
  rw [zetaEntireCompletion_eq_mul hs (sub_ne_zero.mp ht), he,
    riemannZeta_def_of_ne_zero hs]
  field_simp [Gammaℝ_ne_zero_of_re_pos h.1]

private theorem deriv_split {s : ℂ} (h : s ∈ zone) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaEntireCompletion s = deriv logFactor s + logDeriv riemannZeta s := by
  have e : zetaEntireCompletion =ᶠ[𝓝 s] (fun w ↦ exp (logFactor w)) * riemannZeta := by
    filter_upwards [zoneOpen.mem_nhds h] with w hw using completion_eq hw
  have hd := logFactorDiff.differentiableAt (zoneOpen.mem_nhds h)
  have hf := hd.hasDerivAt.cexp
  rw [((logDeriv_congr_nhds e).self_of_nhds), logDeriv_mul (f := fun w ↦ exp (logFactor w)) s (exp_ne_zero _) hz hf.differentiableAt
    (differentiableAt_riemannZeta (sub_ne_zero.mp (slitPlane_ne_zero h.2))),
    logDeriv_apply, hf.deriv]
  field_simp [exp_ne_zero]

private theorem path_zone {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : t ∈ [[(0 : ℝ), 2]]) :
    riemannZetaSPath T t ∈ zone := by
  rw [uIcc_of_le zero_le_two] at ht
  rcases le_total t 1 with h | h
  · rw [riemannZetaSPath_of_le_one h]
    exact ⟨by simp, Or.inl (by simp)⟩
  · rw [riemannZetaSPath_of_one_le h]
    refine ⟨?_, Or.inr ?_⟩
    · simp
      linarith [ht.2]
    · simpa using hT.ne'

private theorem logFactor_endpoint {T : ℝ} (hT : 0 < T) :
    (logFactor (1/2 + T*I) - logFactor 2).im = π + riemannSiegelTheta T := by
  have hz : 0 < (1/2 + T*I : ℂ).im := by simpa
  have hs : (1/2 + T*I : ℂ) - 1 = -conj (1/2 + T*I : ℂ) := by
    simp [map_ofNat]
    ring
  have ha : arg (1/2 + T*I : ℂ) ≠ π :=
    (arg_lt_pi_iff.mpr (Or.inr hz.ne')).ne
  have hadd : arg ((1/2 + T*I : ℂ) - 1) = -arg (1/2 + T*I : ℂ) + π := by
    rw [hs, arg_neg_eq_arg_add_pi_of_im_neg (by simpa), arg_conj, ite_eq_right ha]
  have hg : (1/2 + T*I : ℂ) / 2 = 1/4 + T/2*I := by ring
  have h1 : (logGamma 1).im = 0 := by
    simp
  have h2 : (log 2).im = 0 := by
    simpa only [ofReal_ofNat, ofReal_im] using congrArg im (ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)).symm
  rw [riemannSiegelTheta_eq_im_logGamma_sub, logFactor, logFactor, hg, sub_im,
    add_im, add_im, add_im, log_im, log_im, hadd]
  norm_num [h1, h2, show (2 : ℂ) - 1 = 1 by norm_num]
  ring

theorem countPhase (T : ℝ) (ht : 0 < T) (ha : goodHeight T) :
    countZeta T = phase T + fluctuation T := by
  have hp := isPiecewiseC1On_riemannZetaSPath T
  have hu : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le zero_le_two
  have hpath := path_zone ht
  have hn : ∀ t ∈ [[(0 : ℝ), 2]], riemannZeta (riemannZetaSPath T t) ≠ 0 :=
    fun t ht' ↦ riemannZeta_riemannZetaSPath_ne_zero ha (hu ▸ ht').2
  have hi := hp.absolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_logDeriv
    (fun t _ ↦ analyticOn_riemannZeta _ (riemannZetaSPath_ne_one ht.ne' t)) hn
  have hj := hp.intervalIntegrable_deriv.smul_continuousOn
    ((logFactorDiff.deriv zoneOpen).continuousOn.comp hp.continuousOn (fun t ht' ↦ hpath t ht'))
  simp only [Function.comp_def] at hj
  have hN := pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion ht.le ha
  have he : ∀ t ∈ [[(0 : ℝ), 2]], deriv (riemannZetaSPath T) t •
      logDeriv zetaEntireCompletion (riemannZetaSPath T t) =
      deriv (riemannZetaSPath T) t • deriv logFactor (riemannZetaSPath T t) +
      deriv (riemannZetaSPath T) t • logDeriv riemannZeta (riemannZetaSPath T t) := by
    intro t ht'
    rw [deriv_split (hpath t ht') (hn t ht'), smul_add]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_add hj hi,
    hp.absolutelyContinuousOnInterval.integral_deriv_smul_deriv_comp_eq_sub
      zoneOpen logFactorDiff hpath, riemannZetaSPath_two, riemannZetaSPath_zero, add_im,
      logFactor_endpoint ht] at hN
  rw [countZeta, phase, fluctuation, riemannZetaS_def]
  field_simp [Real.pi_ne_zero]
  linarith

def large (T : ℝ) := Real.exp 1 ≤ T
def countError (T : ℝ) := |countZeta T - mainTerm T|
def phaseError (T : ℝ) := |phase T - mainTerm T|
def argError (T : ℝ) := |fluctuation T|
def logBound (c T : ℝ) := c * Real.log T

theorem largePos (T : ℝ) (ht : large T) : 0 < T := (Real.exp_pos 1).trans_le ht
theorem phaseBound (T : ℝ) (ht : large T) : phaseError T ≤ 1 := by
  obtain ⟨hl,hu⟩ := riemannSiegelTheta_div_pi_add_one_sub_bounds ht
  have ht' : 2 < T := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) ht
  have : 1 / (40 * T) ≤ 1 / 8 := by gcongr; linarith
  unfold phaseError phase mainTerm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem argumentBound : ∃ c : ℝ, ∀ T : ℝ, large T → goodHeight T → argError T ≤ logBound c T := by
  obtain ⟨c,hc⟩ := exists_abs_riemannZetaS_le_mul_log
  exact ⟨c, fun T h => hc T (le_trans (by linarith [Real.exp_one_gt_d9]) h)⟩

theorem splitError (T : ℝ) (h : countZeta T = phase T + fluctuation T) :
    countError T ≤ phaseError T + argError T := by
  unfold countError phaseError argError
  rw [h, add_sub_right_comm]
  exact abs_add_le _ _

theorem mergeBounds (T c : ℝ) (h : phaseError T ≤ 1) (h' : argError T ≤ logBound c T) :
    phaseError T + argError T ≤ 1 + logBound c T := add_le_add h h'
theorem absorbOne (T c : ℝ) (h : large T) : 1 + logBound c T ≤ logBound (c+1) T := by
  have hh := Real.log_le_log (Real.exp_pos 1) h
  rw [Real.log_exp] at hh
  unfold logBound
  linarith

-- Heights meeting a zero form a countable set. There are good heights arbitrarily
-- close on the right, where the endpoint convention makes N continuous.
def approach (T : ℝ) := ∃ᶠ u in 𝓝[>] T, goodHeight u
theorem avoidNearby (T : ℝ) : approach T := by
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete isDiscrete_riemannZetaZeros
  have hd := (hc.image Complex.im).dense_compl ℝ
  intro h
  obtain ⟨y,hy,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨u,hu,ht⟩ := hd.exists_between hy
  apply hs ht
  intro σ _ he
  exact hu ⟨σ + u * I, mem_riemannZetaZeros.mpr he, by simp⟩

def rightLimit (T : ℝ) := Tendsto countZeta (𝓝[>] T) (𝓝 (countZeta T))
theorem countRight (T : ℝ) : rightLimit T := by
  have h := riemannZetaData.eventuallyEq_zeroCountingFunction_nhdsGE T
  have ht : countZeta =ᶠ[𝓝[>] T] fun _ ↦ countZeta T := by
    filter_upwards [h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with x hx
    exact congrArg Nat.cast hx
  exact tendsto_const_nhds.congr' ht.symm

theorem passToHeight (c T : ℝ) (h : large T) (ha : approach T) (hr : rightLimit T)
    (hc : ∀ u : ℝ, large u → goodHeight u → countError u ≤ logBound c u) :
    countError T ≤ logBound c T := by
  have hp := largePos T h
  have hm : ContinuousAt mainTerm T := by
    unfold mainTerm
    fun_prop (disch := positivity)
  have he : Tendsto countError (𝓝[>] T) (𝓝 (countError T)) :=
    ((show Tendsto countZeta (𝓝[>] T) _ from hr).sub hm.continuousWithinAt.tendsto).abs
  have hl : ContinuousAt (logBound c) T := by
    unfold logBound
    fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto_of_frequently he hl.continuousWithinAt.tendsto
  exact (Filter.Frequently.and_eventually ha self_mem_nhdsWithin).mono
    fun u hu ↦ hc u (le_trans h (le_of_lt hu.2)) hu.1

def more (c : ℝ) := c + 1
def windowCount (a T : ℝ) : ℝ :=
  TauCeti.zeroCount riemannZetaData.completed univ
    ((Icc 0 1 ×ℂ Ioc 0 T) ∩ {s : ℂ | a < s.re})

theorem windowLe (a T : ℝ) : windowCount a T ≤ countZeta T := by
  apply Nat.cast_le.mpr
  rw [AnalyticLFunctionData.zeroCountingFunction_def]
  apply zeroCount_mono inter_subset_left
  exact zeroCount_support_finite_of_subset_reProdIm_Icc (subset_univ _)
    (fun z hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2⟩)

theorem countInterval (c T : ℝ) (h : countError T ≤ logBound c T) :
    mainTerm T - logBound c T ≤ countZeta T ∧ countZeta T ≤ mainTerm T + logBound c T := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith
end Q
end
