import New.Reduction.OneSidedBound
import New.Reduction.Zeros.Criterion
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.ZetaZeros
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Backlund
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Asymptotics
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz
import TauCeti.NumberTheory.LSeries.RiemannZeta.ExplicitFormula
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.OneSided
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation

set_option autoImplicit false
set_option maxRecDepth 4000
set_option linter.unusedVariables false

noncomputable section
open Asymptotics Filter DirichletCharacter

namespace Q

-- Match the scale and the error term in the course's earlier analysis workspace.
def errorScale (x : ℝ) := Real.sqrt x * (Real.log x)^2
def psiError (x : ℝ) := Chebyshev.psi x - x
def bigBound (f g : ℝ → ℝ) := f =O[atTop] g
def powerScale (e x : ℝ) := x ^ (1/2 + e)
def psiUpper (e C : ℝ) := ∀ᶠ x in atTop, psiError x ≤ C * powerScale e x

theorem logToPower (e : ℝ) (he : 0 < e) : bigBound errorScale (powerScale e) := by
  have h := (isBigO_refl Real.sqrt atTop).mul_isLittleO (isLittleO_log_rpow_rpow_atTop 2 he)
  refine h.isBigO.congr' ?_ ?_
  · filter_upwards with x
    norm_num [errorScale]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [powerScale, Real.sqrt_eq_rpow, Real.rpow_add hx]

theorem upperFromNorm (e : ℝ) (h : bigBound psiError (powerScale e)) : ∃ C, psiUpper e C := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with x hx hpos
  rw [Real.norm_of_nonneg (show 0 ≤ powerScale e x from Real.rpow_nonneg hpos _), Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans hx

-- Use the character induced from the trivial character of conductor 1.
def residue : ℕ := 18480 / 2 - 1
def principal := changeLevel (one_dvd 18480) (1 : DirichletCharacter ℂ 1)
def lifted (s : ℂ) := principal.LFunction s
def factors (s : ℂ) := ∏ p ∈ (18480 : ℕ).primeFactors,
    (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-s))

theorem lifted_eq (s : ℂ) (hne : s ≠ 1) : lifted s = riemannZeta s * factors s := by
  unfold lifted principal factors
  rw [LFunction_changeLevel _ _ (Or.inr hne), LFunction_modOne_eq]

def exponent (e : ℝ) := -1 / 2 + e
theorem adjust (b e : ℝ) (h : e + 1/2 = b) : exponent e = b - 1 := by
  unfold exponent
  linarith

theorem mirrorLe (s : ℂ) (h : (1-s).re ≤ 1/2) : 1/2 ≤ s.re := by
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

def notTrivial (s : ℂ) := ¬∃ n : ℕ, s = -2 * (n + 1)
def zero (s : ℂ) := riemannZeta s = 0 ∧ notTrivial s ∧ s ≠ 1
theorem assemble (h : ∀ s : ℂ, zero s → s.re = 1/2) : RiemannHypothesis :=
  fun s hz ht hne => h s ⟨hz, ht, hne⟩

end Q
end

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

noncomputable section
open Filter
namespace Q

def inClass (d : Nat.Primes) := (d : ℕ) ≡ residue [MOD 18480]
def realIndex (n : ℕ) : ℝ := n
def weight (d : Nat.Primes) (n : ℕ) := New.lambdaKResidueClass d 18480 n
def baseWeight (n : ℕ) := ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 18480) n
def character (d : Nat.Primes) (n : ℕ) : ℝ := New.chiK d n
def bound (d : Nat.Primes) (a t : ℝ) :=
  ∀ᶠ x : ℝ in atTop, New.primeRemainder d 18480 x ≤ a * x ^ t
def fixedA : ℝ := 128 * (Nat.totient 18480 : ℝ) + 32

theorem expandWeight (d : Nat.Primes) (n : ℕ) :
    weight d n = baseWeight n * (1 - character d n) := rfl

-- Specialize the external estimate, without invoking its GRH corollary.
theorem primeEstimate (d : Nat.Primes) (hd : inClass d) (e : ℝ) (he : 0 < e) :
    bound d fixedA (exponent e) :=
  New.eventually_primeRemainder_le_mul_rpow (dvd_refl 18480) hd he

-- The character here is the one induced from level 1, not an assumed nonvanishing result.
def forPrimes (b : ℝ) := ∀ d : Nat.Primes, inClass d → ∃ a : ℝ, bound d a (b - 1)

theorem criterion (s : ℂ) (b : ℝ) (hr : residue % 8 = 7 ∧ residue.Coprime 18480)
    (hb : 1/2 < b) (est : forPrimes b) (hs : b < s.re) (hne : s ≠ 1) : lifted s ≠ 0 :=
  New.LFunction_ne_zero_of_primeRemainder_le (by decide : 8 ∣ 18480) hr.1 hr.2 hb est principal hne hs

end Q
end

noncomputable section
namespace Q
open MeasureTheory Set TauCeti TauCeti.LFunctions TauCeti.PrimitiveDirichletCharacter

-- The smoothed sum has weight y/n - 1. Its last term vanishes at a jump.
def smoothSum (y : ℝ) := rieszSum (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) y
def smoothShift (y : ℝ) : ℂ :=
  (y : ℂ) * (1 + (Real.eulerMascheroniConstant : ℂ)) - (y : ℂ) * Real.log y
def primeSide := (1 : PrimitiveDirichletCharacter).rieszRemainder
def zeroSide := riemannZetaRieszZeroSide
def smoothedZeros (y : ℝ) := rieszZeroSeries zetaEntireCompletion y
def correction (y : ℝ) := rieszGammaCorrection 2 2 y + (Real.log (2 * Real.pi) : ℂ)
def kernelTransform (f : ℝ → ℂ) (s : ℂ) := ∫ y : ℝ in Ioi 1, f y * (y : ℂ) ^ (-s-1)
def commonTransform := rieszRemainderMellin riemannZeta
def admissible (f : ℝ → ℂ) :=
  ContinuousOn f (Ici 1) ∧ IntegrableOn (fun y : ℝ ↦ f y * (y : ℂ) ^ (-(2 : ℂ)-1)) (Ioi 1)

theorem primeExpanded (y : ℝ) : primeSide y = smoothSum y + smoothShift y := rieszRemainder_one y
theorem zerosExpanded (y : ℝ) : zeroSide y = smoothedZeros y + correction y := by
  rw [zeroSide, riemannZetaRieszZeroSide_def, add_assoc]
  rfl
theorem transformPrimes (s : ℂ) (h : 1 < s.re) :
    kernelTransform primeSide s = commonTransform s := by
  unfold kernelTransform primeSide commonTransform
  rw [integral_rieszRemainder_mul_cpow _ h, LFunction_character_one]
theorem transformZeros (s : ℂ) (h : 1 < s.re) :
    kernelTransform zeroSide s = commonTransform s :=
  integral_riemannZetaRieszZeroSide_mul_cpow h

theorem primeReady : admissible primeSide :=
  ⟨(continuous_rieszRemainder 1).continuousOn,
    integrableOn_rieszRemainder_mul_cpow 1 (s := 2) (by norm_num)⟩
theorem zerosReady : admissible zeroSide :=
  ⟨continuousOn_riemannZetaRieszZeroSide,
    integrableOn_riemannZetaRieszZeroSide_mul_cpow (s := 2) (by norm_num)⟩

-- The learner supplies the equality on the whole vertical line.
theorem matchTransforms (f g : ℝ → ℂ) (hf : admissible f) (hg : admissible g)
    (hm : ∀ s : ℂ, s.re = 2 → kernelTransform f s = kernelTransform g s)
    (y : ℝ) (hy : 1 ≤ y) : f y = g y := by
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one hf.1 hg.1 ?_ ?_ ?_ hy
  · simpa only [Complex.ofReal_ofNat, smul_eq_mul, mul_comm] using hf.2
  · simpa only [Complex.ofReal_ofNat, smul_eq_mul, mul_comm] using hg.2
  · intro s hs
    simp_rw [smul_eq_mul, mul_comm (_ ^ _)]
    exact hm s hs
end Q
end


-- q_s8_8_riesz_1_0
noncomputable abbrev q_s8_8_riesz_1_0_s0  : ∀ s : Complex, Complex.re s = 2 → 1 < Complex.re s := fun _ h => h.symm ▸ (one_lt_two : (1 : ℝ) < 2)

noncomputable abbrev q_s8_8_riesz_1_0_s1  : ∀ s : Complex, 1 < Complex.re s → Q.kernelTransform Q.primeSide s = Q.commonTransform s := Q.transformPrimes

noncomputable abbrev q_s8_8_riesz_1_0_s2  : ∀ s : Complex, 1 < Complex.re s → Q.kernelTransform Q.zeroSide s = Q.commonTransform s := Q.transformZeros

theorem q_s8_8_riesz_1_0_0  : ∀ s : Complex, Complex.re s = 2 → Q.kernelTransform Q.primeSide s = Q.kernelTransform Q.zeroSide s := fun (x : Complex) => fun (h : Complex.re x = 2) => Eq.trans (Q.transformPrimes x ((show ∀ s : Complex, Complex.re s = 2 → 1 < Complex.re s from fun _ h => h.symm ▸ (one_lt_two : (1 : ℝ) < 2)) x h)) (Eq.symm (Q.transformZeros x ((show ∀ s : Complex, Complex.re s = 2 → 1 < Complex.re s from fun _ h => h.symm ▸ (one_lt_two : (1 : ℝ) < 2)) x h)))


-- q_s8_8_riesz_2_0
noncomputable abbrev q_s8_8_riesz_2_0_s1 (y : Real) (hy : 1 ≤ y) : Q.admissible Q.primeSide := Q.primeReady

noncomputable abbrev q_s8_8_riesz_2_0_s2 (y : Real) (hy : 1 ≤ y) : Q.admissible Q.zeroSide := Q.zerosReady

noncomputable abbrev q_s8_8_riesz_2_0_s3 (y : Real) (hy : 1 ≤ y) : ∀ s : Complex, Complex.re s = 2 → Q.kernelTransform Q.primeSide s = Q.kernelTransform Q.zeroSide s := q_s8_8_riesz_1_0_0

noncomputable abbrev q_s8_8_riesz_2_0_s4 (y : Real) (hy : 1 ≤ y) : Q.admissible Q.primeSide → Q.admissible Q.zeroSide → (∀ s : Complex, Complex.re s = 2 → Q.kernelTransform Q.primeSide s = Q.kernelTransform Q.zeroSide s) → 1 ≤ y → Q.primeSide y = Q.zeroSide y := fun a b h => Q.matchTransforms Q.primeSide Q.zeroSide a b h y

noncomputable abbrev q_s8_8_riesz_2_0_s5 (y : Real) (hy : 1 ≤ y) : Q.primeSide y = Q.smoothSum y + Q.smoothShift y := Q.primeExpanded y

noncomputable abbrev q_s8_8_riesz_2_0_s6 (y : Real) (hy : 1 ≤ y) : Q.zeroSide y = Q.smoothedZeros y + Q.correction y := Q.zerosExpanded y

noncomputable abbrev q_s8_8_riesz_2_0_s7 (y : Real) (hy : 1 ≤ y) : Q.smoothSum y + Q.smoothShift y = Q.smoothedZeros y + Q.correction y → Q.smoothSum y = Q.smoothedZeros y + Q.correction y - Q.smoothShift y := eq_sub_of_add_eq

theorem q_s8_8_riesz_2_0_0 (y : Real) (hy : 1 ≤ y) : Q.smoothSum y = Q.smoothedZeros y + Q.correction y - Q.smoothShift y := eq_sub_of_add_eq (Eq.trans (Eq.symm (Q.primeExpanded y)) (Eq.trans ((show Q.admissible Q.primeSide → Q.admissible Q.zeroSide → (∀ s : Complex, Complex.re s = 2 → Q.kernelTransform Q.primeSide s = Q.kernelTransform Q.zeroSide s) → 1 ≤ y → Q.primeSide y = Q.zeroSide y from fun a b h => Q.matchTransforms Q.primeSide Q.zeroSide a b h y) Q.primeReady Q.zerosReady q_s8_8_riesz_1_0_0 hy) (Q.zerosExpanded y)))


-- q_s8_9_rvm_1_0
noncomputable abbrev q_s8_9_rvm_1_0_s3 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : Q.large t → 0 < t := Q.largePos t

noncomputable abbrev q_s8_9_rvm_1_0_s4 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : 0 < t → Q.goodHeight t → Q.countZeta t = Q.phase t + Q.fluctuation t := Q.countPhase t

noncomputable abbrev q_s8_9_rvm_1_0_s5 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : Q.countZeta t = Q.phase t + Q.fluctuation t → Q.countError t ≤ Q.phaseError t + Q.argError t := Q.splitError t

noncomputable abbrev q_s8_9_rvm_1_0_s6 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : Q.large t → Q.phaseError t ≤ 1 := Q.phaseBound t

noncomputable abbrev q_s8_9_rvm_1_0_s7 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : Q.phaseError t ≤ 1 → Q.argError t ≤ Q.logBound c t → Q.phaseError t + Q.argError t ≤ 1 + Q.logBound c t := Q.mergeBounds t c

noncomputable abbrev q_s8_9_rvm_1_0_s8 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : Q.large t → 1 + Q.logBound c t ≤ Q.logBound (Q.more c) t := Q.absorbOne t c

theorem q_s8_9_rvm_1_0_0 (t c : Real) (ht : Q.large t) (ha : Q.goodHeight t) (hc : Q.argError t ≤ Q.logBound c t) : Q.countError t ≤ Q.logBound (Q.more c) t := le_trans (Q.splitError t (Q.countPhase t (Q.largePos t ht) ha)) (le_trans (Q.mergeBounds t c (Q.phaseBound t ht) hc) (Q.absorbOne t c ht))


-- q_s8_9_rvm_2_0
noncomputable abbrev q_s8_9_rvm_2_0_s0  : ∃ c : Real, ∀ t : Real, Q.large t → Q.goodHeight t → Q.argError t ≤ Q.logBound c t := Q.argumentBound

noncomputable abbrev q_s8_9_rvm_2_0_s1  : Real → Real := Q.more

noncomputable abbrev q_s8_9_rvm_2_0_s2  : ∀ t : Real, ∀ c : Real, Q.large t → Q.goodHeight t → Q.argError t ≤ Q.logBound c t → Q.countError t ≤ Q.logBound (Q.more c) t := q_s8_9_rvm_1_0_0

theorem q_s8_9_rvm_2_0_0  : ∃ c : Real, ∀ t : Real, Q.large t → Q.goodHeight t → Q.countError t ≤ Q.logBound c t := Exists.elim Q.argumentBound (fun (x : Real) => fun (h : ∀ t : Real, Q.large t → Q.goodHeight t → Q.argError t ≤ Q.logBound x t) => Exists.intro (Q.more x) (fun (x₃ : Real) => fun (h₂ : Q.large x₃) => fun (h₃ : Q.goodHeight x₃) => q_s8_9_rvm_1_0_0 x₃ x h₂ h₃ (h x₃ h₂ h₃)))


-- q_s8_9_rvm_3_0
noncomputable abbrev q_s8_9_rvm_3_0_s0  : ∃ c : Real, ∀ t : Real, Q.large t → Q.goodHeight t → Q.countError t ≤ Q.logBound c t := q_s8_9_rvm_2_0_0

noncomputable abbrev q_s8_9_rvm_3_0_s1  : ∀ t : Real, Q.approach t := Q.avoidNearby

noncomputable abbrev q_s8_9_rvm_3_0_s2  : ∀ t : Real, Q.rightLimit t := Q.countRight

noncomputable abbrev q_s8_9_rvm_3_0_s3  : ∀ c : Real, ∀ t : Real, Q.large t → Q.approach t → Q.rightLimit t → (∀ u : Real, Q.large u → Q.goodHeight u → Q.countError u ≤ Q.logBound c u) → Q.countError t ≤ Q.logBound c t := Q.passToHeight

theorem q_s8_9_rvm_3_0_0  : ∃ c : Real, ∀ t : Real, Q.large t → Q.countError t ≤ Q.logBound c t := Exists.elim q_s8_9_rvm_2_0_0 (fun (x : Real) => fun (h : ∀ t : Real, Q.large t → Q.goodHeight t → Q.countError t ≤ Q.logBound x t) => Exists.intro x (fun (x₃ : Real) => fun (h₂ : Q.large x₃) => Q.passToHeight x x₃ h₂ (Q.avoidNearby x₃) (Q.countRight x₃) h))


-- q_s8_9_rvm_4_0
noncomputable abbrev q_s8_9_rvm_4_0_s0 (a t : Real) (ht : Q.large t) : Real := t

noncomputable abbrev q_s8_9_rvm_4_0_s2 (a t : Real) (ht : Q.large t) : ∃ c : Real, ∀ t : Real, Q.large t → Q.countError t ≤ Q.logBound c t := q_s8_9_rvm_3_0_0

noncomputable abbrev q_s8_9_rvm_4_0_s3 (a t : Real) (ht : Q.large t) : ∀ c : Real, Q.countError t ≤ Q.logBound c t → Q.mainTerm t - Q.logBound c t ≤ Q.countZeta t ∧ Q.countZeta t ≤ Q.mainTerm t + Q.logBound c t := fun c => Q.countInterval c t

noncomputable abbrev q_s8_9_rvm_4_0_s4 (a t : Real) (ht : Q.large t) : Q.windowCount a t ≤ Q.countZeta t := Q.windowLe a t

theorem q_s8_9_rvm_4_0_0 (a t : Real) (ht : Q.large t) : ∃ c : Real, Q.mainTerm t - Q.logBound c t ≤ Q.countZeta t ∧ Q.windowCount a t ≤ Q.mainTerm t + Q.logBound c t := Exists.elim q_s8_9_rvm_3_0_0 (fun (x : Real) => fun (h : ∀ t : Real, Q.large t → Q.countError t ≤ Q.logBound x t) => Exists.intro x (And.intro (And.left ((show ∀ c : Real, Q.countError t ≤ Q.logBound c t → Q.mainTerm t - Q.logBound c t ≤ Q.countZeta t ∧ Q.countZeta t ≤ Q.mainTerm t + Q.logBound c t from fun c => Q.countInterval c t) x (h t ht))) (le_trans (Q.windowLe a t) (And.right ((show ∀ c : Real, Q.countError t ≤ Q.logBound c t → Q.mainTerm t - Q.logBound c t ≤ Q.countZeta t ∧ Q.countZeta t ≤ Q.mainTerm t + Q.logBound c t from fun c => Q.countInterval c t) x (h t ht))))))


-- q_s9_5_epsilon_1_0
noncomputable abbrev q_s9_5_epsilon_1_0_s0  : ∀ e : Real, 0 < e → Q.bigBound Q.errorScale (Q.powerScale e) := Q.logToPower

noncomputable abbrev q_s9_5_epsilon_1_0_s1  : ∀ e : Real, Q.bigBound Q.psiError Q.errorScale → Q.bigBound Q.errorScale (Q.powerScale e) → Q.bigBound Q.psiError (Q.powerScale e) := fun _ h k => Asymptotics.IsBigO.trans h k

noncomputable abbrev q_s9_5_epsilon_1_0_s2  : ∀ e : Real, Q.bigBound Q.psiError (Q.powerScale e) → ∃ c : Real, Q.psiUpper e c := Q.upperFromNorm

theorem q_s9_5_epsilon_1_0_0  : Q.bigBound Q.psiError Q.errorScale → ∀ e : Real, 0 < e → ∃ c : Real, Q.psiUpper e c := fun (h : Q.bigBound Q.psiError Q.errorScale) => fun (x₂ : Real) => fun (h₂ : 0 < x₂) => Q.upperFromNorm x₂ ((show ∀ e : Real, Q.bigBound Q.psiError Q.errorScale → Q.bigBound Q.errorScale (Q.powerScale e) → Q.bigBound Q.psiError (Q.powerScale e) from fun _ h k => Asymptotics.IsBigO.trans h k) x₂ h (Q.logToPower x₂ h₂))


-- q_s9_5_epsilon_2_0
noncomputable abbrev q_s9_5_epsilon_2_0_s0  : (∀ e : Real, 0 < e → ∃ c : Real, Q.psiUpper e c) → RiemannHypothesis := TauCeti.riemannHypothesis_of_eventually_psi_sub_le_rpow

noncomputable abbrev q_s9_5_epsilon_2_0_s1  : Q.bigBound Q.psiError Q.errorScale → ∀ e : Real, 0 < e → ∃ c : Real, Q.psiUpper e c := q_s9_5_epsilon_1_0_0

theorem q_s9_5_epsilon_2_0_0  : Q.bigBound Q.psiError Q.errorScale → RiemannHypothesis := fun (h : Q.bigBound Q.psiError Q.errorScale) => TauCeti.riemannHypothesis_of_eventually_psi_sub_le_rpow (q_s9_5_epsilon_1_0_0 h)


-- q_s9_5_residue_1_0
noncomputable abbrev q_s9_5_residue_1_0_s0  : Nat := 7

theorem q_s9_5_residue_1_0_trial_s0  : 7 % 8 = 7 ∧ (Nat.Coprime 7 18480 → False) := by decide

noncomputable abbrev q_s9_5_residue_1_0_s1  : Nat := 9239

theorem q_s9_5_residue_1_0_trial_s1  : 9239 % 8 = 7 ∧ Nat.Coprime 9239 18480 := by decide

noncomputable abbrev q_s9_5_residue_1_0_s2  : Nat := 9241

theorem q_s9_5_residue_1_0_trial_s2  : 9241 % 8 = 1 ∧ Nat.Coprime 9241 18480 := by decide

noncomputable abbrev q_s9_5_residue_1_0_s3  : Q.residue = 9239 := rfl

theorem q_s9_5_residue_1_0_0  : Q.residue % 8 = 7 ∧ Nat.Coprime Q.residue 18480 := Eq.rec (motive := fun w _ => w % 8 = 7 ∧ Nat.Coprime w 18480) ((show 9239 % 8 = 7 ∧ Nat.Coprime 9239 18480 from by decide)) (Eq.symm rfl)


-- q_s9_5_weight_1_0
noncomputable abbrev q_s9_5_weight_1_0_s0 (d : Nat.Primes) (n : Nat) : Q.weight d n = Q.baseWeight n * ((1 : Real) - Q.character d n) := Q.expandWeight d n

noncomputable abbrev q_s9_5_weight_1_0_s1 (d : Nat.Primes) (n : Nat) : (1 : Real) - 1 = 0 := sub_self (1:ℝ)

noncomputable abbrev q_s9_5_weight_1_0_s2 (d : Nat.Primes) (n : Nat) : Q.baseWeight n * 0 = 0 := mul_zero _

theorem q_s9_5_weight_1_0_0 (d : Nat.Primes) (n : Nat) : Q.character d n = 1 → Q.weight d n = 0 := fun (h : Q.character d n = 1) => Eq.trans (Eq.rec (motive := fun w _ => Q.weight d n = Q.baseWeight n * w) (Eq.rec (motive := fun w _ => Q.weight d n = Q.baseWeight n * ((1 : Real) - w)) (Q.expandWeight d n) h) (sub_self (1:ℝ))) (mul_zero _)


-- q_s9_5_weight_2_0
noncomputable abbrev q_s9_5_weight_2_0_s0 (d : Nat.Primes) (n : Nat) (x : Real) : Q.character d n = 1 → Q.weight d n = 0 := q_s9_5_weight_1_0_0 d n

noncomputable abbrev q_s9_5_weight_2_0_s1 (d : Nat.Primes) (n : Nat) (x : Real) : 1 / Q.realIndex n - 1 / Q.realIndex n = 0 := sub_self _

noncomputable abbrev q_s9_5_weight_2_0_s2 (d : Nat.Primes) (n : Nat) (x : Real) : Q.weight d n = 0 → Q.weight d n * (1 / Q.realIndex n - 1 / x) = 0 := fun h => mul_eq_zero_of_left h _

noncomputable abbrev q_s9_5_weight_2_0_s3 (d : Nat.Primes) (n : Nat) (x : Real) : 1 / Q.realIndex n - 1 / x = 0 → Q.weight d n * (1 / Q.realIndex n - 1 / x) = 0 := fun h => mul_eq_zero_of_right _ h

theorem q_s9_5_weight_2_0_0 (d : Nat.Primes) (n : Nat) (x : Real) : (Q.character d n = 1 ∨ x = Q.realIndex n) → Q.weight d n * (1 / Q.realIndex n - 1 / x) = 0 := (fun z₀ => Or.elim z₀ (fun (h : Q.character d n = 1) => (show Q.weight d n = 0 → Q.weight d n * (1 / Q.realIndex n - 1 / x) = 0 from fun h => mul_eq_zero_of_left h _) (q_s9_5_weight_1_0_0 d n h)) (fun (h₂ : x = Q.realIndex n) => (show 1 / Q.realIndex n - 1 / x = 0 → Q.weight d n * (1 / Q.realIndex n - 1 / x) = 0 from fun h => mul_eq_zero_of_right _ h) (Eq.rec (motive := fun w _ => 1 / Q.realIndex n - 1 / w = 0) (sub_self _) (Eq.symm h₂))))


-- q_s9_5_power_1_0
noncomputable abbrev q_s9_5_power_1_0_s1 (b : Real) (hb : 1 / 2 < b) : Real := b - 1 / 2

noncomputable abbrev q_s9_5_power_1_0_s2 (b : Real) (hb : 1 / 2 < b) : 1 / 2 < b → 0 < b - 1 / 2 := sub_pos.mpr

noncomputable abbrev q_s9_5_power_1_0_s3 (b : Real) (hb : 1 / 2 < b) : b - 1 / 2 + 1 / 2 = b := sub_add_cancel _ _

noncomputable abbrev q_s9_5_power_1_0_s4 (b : Real) (hb : 1 / 2 < b) : ∀ e : Real, e + 1 / 2 = b → Q.exponent e = b - 1 := Q.adjust b

theorem q_s9_5_power_1_0_0 (b : Real) (hb : 1 / 2 < b) : ∃ e : Real, 0 < e ∧ Q.exponent e = b - 1 := Exists.intro (b - 1 / 2) (And.intro (sub_pos.mpr hb) (Q.adjust b (b - 1 / 2) (sub_add_cancel _ _)))


-- q_s9_5_power_2_0
noncomputable abbrev q_s9_5_power_2_0_s2 (b : Real) (d : Nat.Primes) (hb : 1 / 2 < b) (hd : Q.inClass d) : 1 / 2 < b → ∃ e : Real, 0 < e ∧ Q.exponent e = b - 1 := q_s9_5_power_1_0_0 b

noncomputable abbrev q_s9_5_power_2_0_s3 (b : Real) (d : Nat.Primes) (hb : 1 / 2 < b) (hd : Q.inClass d) : Q.inClass d → ∀ e : Real, 0 < e → Q.bound d Q.fixedA (Q.exponent e) := Q.primeEstimate d

noncomputable abbrev q_s9_5_power_2_0_s4 (b : Real) (d : Nat.Primes) (hb : 1 / 2 < b) (hd : Q.inClass d) : Real := Q.fixedA

theorem q_s9_5_power_2_0_0 (b : Real) (d : Nat.Primes) (hb : 1 / 2 < b) (hd : Q.inClass d) : ∃ a : Real, Q.bound d a (b - 1) := Exists.elim (q_s9_5_power_1_0_0 b hb) (fun (x : Real) => fun (h : 0 < x ∧ Q.exponent x = b - 1) => Exists.intro Q.fixedA (Eq.rec (motive := fun w _ => Q.bound d Q.fixedA w) (Q.primeEstimate d hd x (And.left h)) (And.right h)))


-- q_s9_5_power_3_0
noncomputable abbrev q_s9_5_power_3_0_s0 (b : Real) : ∀ d : Nat.Primes, 1 / 2 < b → Q.inClass d → ∃ a : Real, Q.bound d a (b - 1) := q_s9_5_power_2_0_0 b

noncomputable abbrev q_s9_5_power_3_0_s1 (b : Real) : (∀ d : Nat.Primes, Q.inClass d → ∃ a : Real, Q.bound d a (b - 1)) → Q.forPrimes b := fun h => h

theorem q_s9_5_power_3_0_0 (b : Real) : 1 / 2 < b → Q.forPrimes b := fun (h : 1 / 2 < b) => (show (∀ d : Nat.Primes, Q.inClass d → (∃ a : Real, Q.bound d a (b - 1))) → Q.forPrimes b from fun h => h) (fun (x₂ : Nat.Primes) => q_s9_5_power_2_0_0 b x₂ h)


-- q_s9_5_gap_1_0
noncomputable abbrev q_s9_5_gap_1_0_s1 (s : Complex) (b : Real) (h : 1 / 2 < b ∧ b < Complex.re s) : Q.residue % 8 = 7 ∧ Nat.Coprime Q.residue 18480 := q_s9_5_residue_1_0_0

noncomputable abbrev q_s9_5_gap_1_0_s2 (s : Complex) (b : Real) (h : 1 / 2 < b ∧ b < Complex.re s) : 1 / 2 < b → Q.forPrimes b := q_s9_5_power_3_0_0 b

noncomputable abbrev q_s9_5_gap_1_0_s3 (s : Complex) (b : Real) (h : 1 / 2 < b ∧ b < Complex.re s) : (Q.residue % 8 = 7 ∧ Nat.Coprime Q.residue 18480) → 1 / 2 < b → Q.forPrimes b → b < Complex.re s → s ≠ 1 → Q.lifted s = 0 → False := Q.criterion s b

theorem q_s9_5_gap_1_0_0 (s : Complex) (b : Real) (h : 1 / 2 < b ∧ b < Complex.re s) : s ≠ 1 → Q.lifted s = 0 → False := Q.criterion s b q_s9_5_residue_1_0_0 (And.left h) (q_s9_5_power_3_0_0 b (And.left h)) (And.right h)


-- q_s9_5_gap_2_0
noncomputable abbrev q_s9_5_gap_2_0_s2 (s : Complex) (hne : s ≠ 1) (hs : 1 / 2 < Complex.re s) : ∀ b : Real, (1 / 2 < b ∧ b < Complex.re s) → s ≠ 1 → Q.lifted s = 0 → False := q_s9_5_gap_1_0_0 s

noncomputable abbrev q_s9_5_gap_2_0_s3 (s : Complex) (hne : s ≠ 1) (hs : 1 / 2 < Complex.re s) : Real := Complex.re s

noncomputable abbrev q_s9_5_gap_2_0_s4 (s : Complex) (hne : s ≠ 1) (hs : 1 / 2 < Complex.re s) : Real := (1 / 2 + Complex.re s) / 2

noncomputable abbrev q_s9_5_gap_2_0_s5 (s : Complex) (hne : s ≠ 1) (hs : 1 / 2 < Complex.re s) : 1 / 2 < Complex.re s → 1 / 2 < (1 / 2 + Complex.re s) / 2 := left_lt_add_div_two.mpr

noncomputable abbrev q_s9_5_gap_2_0_s6 (s : Complex) (hne : s ≠ 1) (hs : 1 / 2 < Complex.re s) : 1 / 2 < Complex.re s → (1 / 2 + Complex.re s) / 2 < Complex.re s := add_div_two_lt_right.mpr

theorem q_s9_5_gap_2_0_0 (s : Complex) (hne : s ≠ 1) (hs : 1 / 2 < Complex.re s) : Q.lifted s = 0 → False := q_s9_5_gap_1_0_0 s ((1 / 2 + Complex.re s) / 2) (And.intro (left_lt_add_div_two.mpr hs) (add_div_two_lt_right.mpr hs)) hne


-- q_s9_5_transfer_1_0
noncomputable abbrev q_s9_5_transfer_1_0_s2 (s : Complex) (hne : s ≠ 1) (hz : riemannZeta s = 0) : s ≠ 1 → Q.lifted s = riemannZeta s * Q.factors s := Q.lifted_eq s

noncomputable abbrev q_s9_5_transfer_1_0_s3 (s : Complex) (hne : s ≠ 1) (hz : riemannZeta s = 0) : 0 * Q.factors s = 0 := zero_mul _

theorem q_s9_5_transfer_1_0_0 (s : Complex) (hne : s ≠ 1) (hz : riemannZeta s = 0) : Q.lifted s = 0 := Eq.trans (Eq.rec (motive := fun w _ => Q.lifted s = w * Q.factors s) (Q.lifted_eq s hne) hz) (zero_mul _)


-- q_s9_5_transfer_2_0
noncomputable abbrev q_s9_5_transfer_2_0_s1 (s : Complex) (hz : riemannZeta s = 0) : riemannZeta 1 = 0 → False := riemannZeta_one_ne_zero

noncomputable abbrev q_s9_5_transfer_2_0_s2 (s : Complex) (hz : riemannZeta s = 0) : (1 / 2 < Complex.re s → False) → Complex.re s ≤ 1 / 2 := not_lt.mp

noncomputable abbrev q_s9_5_transfer_2_0_s3 (s : Complex) (hz : riemannZeta s = 0) : (s = 1 → False) → riemannZeta s = 0 → Q.lifted s = 0 := q_s9_5_transfer_1_0_0 s

noncomputable abbrev q_s9_5_transfer_2_0_s4 (s : Complex) (hz : riemannZeta s = 0) : (s = 1 → False) → 1 / 2 < Complex.re s → Q.lifted s = 0 → False := q_s9_5_gap_2_0_0 s

theorem q_s9_5_transfer_2_0_0 (s : Complex) (hz : riemannZeta s = 0) : Complex.re s ≤ 1 / 2 := not_lt.mp (fun (h : 1 / 2 < Complex.re s) => q_s9_5_gap_2_0_0 s (fun (h₂ : s = 1) => riemannZeta_one_ne_zero (Eq.rec (motive := fun w _ => riemannZeta w = 0) hz h₂)) h (q_s9_5_transfer_1_0_0 s (fun (h₂ : s = 1) => riemannZeta_one_ne_zero (Eq.rec (motive := fun w _ => riemannZeta w = 0) hz h₂)) hz))


-- q_s9_5_line_1_0
noncomputable abbrev q_s9_5_line_1_0_s1 (s : Complex) (hz : Q.zero s) : Q.zero s → riemannZeta s = 0 := fun h => h.1

noncomputable abbrev q_s9_5_line_1_0_s2 (s : Complex) (hz : Q.zero s) : Q.zero s → Q.notTrivial s := fun h => h.2.1

noncomputable abbrev q_s9_5_line_1_0_s3 (s : Complex) (hz : Q.zero s) : riemannZeta s = 0 → Q.notTrivial s → riemannZeta (1 - s) = 0 := TauCeti.riemannZeta_one_sub_eq_zero

noncomputable abbrev q_s9_5_line_1_0_s4 (s : Complex) (hz : Q.zero s) : ∀ z : Complex, riemannZeta z = 0 → Complex.re z ≤ 1 / 2 := q_s9_5_transfer_2_0_0

noncomputable abbrev q_s9_5_line_1_0_s5 (s : Complex) (hz : Q.zero s) : Complex := 1 - s

noncomputable abbrev q_s9_5_line_1_0_s6 (s : Complex) (hz : Q.zero s) : Complex.re (1 - s) ≤ 1 / 2 → 1 / 2 ≤ Complex.re s := Q.mirrorLe s

theorem q_s9_5_line_1_0_0 (s : Complex) (hz : Q.zero s) : 1 / 2 ≤ Complex.re s := Q.mirrorLe s (q_s9_5_transfer_2_0_0 (1 - s) (TauCeti.riemannZeta_one_sub_eq_zero ((show Q.zero s → riemannZeta s = 0 from fun h => h.1) hz) ((show Q.zero s → Q.notTrivial s from fun h => h.2.1) hz)))


-- q_s9_5_line_2_0
noncomputable abbrev q_s9_5_line_2_0_s0  : (∀ s : Complex, Q.zero s → Complex.re s = 1 / 2) → RiemannHypothesis := Q.assemble

noncomputable abbrev q_s9_5_line_2_0_s1  : ∀ s : Complex, Q.zero s → riemannZeta s = 0 := fun _ h => h.1

noncomputable abbrev q_s9_5_line_2_0_s2  : ∀ s : Complex, riemannZeta s = 0 → Complex.re s ≤ 1 / 2 := q_s9_5_transfer_2_0_0

noncomputable abbrev q_s9_5_line_2_0_s3  : ∀ s : Complex, Q.zero s → 1 / 2 ≤ Complex.re s := q_s9_5_line_1_0_0

theorem q_s9_5_line_2_0_0  : RiemannHypothesis := Q.assemble (fun (x : Complex) => fun (h : Q.zero x) => le_antisymm (q_s9_5_transfer_2_0_0 x ((show ∀ s : Complex, Q.zero s → riemannZeta s = 0 from fun _ h => h.1) x h)) (q_s9_5_line_1_0_0 x h))

private def referenceNames : List Lean.Name := [
  ``q_s8_8_riesz_1_0_s0,
  ``q_s8_8_riesz_1_0_s1,
  ``q_s8_8_riesz_1_0_s2,
  ``q_s8_8_riesz_1_0_0,
  ``q_s8_8_riesz_2_0_s1,
  ``q_s8_8_riesz_2_0_s2,
  ``q_s8_8_riesz_2_0_s3,
  ``q_s8_8_riesz_2_0_s4,
  ``q_s8_8_riesz_2_0_s5,
  ``q_s8_8_riesz_2_0_s6,
  ``q_s8_8_riesz_2_0_s7,
  ``q_s8_8_riesz_2_0_0,
  ``q_s8_9_rvm_1_0_s3,
  ``q_s8_9_rvm_1_0_s4,
  ``q_s8_9_rvm_1_0_s5,
  ``q_s8_9_rvm_1_0_s6,
  ``q_s8_9_rvm_1_0_s7,
  ``q_s8_9_rvm_1_0_s8,
  ``q_s8_9_rvm_1_0_0,
  ``q_s8_9_rvm_2_0_s0,
  ``q_s8_9_rvm_2_0_s1,
  ``q_s8_9_rvm_2_0_s2,
  ``q_s8_9_rvm_2_0_0,
  ``q_s8_9_rvm_3_0_s0,
  ``q_s8_9_rvm_3_0_s1,
  ``q_s8_9_rvm_3_0_s2,
  ``q_s8_9_rvm_3_0_s3,
  ``q_s8_9_rvm_3_0_0,
  ``q_s8_9_rvm_4_0_s0,
  ``q_s8_9_rvm_4_0_s2,
  ``q_s8_9_rvm_4_0_s3,
  ``q_s8_9_rvm_4_0_s4,
  ``q_s8_9_rvm_4_0_0,
  ``q_s9_5_epsilon_1_0_s0,
  ``q_s9_5_epsilon_1_0_s1,
  ``q_s9_5_epsilon_1_0_s2,
  ``q_s9_5_epsilon_1_0_0,
  ``q_s9_5_epsilon_2_0_s0,
  ``q_s9_5_epsilon_2_0_s1,
  ``q_s9_5_epsilon_2_0_0,
  ``q_s9_5_residue_1_0_s0,
  ``q_s9_5_residue_1_0_trial_s0,
  ``q_s9_5_residue_1_0_s1,
  ``q_s9_5_residue_1_0_trial_s1,
  ``q_s9_5_residue_1_0_s2,
  ``q_s9_5_residue_1_0_trial_s2,
  ``q_s9_5_residue_1_0_s3,
  ``q_s9_5_residue_1_0_0,
  ``q_s9_5_weight_1_0_s0,
  ``q_s9_5_weight_1_0_s1,
  ``q_s9_5_weight_1_0_s2,
  ``q_s9_5_weight_1_0_0,
  ``q_s9_5_weight_2_0_s0,
  ``q_s9_5_weight_2_0_s1,
  ``q_s9_5_weight_2_0_s2,
  ``q_s9_5_weight_2_0_s3,
  ``q_s9_5_weight_2_0_0,
  ``q_s9_5_power_1_0_s1,
  ``q_s9_5_power_1_0_s2,
  ``q_s9_5_power_1_0_s3,
  ``q_s9_5_power_1_0_s4,
  ``q_s9_5_power_1_0_0,
  ``q_s9_5_power_2_0_s2,
  ``q_s9_5_power_2_0_s3,
  ``q_s9_5_power_2_0_s4,
  ``q_s9_5_power_2_0_0,
  ``q_s9_5_power_3_0_s0,
  ``q_s9_5_power_3_0_s1,
  ``q_s9_5_power_3_0_0,
  ``q_s9_5_gap_1_0_s1,
  ``q_s9_5_gap_1_0_s2,
  ``q_s9_5_gap_1_0_s3,
  ``q_s9_5_gap_1_0_0,
  ``q_s9_5_gap_2_0_s2,
  ``q_s9_5_gap_2_0_s3,
  ``q_s9_5_gap_2_0_s4,
  ``q_s9_5_gap_2_0_s5,
  ``q_s9_5_gap_2_0_s6,
  ``q_s9_5_gap_2_0_0,
  ``q_s9_5_transfer_1_0_s2,
  ``q_s9_5_transfer_1_0_s3,
  ``q_s9_5_transfer_1_0_0,
  ``q_s9_5_transfer_2_0_s1,
  ``q_s9_5_transfer_2_0_s2,
  ``q_s9_5_transfer_2_0_s3,
  ``q_s9_5_transfer_2_0_s4,
  ``q_s9_5_transfer_2_0_0,
  ``q_s9_5_line_1_0_s1,
  ``q_s9_5_line_1_0_s2,
  ``q_s9_5_line_1_0_s3,
  ``q_s9_5_line_1_0_s4,
  ``q_s9_5_line_1_0_s5,
  ``q_s9_5_line_1_0_s6,
  ``q_s9_5_line_1_0_0,
  ``q_s9_5_line_2_0_s0,
  ``q_s9_5_line_2_0_s1,
  ``q_s9_5_line_2_0_s2,
  ``q_s9_5_line_2_0_s3,
  ``q_s9_5_line_2_0_0]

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
