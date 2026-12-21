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
    (cf : Continuous f) (cg : Continuous g) :
    transform (convolution f g) t = transform f t * transform g t :=
  Real.fourier_mul_convolution_eq hf hg cf cg _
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
