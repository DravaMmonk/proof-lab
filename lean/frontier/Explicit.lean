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
