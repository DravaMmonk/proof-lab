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
