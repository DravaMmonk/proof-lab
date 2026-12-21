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
