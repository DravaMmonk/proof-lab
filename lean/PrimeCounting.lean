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
