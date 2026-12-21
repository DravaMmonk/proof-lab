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
