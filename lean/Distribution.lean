namespace Q
noncomputable section
open RiemannHypothesisProject RiemannHypothesisProject.ComplexCompactExhaustion

def zeroWindow := canonicalExactPositiveOrdinateZetaZeroWindow.window
def windowRoot (s : ZetaZeroSubtype) := (s : ℂ)
def zeroCount := canonicalPositiveOrdinateZetaZeroMultiplicityCount
def distinctCount := canonicalPositiveOrdinateZetaZeroCount
def rightWindow (a t : ℝ) := (zeroWindow t).filter (fun r => a < (windowRoot r).re)
def rightCount (a t : ℝ) := ((rightWindow a t).card : ℝ)
def countScale (t : ℝ) := (t + 1) * (Real.log (t + 1) + 1)
def countMain := riemannVonMangoldtMainTerm
def rvmEstimate (b c : ℝ) := ∀ t : ℝ, b ≤ t → |zeroCount t - countMain t| ≤ c * Real.log t
def locationBound (t a : ℝ) := ∀ r ∈ zeroWindow t, (windowRoot r).re ≤ a

theorem rightSubset (a t : ℝ) : rightCount a t ≤ distinctCount t := by
  rw [rightCount,rightWindow,distinctCount,canonicalExactPositiveOrdinateZetaZeroWindow.heightCount_eq_card]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
theorem countMajorant : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → zeroCount t ≤ c * countScale t := by
  obtain ⟨c,hc,hb⟩ := exists_unconditional_canonicalMultiplicityCount_mulLog_bound
  exact ⟨c,hc,fun t ht => by simpa [countScale,zeroCount,mul_assoc] using hb t ht⟩
theorem rvmBand (b c t : ℝ) (h : rvmEstimate b c) (ht : b ≤ t) :
    countMain t - c * Real.log t ≤ zeroCount t ∧ zeroCount t ≤ countMain t + c * Real.log t := by
  obtain ⟨hl,hh⟩ := abs_le.mp (h t ht)
  constructor <;> linarith

theorem windowMax (t : ℝ) (h : ∀ s : ℂ, riemannZeta s = 0 → s.re < 1) :
    ∃ a : ℝ, a < 1 ∧ locationBound t a := by
  by_cases hn : (zeroWindow t).Nonempty
  · obtain ⟨r,_,hr⟩ := Finset.exists_max_image (zeroWindow t) (fun p => (windowRoot p).re) hn
    exact ⟨_,h (windowRoot r) (mem_riemannZetaZeros.mp r.property),hr⟩
  · exact ⟨0,zero_lt_one,fun r h => (hn ⟨r,h⟩).elim⟩

theorem emptyEdge (a t : ℝ) (h : locationBound t a) : rightCount a t = 0 := by
  have he : rightWindow a t = ∅ := by
    ext r
    simp only [rightWindow, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun hr => (not_lt_of_ge (h r hr.1)) hr.2
  simp [rightCount,he]

def normPower (x : ℝ) (s : ℂ) := ‖(x : ℂ) ^ s‖
def realPower (x a : ℝ) := x ^ a
theorem sizeOfPower (x : ℝ) (s : ℂ) (hx : 0 < x) :
    normPower x s = realPower x s.re := Complex.norm_cpow_eq_rpow_re_of_pos hx _
theorem onLineSize (x : ℝ) : realPower x (1 / 2) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm
end
end Q

namespace Q
def negEven (n : ℕ) : ℂ := -2 * (n + 1)
theorem excludeRight (s : ℂ) (h : 1 ≤ s.re) : riemannZeta s = 0 → False :=
  riemannZeta_ne_zero_of_one_le_re h
end Q
