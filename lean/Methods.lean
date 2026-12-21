namespace Q
noncomputable section
open RiemannHypothesisProject RiemannHypothesisProject.ComplexCompactExhaustion Filter
open scoped Topology

def gwRoots (p : Polynomial ℝ) :=
  guinandWeilPiMultiplicityPolynomialGaussianLiteratureZeroSide (guinandWeilPiEvenPolynomial p)
def gwPrimes (p : Polynomial ℝ) :=
  guinandWeilLiteraturePrimeSide (guinandWeilPiEvenPolynomialGaussianSchwartz p)
def gwPoles (p : Polynomial ℝ) :=
  guinandWeilPiPolynomialGaussianLiteraturePoleSide (guinandWeilPiEvenPolynomial p)
def gwGamma (p : Polynomial ℝ) :=
  guinandWeilLiteratureGammaSide (guinandWeilPiEvenPolynomialGaussianSchwartz p)
def gwLimit (p : Polynomial ℝ) (a : ℝ) := Tendsto
  (guinandWeilPiMultiplicityPolynomialGaussianLiteratureTruncatedZeroSide
    (guinandWeilPiEvenPolynomial p) closedBallZero) atTop (𝓝 a)
theorem gwExhaust (p : Polynomial ℝ) : gwLimit p (gwRoots p) :=
  tendsto_guinandWeilPiMultiplicityPolynomialGaussianLiteratureTruncatedZeroSide _ _
theorem gwIdentity (p : Polynomial ℝ) : gwRoots p = gwPrimes p + gwPoles p + gwGamma p :=
  guinandWeilPiEvenPolynomialGaussianLiteratureFormula p
theorem gwUnique (p : Polynomial ℝ) (a b : ℝ) (ha : gwLimit p a) (hb : gwLimit p b) :
    a = b := tendsto_nhds_unique ha hb
theorem extraZero (a b : ℝ) (h : a + b = a) : b = 0 := by linarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Module.End ℂ E)
def symmetricOp := u.IsSymmetric
def eigen (z : ℂ) := u.HasEigenvalue z
def shift (z : ℂ) := 1 / 2 + z * Complex.I
theorem realEigen (z : ℂ) (hs : symmetricOp u) (he : eigen u z) :
    ∃ t : ℝ, (t : ℂ) = z := symmetric_eigenvalue_has_real_height hs he
theorem shiftedReal (t : ℝ) : (shift (t : ℂ)).re = 1/2 := by simp [shift]
end

section
variable (K : Type) [Field K] [NumberField K]
def fieldZeta := NumberField.dedekindZeta K
def fieldResidue := NumberField.dedekindZeta_residue K
def residueLimit (f : ℂ → ℂ) (a : ℝ) :=
  Tendsto (fun s : ℝ => ((s : ℂ)-1) * f s) (𝓝[>] 1) (𝓝 (a : ℂ))
theorem fieldLimit : residueLimit (fieldZeta K) (fieldResidue K) :=
  NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
theorem uniqueResidue (f : ℂ → ℂ) (a b : ℝ)
    (ha : residueLimit f a) (hb : residueLimit f b) : a = b :=
  Complex.ofReal_injective (tendsto_nhds_unique ha hb)
end

abbrev Sample := Fin 3 → ℂ
def onSample (a : Sample) := ∀ j, (a j).re = 1/2
def refSample (j : Fin 3) := shift ((j.val:ℂ)^2)
def displaced (j : Fin 3) := refSample j + 1/6
def heights (a : Sample) (j : Fin 3) := (a j).im
def pairStatistic (f : Fin 3 → ℝ) (g : ℝ → ℝ) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, g (f i - f j)
theorem sameHeights : heights displaced = heights refSample := by
  funext j
  simp [heights,displaced]
theorem referenceOn : onSample refSample := by
  intro j
  simp [refSample,shift,pow_two]
theorem displacedOff : onSample displaced → False := by
  intro h
  have he := h 0
  norm_num [displaced,refSample,shift] at he
end
end Q
