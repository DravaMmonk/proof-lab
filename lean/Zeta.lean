namespace Q
noncomputable section
open Complex Filter ArithmeticFunction
open scoped Topology

def zetaLimit (a : ℂ) := Tendsto riemannZeta (𝓝[≠] 1) (𝓝 a)
def poleLimit (a : ℂ) := Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 a)
theorem finitePole (a : ℂ) (h : zetaLimit a) : poleLimit 0 := by
  have h' : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _)
  simpa [poleLimit] using h'.mul h
theorem poleClash (h₀ : poleLimit 0) (h₁ : poleLimit 1) : False :=
  zero_ne_one (tendsto_nhds_unique h₀ h₁)
def piSquaredSix := (Real.pi : ℂ) ^ 2 / 6
theorem baselZeta (h : HasSum reciprocalSquares (Real.pi ^ 2 / 6)) :
    riemannZeta 2 = piSquaredSix := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (2 : ℂ).re)]
  simpa [reciprocalSquares,piSquaredSix,Complex.cpow_ofNat] using
    (Complex.hasSum_ofReal.mpr h).tsum_eq
def halfNeg : ℂ := -1 / 2
def offPole (s : ℂ) := s ≠ 1

def charSeq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n
def charFactor {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Nat.Primes) :=
  (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))⁻¹
theorem charTwo (χ : DirichletCharacter ℂ 4) : charSeq χ 2 = 0 :=
  χ.map_nonunit ((ZMod.isUnit_iff_coprime 2 4).not.mpr (by decide))
theorem charFive (χ : DirichletCharacter ℂ 4) : charSeq χ 5 = 1 := by
  rw [charSeq,show ((5 : ℕ) : ZMod 4) = 1 by decide,map_one]

def inAP (q a : ℕ) := {p : ℕ | p.Prime ∧ (p : ZMod q) = a}
def progressionWeight (q a n : ℕ) : ℝ :=
  (if n.Prime then vonMangoldt.residueClass (a : ZMod q) n else 0) / n

theorem classDiverges (q a : ℕ) (hq : q ≠ 0) (ha : a.Coprime q) :
    Summable (progressionWeight q a) → False := by
  letI : NeZero q := ⟨hq⟩
  exact vonMangoldt.not_summable_residueClass_prime_div ((ZMod.isUnit_iff_coprime a q).mpr ha)
theorem finiteClass (q a : ℕ) (h : (inAP q a).Finite) : Summable (progressionWeight q a) := by
  apply summable_of_hasFiniteSupport
  have eq : Function.support (progressionWeight q a) = inAP q a :=
    vonMangoldt.support_residueClass_prime_div (a : ZMod q)
  change (Function.support (progressionWeight q a)).Finite
  exact eq.symm ▸ h
theorem primesAbove (q a : ℕ) (h : (inAP q a).Finite → False) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ Nat.ModEq q p a := by
  obtain ⟨p, hp, hgt⟩ := Set.infinite_iff_exists_gt.mp (show (inAP q a).Infinite from h) n
  exact ⟨p,hgt,hp.1,(ZMod.natCast_eq_natCast_iff _ _ _).mp hp.2⟩
end
end Q

namespace Q
noncomputable section
open Complex HurwitzZeta RiemannHypothesisProject
def thetaEven := evenKernel 0
def thetaCos := cosKernel 0
def thetaReal (x : ℝ) := (jacobiTheta (I * x)).re
def thetaPair := hurwitzEvenFEPair 0
def swapPair (p : WeakFEPair ℂ) := p.symm
def thetaTransform (p : WeakFEPair ℂ) (s : ℂ) := p.Λ (s / 2) / 2

theorem evenIsTheta : thetaEven = thetaReal := by
  funext x
  simpa [thetaEven,thetaReal,jacobiTheta_eq_jacobiTheta₂] using
    congrArg Complex.re (evenKernel_def 0 x)
theorem cosIsTheta : thetaCos = thetaReal := by
  funext x
  simpa [thetaCos,thetaReal,jacobiTheta_eq_jacobiTheta₂] using
    congrArg Complex.re (cosKernel_def 0 x)
theorem thetaSelfDual (h : thetaEven = thetaCos) : swapPair thetaPair = thetaPair := by
  unfold thetaEven thetaCos at h
  unfold thetaPair swapPair hurwitzEvenFEPair WeakFEPair.symm
  congr 1 <;> simp [h]
theorem thetaReciprocity (s : ℂ) :
    thetaTransform thetaPair (1-s) = thetaTransform (swapPair thetaPair) s := by
  unfold thetaTransform swapPair
  rw [sub_div, (by simp : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ)),
    (by rfl : (1 / 2 : ℝ) = thetaPair.k),thetaPair.functional_equation,
    (by rfl : thetaPair.ε = 1),one_smul]
theorem thetaComplete (s : ℂ) :
    completedRiemannZeta s = thetaTransform thetaPair s := rfl

def poleTerms (s : ℂ) := 1 / s + 1 / (1 - s)
def entirePart := completedRiemannZeta₀
theorem stripPoles (s : ℂ) :
    entirePart s = completedRiemannZeta s + poleTerms s := by
  rw [completedRiemannZeta_eq,poleTerms,entirePart]
  ring
theorem poleReflection (s : ℂ) : poleTerms (1-s) = poleTerms s := by
  simp only [poleTerms,sub_sub_cancel,add_comm]
def xiFactor (s : ℂ) := s * (s-1)
theorem reflectedFactor (s : ℂ) : xiFactor (1-s) = xiFactor s := by unfold xiFactor; ring
theorem xiFormula (s : ℂ) :
    riemannXi s = (xiFactor s * entirePart s + 1) / 2 := rfl

abbrev NontrivRoot := IsNontrivialZetaZero
abbrev TrivialSite := IsTrivialZetaZero
theorem rootMirrorNotZero (s : ℂ) (h : NontrivRoot s) : 1 - s ≠ 0 := sub_ne_zero.mpr h.2.2.symm
theorem fromCompletedZero (s : ℂ) (h : s ≠ 0) (hz : completedRiemannZeta s = 0) :
    riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero h,hz,zero_div]
end
end Q
