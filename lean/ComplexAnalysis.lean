namespace Q
open Complex
open scoped ComplexConjugate

noncomputable def minusOne : ℂ := -1
noncomputable def minusI : ℂ := -I
noncomputable def conjugate (z : ℂ) := conj z
noncomputable def liftReal (x : ℝ) : ℂ := x
noncomputable def modulus (z : ℂ) := ‖z‖
noncomputable def polar (r a : ℝ) : ℂ := r * exp (a * I)
noncomputable def cpi := (Real.pi : ℂ)
noncomputable def fullTurn : ℂ := 2 * cpi * I
noncomputable def lowerCut : ℂ := -(cpi * I)
noncomputable def lowerPi := -Real.pi
def Principal (z : ℂ) := lowerPi < z.im ∧ z.im ≤ Real.pi

theorem negIRoot : minusI * minusI = minusOne ∧ (0 < minusI.im → False) := by
  simp [minusI,minusOne]
theorem iRoot : I * I = minusOne ∧ 0 < I.im := by simp [minusOne]
theorem eulerFinish : minusOne + 0 * I = minusOne := by simp

theorem turnNonzero : fullTurn = 0 → False := by
  unfold fullTurn cpi
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem upperPrincipal : Principal (cpi * I) := by
  simp [Principal,cpi,lowerPi,Real.pi_pos]
theorem lowerExcluded : Principal lowerCut → False := by
  simp [Principal,lowerCut,cpi,lowerPi]
theorem logExpInStrip (z : ℂ) (h : Principal z) : log (exp z) = z := log_exp h.1 h.2

noncomputable def along (f : ℂ → ℂ) (z u : ℂ) := fderiv ℝ f z u
def CR (f : ℂ → ℂ) (z : ℂ) := along f z I = I * along f z 1
theorem cauchyRiemann (f : ℂ → ℂ) (z : ℂ) :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ CR f z :=
  differentiableAt_complex_iff_differentiableAt_real
theorem conjDerivative (z u : ℂ) : along conjugate z u = conjugate u := by
  exact DFunLike.congr_fun (conjCLE.hasFDerivAt (x := z)).fderiv u
theorem conjObstruction : conjugate I = I * conjugate 1 → False := by
  intro h
  have hh := congrArg Complex.im h
  norm_num [conjugate] at hh

end Q

namespace Q
def Edge (z : ℂ) := |z.im| = Real.pi
end Q
namespace Q
open Complex Metric Filter Topology
open scoped ComplexConjugate

noncomputable def squareLength (z : ℂ) := z * conjugate z

theorem squareLinear (z : ℂ) : DifferentiableAt ℝ squareLength z :=
  differentiableAt_id.mul conjCLE.differentiableAt
theorem atDirection (z t : ℂ) : along squareLength z t = z * conj t + conj z * t := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).mul (conjCLE.hasFDerivAt (x := z))
  rw [along, show squareLength = id * ⇑conjCLE from rfl, h.fderiv]
  simp
theorem squareCR (z : ℂ) : CR squareLength z ↔ z = 0 := by
  rw [CR, atDirection, atDirection]
  simp only [conj_I, map_one, mul_one]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show (2 * I) * z = 0 by linear_combination -h)).resolve_left
    exact mul_ne_zero (by norm_num) I_ne_zero
  · rintro rfl
    simp

theorem anotherPoint (s : Set ℂ) (o : IsOpen s) (h : (0:ℂ) ∈ s) :
    ∃ w : ℂ, w ∈ s ∧ (w = 0 → False) := by
  have hs : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ s := mem_nhdsWithin_of_mem_nhds (o.mem_nhds h)
  exact (hs.and (self_mem_nhdsWithin : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0)).exists

theorem openAnalytic (s : Set ℂ) (f : ℂ → ℂ) (c : ℂ) (o : IsOpen s)
    (h : DifferentiableOn ℂ f s) (hc : c ∈ s) : AnalyticAt ℂ f c := h.analyticAt (o.mem_nhds hc)
theorem onOpen (s : Set ℂ) (f : ℂ → ℂ) (o : IsOpen s)
    (h : DifferentiableOn ℂ f s) (c : ℂ) (hc : c ∈ s) : DifferentiableAt ℂ f c :=
  h.differentiableAt (o.mem_nhds hc)
end Q

namespace Q
open Complex Metric Filter Topology
open scoped Real

noncomputable def roundTrip : ℝ := 2 * Real.pi
noncomputable def contour (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := ∮ z in C(c,r), f z
noncomputable def kernel (w z : ℂ) := (z - w)⁻¹
noncomputable def weighted (f : ℂ → ℂ) (w z : ℂ) := kernel w z * f z
def BoundaryEq (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) := Set.EqOn f g (sphere c r)
def OnDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := DifferentiableOn ℂ f (closedBall c r)
def Inside (c w : ℂ) (r : ℝ) := w ∈ ball c r
theorem circleZero (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (hr : 0 ≤ r)
    (h : OnDisk f c r) : contour f c r = 0 :=
  DiffContOnCl.circleIntegral_eq_zero hr (h.mono closure_ball_subset_closedBall).diffContOnCl
theorem circleResidue (c w : ℂ) (r : ℝ) (hw : Inside c w r) :
    contour (kernel w) c r = fullTurn := circleIntegral.integral_sub_inv_of_mem_ball hw
theorem circleValue (c w : ℂ) (r : ℝ) (f : ℂ → ℂ) (h : OnDisk f c r) (hw : Inside c w r) :
    contour (weighted f w) c r = fullTurn * f w := h.circleIntegral_sub_inv_smul hw
theorem weightedEq (c w : ℂ) (r : ℝ) (f g : ℂ → ℂ) (hw : Inside c w r)
    (h : BoundaryEq f g c r) :
    contour (weighted f w) c r = contour (weighted g w) c r := by
  apply circleIntegral.integral_congr (pos_of_mem_ball hw).le
  intro z hz
  simp only [weighted, h hz]

noncomputable def taylorTerms (f : ℂ → ℂ) (c z : ℂ) (n : Nat) :=
  (n.factorial : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c
def SameNear (f g : ℂ → ℂ) (c : ℂ) := f =ᶠ[𝓝 c] g

-- Removing the imaginary axis leaves two regions on which the constants can differ.
def islands : Set ℂ := {z | z.re ≠ 0}
def flat (_ : ℂ) : ℂ := 0
noncomputable def jump (z : ℂ) : ℂ := if z.re < 0 then 0 else 1

theorem jumpLeft {z : ℂ} (h : z.re < 0) : SameNear flat jump z := by
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with w hw
  exact (if_pos (show w.re < 0 from hw)).symm

theorem analyticPair : AnalyticOnNhd ℂ flat islands ∧ AnalyticOnNhd ℂ jump islands := by
  refine ⟨fun _ _ => analyticAt_const, ?_⟩
  intro z hz
  rcases lt_or_gt_of_ne (show z.re ≠ 0 from hz) with h | h
  · exact analyticAt_const.congr (jumpLeft h)
  · apply (analyticAt_const (v := (1 : ℂ))).congr
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with w hw
    exact (if_neg (not_lt.mpr (show 0 < w.re from hw).le)).symm

theorem agreeLeft : minusOne ∈ islands ∧ SameNear flat jump minusOne :=
  ⟨by simp [islands, minusOne], jumpLeft (by simp [minusOne])⟩

theorem differRight : (1 : ℂ) ∈ islands ∧ flat 1 ≠ jump 1 := by
  simp [islands, flat, jump]

def Peak (f : ℂ → ℂ) (s : Set ℂ) (c : ℂ) := IsMaxOn (norm ∘ f) s c
def BoundedImage (f : ℂ → ℂ) := Bornology.IsBounded (Set.range f)
def VanishesFar (f : ℂ → ℂ) := Tendsto f (cocompact ℂ) (𝓝 0)
def Entire (f : ℂ → ℂ) := Differentiable ℂ f
def Nonconstant (p : Polynomial ℂ) := 0 < p.degree
noncomputable def reciprocalPoly (p : Polynomial ℂ) (z : ℂ) := (p.eval z)⁻¹
def Rootless (p : Polynomial ℂ) := ∀ z : ℂ, p.eval z ≠ 0

theorem invEntire (p : Polynomial ℂ) (h : Rootless p) : Entire (reciprocalPoly p) :=
  p.differentiable.inv h
theorem invFar (p : Polynomial ℂ) (h : Nonconstant p) : VanishesFar (reciprocalPoly p) := by
  rw [VanishesFar, ← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_cobounded.comp (by
    simpa only [tendsto_norm_atTop_iff_cobounded]
      using p.tendsto_norm_atTop h tendsto_norm_cobounded_atTop)
theorem invAtZero (p : Polynomial ℂ) (h : Rootless p) :
    reciprocalPoly p 0 = 0 → False := inv_ne_zero (h 0)
theorem noRoots (p : Polynomial ℂ) (h : (∃ z : ℂ, p.IsRoot z) → False) : Rootless p :=
  fun z hz => h ⟨z,hz⟩

end Q

namespace Q
noncomputable def travel (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (t : ℝ) :=
  deriv (circleMap c r) t * f (circleMap c r t)
noncomputable def totalTravel (u : ℝ → ℂ) := ∫ t in (0:ℝ)..roundTrip, u t

theorem travelEq (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (h : BoundaryEq f g c r) :
    travel f c r = travel g c r := by
  ext t
  simp only [travel, h (circleMap_mem_sphere c hr t)]
end Q
namespace Q
open Complex Filter Topology Metric

def Punctured (f : ℂ → ℂ) (w : ℂ) := ∀ᶠ z in 𝓝[≠] w, DifferentiableAt ℂ f z
def FiniteNear (f : ℂ → ℂ) (w : ℂ) := ∃ v, Tendsto f (𝓝[≠] w) (𝓝 v)
def InfiniteNear (f : ℂ → ℂ) (w : ℂ) := Tendsto f (𝓝[≠] w) (Bornology.cobounded ℂ)
noncomputable def burst (z : ℂ) := exp z⁻¹

theorem meroLimits (f : ℂ → ℂ) (w : ℂ) (h : MeromorphicAt f w) :
    FiniteNear f w ∨ InfiniteNear f w := by
  rcases le_or_gt 0 (meromorphicOrderAt f w) with h' | h'
  · exact Or.inl (tendsto_nhds_of_meromorphicOrderAt_nonneg h h')
  · exact Or.inr (tendsto_cobounded_of_meromorphicOrderAt_neg h')

theorem burstRegular : Punctured burst 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (differentiableAt_id.inv (show z ≠ 0 from hz)).cexp

theorem burstNotFinite (h : FiniteNear burst 0) : False := by
  obtain ⟨v,hv⟩ := h
  have along : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  apply not_tendsto_atTop_of_tendsto_nhds (hv.comp along).norm
  simpa [burst,Function.comp_def,Complex.norm_exp] using Real.tendsto_exp_atTop

theorem burstNotInfinite (h : InfiniteNear burst 0) : False := by
  have along : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atBot (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (RCLike.tendsto_ofReal_atBot_cobounded ℂ)
  apply not_tendsto_atTop_of_tendsto_nhds Real.tendsto_exp_atBot
  have hg := tendsto_norm_atTop_iff_cobounded.mpr (Tendsto.comp h along)
  simpa [burst,Function.comp_def,Complex.norm_exp] using hg

noncomputable def invZ (z : ℂ) := z⁻¹
def NegativeOrder (f : ℂ → ℂ) := meromorphicOrderAt f 0 < 0
theorem invPole : NegativeOrder invZ := by
  change meromorphicOrderAt (id : ℂ → ℂ)⁻¹ 0 < 0
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_id]
  exact WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)

noncomputable def minusTwoI : ℤ := -2
noncomputable def minusOneI : ℤ := -1
noncomputable def powerAt (w : ℂ) (n : ℤ) (z : ℂ) := (z-w)^n
theorem modeVanishes (c w : ℂ) (r : ℝ) (n : ℤ) (h : n ≠ minusOneI) :
    contour (powerAt w n) c r = 0 := circleIntegral.integral_sub_zpow_of_ne h c w r
theorem modeResidue (c w : ℂ) (r : ℝ) (hw : Inside c w r) :
    contour (powerAt w minusOneI) c r = fullTurn := by
  have h : powerAt w minusOneI = kernel w := by ext z; simp [powerAt, kernel,minusOneI]
  rw [h,circleResidue c w r hw]

structure Expansion where
  indices : Finset Nat
  point : Nat → ℂ
  exponent : Nat → ℤ
  coefficient : Nat → ℂ

def AllInside (e : Expansion) (c : ℂ) (r : ℝ) := ∀ i ∈ e.indices, Inside c (e.point i) r
noncomputable def part (e : Expansion) (i : Nat) (z : ℂ) :=
  e.coefficient i * powerAt (e.point i) (e.exponent i) z
noncomputable def principalPart (e : Expansion) (z : ℂ) := ∑ i ∈ e.indices, part e i z
noncomputable def residueSum (e : Expansion) :=
  ∑ i ∈ e.indices, if e.exponent i = minusOneI then e.coefficient i else 0

theorem partOK {e : Expansion} {c : ℂ} {r : ℝ} (h : AllInside e c r) (i : Nat) (hi : i ∈ e.indices) :
    CircleIntegrable (part e i) c r := by
  have hw := h i hi
  have hne : e.point i ∉ sphere c |r| := by
    rw [abs_of_pos (pos_of_mem_ball hw), mem_sphere]
    exact (mem_ball.mp hw).ne
  exact (circleIntegrable_sub_zpow_iff.mpr (.inr (.inr hne))).const_fun_smul

theorem principalIntegral (e : Expansion) (c : ℂ) (r : ℝ) (h : AllInside e c r) :
    contour (principalPart e) c r = fullTurn * residueSum e := by
  unfold contour principalPart residueSum
  rw [circleIntegral.integral_fun_sum (partOK h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold part
  rw [circleIntegral.integral_const_mul]
  change e.coefficient i * contour _ _ _ = _
  by_cases hn : e.exponent i = minusOneI
  · rw [if_pos hn, hn, modeResidue c _ r (h i hi), mul_comm]
  · rw [if_neg hn, modeVanishes c _ r _ hn, mul_zero, mul_zero]

theorem splitContour (e : Expansion) (c : ℂ) (r : ℝ) (g : ℂ → ℂ) (hr : 0 ≤ r)
    (hg : OnDisk g c r) (h : AllInside e c r) :
    contour (g + principalPart e) c r = contour g c r + contour (principalPart e) c r := by
  have h₁ := ContinuousOn.circleIntegrable hr (hg.continuousOn.mono sphere_subset_closedBall)
  exact circleIntegral.integral_add h₁ (CircleIntegrable.fun_sum _ (partOK h))

end Q

namespace Q
noncomputable def twoPoles : Expansion where
  indices := {0,1}
  point i := if i = 0 then 1 else -1
  exponent _ := -1
  coefficient i := if i = 0 then 1 else -1

noncomputable def canceling (z : ℂ) := (z-1)⁻¹ - (z+1)⁻¹
theorem cancelExpansion : canceling = principalPart twoPoles := by
  ext z
  simp [principalPart, twoPoles, part, powerAt, canceling,sub_eq_add_neg]
theorem bothInside : AllInside twoPoles 0 2 := by
  simp [AllInside,twoPoles,Inside, Metric.mem_ball]
theorem cancelResidues : residueSum twoPoles = 0 := by
  simp [residueSum,twoPoles,minusOneI]
end Q

namespace Q
open Filter Topology
noncomputable def patch (a z : ℂ) := if z = 0 then a else z/z
theorem puncturedPatch (a : ℂ) : Punctured (patch a) 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz0] with w hw
  simp [patch,hw]
theorem patchOne : ContinuousAt (patch 1) 0 := by
  have he : patch 1 = fun _ => 1 := by
    ext z
    by_cases hz : z = 0 <;> simp [patch,hz]
  rw [he]
  exact continuousAt_const
theorem patchZero (h : ContinuousAt (patch 0) 0) : False := by
  have he : patch 0 =ᶠ[𝓝[≠] (0:ℂ)] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [patch,show z ≠ 0 from hz]
  have q := tendsto_nhds_unique (h.continuousWithinAt (s := {(0:ℂ)}ᶜ)).tendsto
      (tendsto_const_nhds.congr' he.symm)
  simp [patch] at q
end Q
namespace Q
open Filter Topology Metric Complex MeromorphicOn

def RegularRim (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ∀ z ∈ sphere c r, AnalyticAt ℂ f z ∧ f z ≠ 0
def MeroDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := MeromorphicOn f (closedBall c r)
def AnalyticDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := AnalyticOnNhd ℂ f (closedBall c r)
noncomputable def active (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ((divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)).toFinset
noncomputable def indexSum (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℤ :=
  ∑ z ∈ active f c r, divisor f (closedBall c r) z
noncomputable def indexIntegral (f : ℂ → ℂ) (c : ℂ) (r : ℝ) := contour (logDeriv f) c r
noncomputable def weight (n : ℤ) : ℂ := fullTurn * n

private theorem activeInterior {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : MeroDisk f c r)
    (hb : RegularRim f c r) {z : ℂ} (hz : z ∈ active f c r) : z ∈ ball c r := by
  let D := divisor f (closedBall c r)
  have hs : z ∈ D.support := by simpa [active,D] using hz
  have hu := D.supportWithinDomain hs
  refine (mem_closedBall.mp hu).lt_of_ne ?_
  intro h
  obtain ⟨ha,hn⟩ := hb z (mem_sphere.mpr h)
  exact hs (by simp [D,hf.divisor_apply hu,ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn])

private theorem logProduct {s : Finset ℂ} {d : ℂ → ℤ} {z : ℂ} (hne : ∀ w ∈ s, z ≠ w)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    logDeriv ((∏ w ∈ s, (· - w) ^ d w) • g) z =
      (∑ w ∈ s, (d w : ℂ) * (z-w)⁻¹) + logDeriv g z := by
  let v : ℂ → ℂ → ℂ := fun w x => (x-w) ^ d w
  have nz : ∀ w ∈ s, v w z ≠ 0 := fun w hw => zpow_ne_zero _ (sub_ne_zero.mpr (hne w hw))
  have hd : ∀ w ∈ s, DifferentiableAt ℂ (v w) z :=
    fun w hw => (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hne w hw)))
  have he : (∏ w ∈ s, (· - w) ^ d w) • g = fun x => (∏ w ∈ s, v w x) * g x := by
    ext x
    simp [v,Finset.prod_apply]
  rw [he,logDeriv_mul z (Finset.prod_ne_zero_iff.mpr nz) hn
    (DifferentiableAt.fun_finsetProd hd) hg.differentiableAt,logDeriv_prod nz hd]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  refine (logDeriv_fun_zpow (f := fun x : ℂ => x - w) (differentiableAt_id.sub_const w) (d w)).trans ?_
  simp [logDeriv_apply]

private theorem extractRim {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : MeroDisk f c r) (hb : RegularRim f c r) :
    ∃ g : ℂ → ℂ, OnDisk g c r ∧ ∀ z ∈ sphere c r, logDeriv f z =
      (∑ w ∈ active f c r, ((divisor f (closedBall c r) w : ℤ) : ℂ) * (z-w)⁻¹) + g z := by
  let U := closedBall c r
  let D := divisor f U
  have hU : Preperfect U := by
    unfold U
    rw [← closure_ball c hr.ne']
    exact isOpen_ball.preperfect.perfect_closure.acc
  have ha := circleMap_mem_sphere c hr.le 0
  obtain ⟨hd,hn⟩ := hb _ ha
  have ht : ∀ z : U, meromorphicOrderAt f z ≠ ⊤ := fun z =>
    hf.meromorphicOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
      (sphere_subset_closedBall ha) z.property (by rw [hd.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn]; simp)
  obtain ⟨g,hg,hgn,he⟩ := hf.extract_zeros_poles ht (D.finiteSupport (isCompact_closedBall c r))
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := active f c r)
    (by simp [Function.FactorizedRational.mulSupport,active])] at he
  refine ⟨logDeriv g, ?_, ?_⟩
  · intro z hz
    exact ((hg z hz).deriv.div (hg z hz) (hgn ⟨z,hz⟩)).differentiableAt.differentiableWithinAt
  intro z hz
  have hu := sphere_subset_closedBall hz
  have hne : ∀ w ∈ active f c r, z ≠ w := by
    rintro _ hw rfl
    exact (mem_ball.mp (activeInterior hf hb hw)).ne (mem_sphere.mp hz)
  have hv : DifferentiableAt ℂ ((∏ w ∈ active f c r, (· - w) ^ D w) • g) z := by
    apply DifferentiableAt.smul _ (hg z hu).differentiableAt
    exact DifferentiableAt.finsetProd fun w hw =>
      (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hne w hw)))
  have hmf := (hb z hz).1
  have hEq : f =ᶠ[𝓝 z] ((∏ w ∈ active f c r, (· - w) ^ D w) • g) := by
    apply (hmf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hv.continuousAt).mp
    have hmg : MeromorphicAt ((∏ w ∈ active f c r, (· - w) ^ D w) • g) z := by
      apply MeromorphicAt.smul _ (hg z hu).meromorphicAt
      fun_prop
    exact hmf.meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hmg hu hU he
  rw [← logProduct (d := D) hne g (hg z hu) (hgn ⟨z,hu⟩)]
  simp only [logDeriv_apply, hEq.deriv_eq,hEq.eq_of_nhds]
end Q

namespace Q
open Filter Metric Complex MeromorphicOn

theorem argumentPrinciple (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : MeroDisk f c r) (hb : RegularRim f c r) :
    indexIntegral f c r = weight (indexSum f c r) := by
  obtain ⟨g,hg,he⟩ := extractRim hr hf hb
  let d := divisor f (closedBall c r)
  let v := fun w z : ℂ => (d w : ℂ) * (z-w)⁻¹
  have hi : ∀ w ∈ active f c r, CircleIntegrable (v w) c r := by
    intro w hw
    have hne : w ∉ sphere c |r| := by
      rw [abs_of_pos hr,mem_sphere]
      exact (mem_ball.mp (activeInterior hf hb hw)).ne
    exact (circleIntegrable_sub_inv_iff.mpr (.inr hne)).const_fun_smul
  have hgi := ContinuousOn.circleIntegrable hr.le (hg.continuousOn.mono sphere_subset_closedBall)
  have hzero : (∮ z in C(c,r), g z) = 0 := circleZero c r g hr.le hg
  unfold indexIntegral contour
  rw [circleIntegral.integral_congr (g := fun z => (∑ w ∈ active f c r, v w z) + g z) hr.le he,
    circleIntegral.integral_add (CircleIntegrable.fun_sum _ hi) hgi,hzero,add_zero,
    circleIntegral.integral_fun_sum hi,weight,indexSum,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  unfold v
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball
    (activeInterior hf hb hw),mul_comm]
  rfl

def SmallChange (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖

theorem changeRim (f g : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hf : AnalyticDisk f c r) (hg : AnalyticDisk g c r) (hs : SmallChange f g c r) :
    RegularRim f c r ∧ RegularRim g c r := by
  constructor
  · intro z hz
    exact ⟨hf z (sphere_subset_closedBall hz), norm_pos_iff.mp ((norm_nonneg _).trans_lt (hs z hz))⟩
  · intro z hz
    refine ⟨hg z (sphere_subset_closedBall hz), fun h => ?_⟩
    simpa [h] using hs z hz

theorem changeIntegral (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : RegularRim f c r) (hg : RegularRim g c r) (hs : SmallChange f g c r) :
    indexIntegral f c r = indexIntegral g c r := by
  have integrable {h : ℂ → ℂ} (hh : RegularRim h c r) : CircleIntegrable (logDeriv h) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    obtain ⟨ha,hn⟩ := hh z hz
    exact (ha.deriv.div ha hn).continuousAt.continuousWithinAt
  unfold indexIntegral contour
  symm
  rw [← sub_eq_zero, ← circleIntegral.integral_sub (integrable hg) (integrable hf)]
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => log (g z / f z)) hr.le
  intro z hz
  obtain ⟨df,nf⟩ := hf z hz
  obtain ⟨dg,ng⟩ := hg z hz
  have hsmall : ‖g z / f z - 1‖ < 1 := by
    rw [div_sub_one nf,norm_div,div_lt_one (norm_pos_iff.mpr nf)]
    exact hs z hz
  have hslit : g z / f z ∈ slitPlane := by
    have hle := (abs_re_le_norm (g z / f z - 1)).trans_lt hsmall
    rw [sub_re,one_re] at hle
    exact mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hle).1]))
  rw [← logDeriv_div z ng nf dg.differentiableAt df.differentiableAt]
  exact (((dg.differentiableAt.fun_div df.differentiableAt nf).hasDerivAt).clog hslit).hasDerivWithinAt

theorem weightInjective (n m : ℤ) (h : weight n = weight m) : n = m := by
  exact_mod_cast (mul_left_cancel₀ turnNonzero h : (n : ℂ) = m)
end Q
namespace Q
open Filter Metric Complex Topology

def Accumulate (f g : ℂ → ℂ) (z : ℂ) := ∃ᶠ w in 𝓝[≠] z, f w = g w
theorem agreeNear (f g : ℂ → ℂ) (z : ℂ) (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z)
    (h : Accumulate f g z) : SameNear f g z := (a.frequently_eq_iff_eventually_eq b).mp h

noncomputable def cube (z : ℂ) := z^3
noncomputable def halfC : ℂ := 1/2
noncomputable def shifted (a z : ℂ) := cube z + a
theorem cubeAnalytic : AnalyticDisk cube 0 1 := by
  intro z _
  unfold cube
  fun_prop
theorem shiftAnalytic (a : ℂ) : AnalyticDisk (shifted a) 0 1 := by
  intro z hz
  exact (cubeAnalytic z hz).add analyticAt_const
theorem cubeRim : RegularRim cube 0 1 := by
  intro z hz
  refine ⟨cubeAnalytic z (sphere_subset_closedBall hz),pow_ne_zero _ ?_⟩
  have he : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  exact norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)

theorem shiftSmall : SmallChange cube (shifted halfC) 0 1 := by
  intro z hz
  have he : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  norm_num [shifted, cube, halfC, norm_pow, he, norm_div]
theorem shiftOnRim : shifted 1 (-1) = 0 := by norm_num [shifted,cube]
theorem shiftFails (h : SmallChange cube (shifted 1) 0 1) : False :=
  (changeRim _ _ _ _ cubeAnalytic (shiftAnalytic _) h).2 (-1)
    (by simp) |>.2 <| shiftOnRim

theorem cubeLogDeriv : logDeriv cube = fun z => (3:ℂ) * kernel 0 z := by
  ext z
  change logDeriv (· ^ (3:ℕ)) z = 3 * kernel 0 z
  rw [logDeriv_pow z 3]
  norm_num [kernel,div_eq_mul_inv]
theorem cubeIntegral : indexIntegral cube 0 1 = 3 * contour (kernel 0) 0 1 := by
  unfold indexIntegral contour
  rw [cubeLogDeriv, circleIntegral.integral_const_mul]
end Q
