namespace Q
noncomputable section
open ArithmeticFunction Complex Filter Set
open scoped Topology

def mu (n : ℕ) : ℤ := moebius n
def mangoldt (n : ℕ) : ℝ := vonMangoldt n
def divisorOne : ArithmeticFunction ℝ := ↑ArithmeticFunction.zeta
def mobiusReal : ArithmeticFunction ℝ := ↑moebius
def deltaDiv : ArithmeticFunction ℝ := 1

theorem muTwo : mu 2 = -1 := moebius_apply_prime Nat.prime_two
theorem muFour : mu 4 = 0 := by
  simpa [mu] using moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
theorem muSquare : mu 2 * mu 2 = 1 := by rw [muTwo]; norm_num
theorem primePowerWeight (n k : ℕ) (hk : k ≠ 0) :
    mangoldt (n ^ k) = mangoldt n := vonMangoldt_apply_pow hk
theorem primeWeight (p : ℕ) (hp : p.Prime) : mangoldt p = Real.log p :=
  vonMangoldt_apply_prime hp

def unitSeq : ℕ → ℂ := 1
def muSeq (n : ℕ) : ℂ := mu n
def termWeight (n : ℕ) (s : ℂ) := (n : ℂ) ^ s
def dirTerm (f : ℕ → ℂ) (s : ℂ) (n : ℕ) := LSeries.term f s n

theorem unitTerm (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    dirTerm unitSeq s n = 1 / termWeight n s :=
  LSeries.term_of_ne_zero hn _ _
theorem lprod (s : ℂ) (f g : ℕ → ℂ) (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeries (LSeries.convolution f g) s = LSeries f s * LSeries g s :=
  LSeries_convolution' hf hg

def primeRecip (n : ℕ) := if n.Prime then (1 : ℝ) / n else 0
def primeBlock (k : ℕ) :=
  (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
def blockSum (k : ℕ) := ∑ p ∈ primeBlock k, primeRecip p

theorem bigBlock (k : ℕ) : 1 / 2 ≤ blockSum k := by
  unfold blockSum
  refine (one_half_le_sum_primes_ge_one_div k).trans_eq (Finset.sum_congr rfl ?_)
  intro p hp
  exact (if_pos (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)).symm

theorem smallBlock (h : Summable primeRecip) : ∃ k, blockSum k < 1 / 2 := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp h (Iio (1 / 2))
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨s.sup _root_.id + 1, hs _ ?_⟩
  refine Finset.disjoint_left.mpr fun p hp hps => ?_
  obtain ⟨hp', hlt⟩ := Finset.mem_sdiff.mp hp
  have hle : p ≤ s.sup _root_.id := Finset.le_sup (f := _root_.id) hps
  exact hlt (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle, Nat.prime_of_mem_primesBelow hp'⟩)

def absNat (f : ℕ → ℂ) := Summable (fun n => ‖f n‖)
def multNat (f : ℕ → ℂ) := ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n
def primeFactorsOf (f : ℕ → ℂ) (p : Nat.Primes) := ∑' e : ℕ, f ((p : ℕ) ^ e)
def totalNat (f : ℕ → ℂ) := ∑' n, f n
def zWeights (s : ℂ) (n : ℕ) := (n : ℂ) ^ (-s)
def geometricFactors (s : ℂ) (p : Nat.Primes) := (1 - (p : ℂ) ^ (-s))⁻¹

theorem generalProduct (f : ℕ → ℂ) (normal : f 0 = 0 ∧ f 1 = 1)
    (hm : multNat f) (ha : absNat f) :
    HasProd (primeFactorsOf f) (totalNat f) :=
  EulerProduct.eulerProduct_hasProd normal.2 hm ha normal.1
theorem weightNormal (s : ℂ) (hs : 1 < s.re) :
    zWeights s 0 = 0 ∧ zWeights s 1 = 1 :=
  ⟨map_zero (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)),
    map_one (riemannZetaSummandHom (ne_zero_of_one_lt_re hs))⟩
theorem weightMult (s : ℂ) (hs : 1 < s.re) : multNat (zWeights s) :=
  fun {_ _} _ => map_mul (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)) _ _
theorem weightAbs (s : ℂ) (hs : 1 < s.re) : absNat (zWeights s) :=
  summable_riemannZetaSummand hs
theorem weightGeom (s : ℂ) (hs : 1 < s.re) (ha : absNat (zWeights s)) :
    geometricFactors s = primeFactorsOf (zWeights s) := by
  funext p
  exact EulerProduct.one_sub_inv_eq_geometric_of_summable_norm
    (f := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)) p.prop ha
theorem weightTotal (s : ℂ) (hs : 1 < s.re) : totalNat (zWeights s) = riemannZeta s :=
  tsum_riemannZetaSummand hs
end
end Q
