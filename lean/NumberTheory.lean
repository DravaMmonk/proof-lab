namespace Q

def NoSmall (n : Nat) := ∀ m : Nat, 2 ≤ m → m ≤ n.sqrt → ¬ m ∣ n

theorem bigFactors (n a b : Nat) (ha : Nat.sqrt n < a) (hb : Nat.sqrt n < b) :
    n < a * b :=
  lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_le_mul ha hb)

end Q

namespace Q

def AllPrime (l : List Nat) := ∀ p ∈ l, Nat.Prime p
def Factors (n : Nat) (l : List Nat) := l.prod = n ∧ AllPrime l

theorem allPrime (n : Nat) : AllPrime n.primeFactorsList :=
  fun _ h => Nat.prime_of_mem_primeFactorsList h

theorem permCanon (n : Nat) (l : List Nat) (h : Factors n l) :
    l.Perm n.primeFactorsList := Nat.primeFactorsList_unique h.1 h.2

def Count (n p : Nat) := n.factorization p
theorem count2 : Count 2 2 = 1 := Nat.prime_two.factorization_self
theorem count3 : Count 3 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
theorem countMul (a b p : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    Count (a * b) p = Count a p + Count b p := by
  simp only [Count, Nat.factorization_mul ha hb, Finsupp.add_apply]

theorem crt (m n a b : Nat) (h : Nat.Coprime m n) :
    ∃ x : Nat, x % m = a % m ∧ x % n = b % n :=
  ⟨(Nat.chineseRemainder h a b).val, (Nat.chineseRemainder h a b).property⟩

end Q

namespace Q

def MinimalFour (z : Int) :=
  ∃ x y : Int, Fermat42.Minimal x y z ∧ x % 2 = 1 ∧ 0 < z

theorem minimize (a b c : Int) (h : Fermat42 a b c) : ∃ z : Int, MinimalFour z := by
  obtain ⟨x, y, z, h⟩ := Fermat42.exists_pos_odd_minimal h
  exact ⟨z, x, y, h⟩

theorem descend (z : Int) (h : MinimalFour z) : False := by
  obtain ⟨x, y, hmin, hx, hz⟩ := h
  exact Fermat42.not_minimal hmin hx hz

theorem pyth (m n : Int) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

end Q

namespace Q

theorem countTen : Nat.primeCounting 10 = 4 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  decide

theorem smallSieve (p : Nat)
    (h : 8 < p ∧ (2 ∣ p → False) ∧ (3 ∣ p → False) ∧ p < 16) :
    8 < p ∧ p.Prime := by
  refine ⟨h.1, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
  intro m h2 hm
  have bound : p.sqrt < 4 := Nat.sqrt_lt.mpr h.2.2.2
  have : m < 4 := lt_of_le_of_lt hm bound
  interval_cases m
  · exact h.2.1
  · exact h.2.2.1

theorem strictPostulate (n p : Nat) (h : 1 < n) (hp : p.Prime) (hle : p ≤ 2 * n) :
    p < 2 * n := by
  exact lt_of_le_of_ne hle (fun e => Nat.not_prime_mul (by decide) (ne_of_gt h) (e ▸ hp))

end Q

namespace Q

def Residue (a p : Nat) := IsSquare (a : ZMod p)
def PowOne (a p : Nat) := (a : ZMod p) ^ (p / 2) = 1
def NonzeroMod (a p : Nat) := (a : ZMod p) ≠ 0

theorem eulerCheck (a p : Nat) (hp : p.Prime) (ha : NonzeroMod a p) :
    Residue a p → PowOne a p := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (ZMod.euler_criterion p ha).mp

noncomputable def LegSeven (a : Int) : Int := @legendreSym 7 ⟨by decide⟩ a
theorem legSeven : (Residue 3 7 → False) → LegSeven 3 = -1 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (legendreSym.eq_neg_one_iff' 7 (a := 3)).mpr

theorem swapResidue (p q : Nat) (h : p.Prime ∧ q.Prime) (hp : p % 4 = 3)
    (hq : q % 4 = 3) (ne : p ≠ q) : Residue p q → Residue q p → False := by
  letI : Fact p.Prime := ⟨h.1⟩
  letI : Fact q.Prime := ⟨h.2⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hq hp ne.symm).mp

end Q
