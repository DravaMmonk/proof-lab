noncomputable section
open Filter
namespace Q

def inClass (d : Nat.Primes) := (d : ℕ) ≡ residue [MOD 18480]
def realIndex (n : ℕ) : ℝ := n
def weight (d : Nat.Primes) (n : ℕ) := New.lambdaKResidueClass d 18480 n
def baseWeight (n : ℕ) := ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 18480) n
def character (d : Nat.Primes) (n : ℕ) : ℝ := New.chiK d n
def bound (d : Nat.Primes) (a t : ℝ) :=
  ∀ᶠ x : ℝ in atTop, New.primeRemainder d 18480 x ≤ a * x ^ t
def fixedA : ℝ := 128 * (Nat.totient 18480 : ℝ) + 32

theorem expandWeight (d : Nat.Primes) (n : ℕ) :
    weight d n = baseWeight n * (1 - character d n) := rfl

-- Specialize the external estimate, without invoking its GRH corollary.
theorem primeEstimate (d : Nat.Primes) (hd : inClass d) (e : ℝ) (he : 0 < e) :
    bound d fixedA (exponent e) :=
  New.eventually_primeRemainder_le_mul_rpow (dvd_refl 18480) hd he

-- The character here is the one induced from level 1, not an assumed nonvanishing result.
def forPrimes (b : ℝ) := ∀ d : Nat.Primes, inClass d → ∃ a : ℝ, bound d a (b - 1)

theorem criterion (s : ℂ) (b : ℝ) (hr : residue % 8 = 7 ∧ residue.Coprime 18480)
    (hb : 1/2 < b) (est : forPrimes b) (hs : b < s.re) (hne : s ≠ 1) : lifted s ≠ 0 :=
  New.LFunction_ne_zero_of_primeRemainder_le (by decide : 8 ∣ 18480) hr.1 hr.2 hb est principal hne hs

end Q
end
