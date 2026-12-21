namespace Q

def turn (n : Nat) := if n < 3 then (n + 1) % 3 else n
def flip (n : Nat) := if n < 3 then (3 - n) % 3 else n
def TurnFlip (n : Nat) := flip (turn n)
def FlipTurn (n : Nat) := turn (flip n)

section
variable {G H : Type} [Group G] [Group H] (f : G →* H)

def KernelIso := Nonempty ((G ⧸ f.ker) ≃* f.range)
theorem kernelIso : KernelIso f := ⟨QuotientGroup.quotientKerEquivRange f⟩
theorem indexImage (h : KernelIso f) : f.ker.index = Nat.card f.range := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e.toEquiv

end
end Q

namespace Q
def image {R : Type} [CommRing R] (I : Ideal R) (r : R) := Ideal.Quotient.mk I r
def numeral (F : Type) [Field F] (n : Nat) : F := n

theorem positiveChar (F : Type) [Field F] [Fintype F] :
    ∃ n : Nat, 0 < n ∧ numeral F n = 0 :=
  ⟨ringChar F, (CharP.char_is_prime F (ringChar F)).pos, CharP.cast_eq_zero F _⟩

theorem raiseOne {F : Type} [Field F] [Fintype F] (x : F)
    (h : x ^ (Fintype.card F - 1) = 1) : x ^ Fintype.card F = x := by
  calc
    x ^ Fintype.card F = x ^ (Fintype.card F - 1 + 1) := by rw [Nat.sub_add_cancel Fintype.card_pos]
    _ = x := by rw [pow_succ, h, one_mul]

end Q

namespace Q

open Polynomial

theorem sumRoot {F : Type} [Field F] (p q : Polynomial F) (a : F)
    (hp : IsRoot p a) (hq : IsRoot q a) : IsRoot (p + q) a := by
  change eval a p = 0 at hp
  change eval a q = 0 at hq
  change eval a (p + q) = 0
  rw [eval_add, hp, hq, add_zero]

theorem fiveBasis {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 5) K V) : Module.finrank K V = 5 := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

abbrev Vec := Rat × Rat
def origin : Vec := (0, 0)
def ex : Vec := (1, 0)
def ey : Vec := (0, 1)
def twiceThrice (v : Vec) := (2 * v.1, 3 * v.2)
def EigenAt (v : Vec) := twiceThrice v = (2 : Rat) • v
def NonzeroVec (v : Vec) := v ≠ 0
theorem zeroVec : EigenAt origin ∧ (NonzeroVec origin → False) := by
  norm_num [NonzeroVec, EigenAt, origin, twiceThrice, Prod.ext_iff]
theorem axisOne : EigenAt ex ∧ NonzeroVec ex := by
  norm_num [NonzeroVec, EigenAt, ex, twiceThrice, Prod.ext_iff]
theorem axisTwo : NonzeroVec ey ∧ (EigenAt ey → False) := by
  norm_num [NonzeroVec, EigenAt, ey, twiceThrice, Prod.ext_iff]

end Q

namespace Q

section
variable {n : Nat} [NeZero n]

noncomputable def charSum (a : ZMod n) : Complex :=
  ∑ χ : DirichletCharacter Complex n, χ a

noncomputable def charFilter (a b : ZMod n) : Complex :=
  ∑ χ : DirichletCharacter Complex n, χ a⁻¹ * χ b

omit [NeZero n] in
theorem collect (a b : ZMod n) : charFilter a b = charSum (a⁻¹ * b) := by
  simp only [charFilter, charSum, map_mul]

theorem orthogonal (a : ZMod n) (h : a ≠ 1) : charSum a = 0 :=
  DirichletCharacter.sum_characters_eq_zero Complex h

theorem charCard (m : Nat) [NeZero m] :
    Nat.card (DirichletCharacter Complex m) = m.totient :=
  DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex m

end

section
variable {F E : Type} [Field F] [Field E] [Algebra F E]

def SplitIn (p : Polynomial F) (E : Type) [Field E] [Algebra F E] : Prop :=
  (p.map (algebraMap F E)).Splits

theorem minimalSplits (x : E) [IsGalois F E] : SplitIn (minpoly F x) E :=
  IsGalois.splits F x

end
end Q

namespace Q
abbrev Units (n : Nat) := (ZMod n)ˣ
theorem unitsCard (n : Nat) [NeZero n] : Nat.card (Q.Units n) = n.totient := by
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units_eq_totient n
theorem countChars (n : Nat) (hn : 0 < n) :
    Nat.card (DirichletCharacter Complex n) = n.totient := by
  letI : NeZero n := ⟨ne_of_gt hn⟩
  exact charCard n
end Q

def Q.SolvableGal {F : Type} [Field F] (p : Polynomial F) : Prop := IsSolvable p.Gal
