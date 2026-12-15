import PartialHad.Basic

namespace PartialHad

open Matrix

/-- For a finite field of odd characteristic and `a ≠ b`,
`∑ z, χ ((z - a) (z - b)) = -1`. -/
theorem sum_quadraticChar_mul_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ z : F, quadraticChar F ((z - a) * (z - b)) = -1 := by
  sorry

section Weil

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- The sets of at most two positions. -/
def smallSets (s : ℕ) : Finset (Finset (Fin s)) := Finset.univ.filter (fun S => S.card ≤ 2)

/-- `g S z = ∏ i ∈ S, χ (z - a i)`. -/
def gProd (a : Fin s ↪ F) (S : Finset (Fin s)) (z : F) : ℤ := ∏ i ∈ S, quadraticChar F (z - a i)

/-- Pairwise correlation bound of the products `g S` off the point set `A = range a`. -/
def WeilBound (a : Fin s ↪ F) (B : ℤ) : Prop :=
  ∀ S ∈ smallSets s, ∀ S' ∈ smallSets s, S ≠ S' →
    |∑ z ∈ Finset.univ \ Finset.univ.image a, gProd a S z * gProd a S' z| ≤ B

/-- For at most two positions the bound is `s + 1` (odd characteristic). -/
theorem weilBound_le_two (hF : ringChar F ≠ 2) (hs : s ≤ 2) (a : Fin s ↪ F) :
    WeilBound a ((s : ℤ) + 1) := by
  sorry

/-- A `±1`-valued `c + ∑ u_i χ (z - a_i)` off `A` is `0 + (one character)` or the constant `±1`. -/
theorem paley_run (a : Fin s ↪ F) (B : ℤ) (hW : WeilBound a B)
    (hB : (((smallSets s).card : ℤ) - 1) * B < (Fintype.card F : ℤ) - s)
    (c : ℚ) (u : Fin s → ℚ)
    (h : ∀ z : F, z ∉ Set.range a → (c + ∑ i, u i * (quadraticChar F (z - a i) : ℚ)) ^ 2 = 1) :
    c = 0 ∨ ((c = 1 ∨ c = -1) ∧ ∀ i, u i = 0) := by
  sorry

end Weil

end PartialHad
