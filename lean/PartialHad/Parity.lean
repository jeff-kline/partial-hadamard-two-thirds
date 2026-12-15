import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Section 6: for sign vectors `a, b, e` of length `n`, `4` divides
`a·b - a·e - b·e + n`. -/
theorem parity_mod4 {n : ℕ} (a b e : Fin n → ℤ) (ha : IsSignVec a) (hb : IsSignVec b)
    (he : IsSignVec e) :
    (4 : ℤ) ∣ a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + n := by
  sorry

end PartialHad
