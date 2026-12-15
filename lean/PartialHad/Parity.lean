import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Section 6: for sign vectors `a, b, e` of length `n`, `4` divides
`a·b - a·e - b·e + n`. -/
theorem parity_mod4 {n : ℕ} (a b e : Fin n → ℤ) (ha : IsSignVec a) (hb : IsSignVec b)
    (he : IsSignVec e) :
    (4 : ℤ) ∣ a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + n := by
  have key : ∀ i, (4 : ℤ) ∣ a i * b i - a i * e i - b i * e i + 1 := by
    intro i
    rcases ha i with h1 | h1 <;> rcases hb i with h2 | h2 <;> rcases he i with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num
  have hsum : a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + n
      = ∑ i, (a i * b i - a i * e i - b i * e i + 1) := by
    simp [dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum]
  exact Finset.dvd_sum (fun i _ => key i)

end PartialHad
