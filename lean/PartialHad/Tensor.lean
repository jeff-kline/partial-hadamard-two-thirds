import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Tensoring a maximal array with an invertible matrix keeps it maximal (Bulutoglu–Kaziska).
`[Nonempty k]` is needed: for empty `k` the Kronecker product has no columns, so the empty sign
vector is orthogonal to every row. -/
theorem tensor_isMaximal {m n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    (A : Matrix m n ℤ) (H : Matrix k k ℤ) (hH : H.det ≠ 0) (hA : IsMaximal A) :
    IsMaximal (Matrix.kronecker H A) := by
  unfold IsMaximal
  intro x hx h
  have hy : ∀ b : m, (fun i : k => ∑ j, A b j * x (i, j)) = 0 := by
    intro b
    apply Matrix.eq_zero_of_mulVec_eq_zero hH
    funext a
    have h' := congrFun h (a, b)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Pi.zero_apply] at h' ⊢
    rw [← h']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : H.kronecker A (a, b) (i, j) = H a i * A b j := rfl
    rw [e]
    ring
  obtain ⟨i₀⟩ := ‹Nonempty k›
  refine hA (fun j => x (i₀, j)) (fun j => hx _) ?_
  funext b
  simpa [Matrix.mulVec, dotProduct] using congrFun (hy b) i₀

end PartialHad
