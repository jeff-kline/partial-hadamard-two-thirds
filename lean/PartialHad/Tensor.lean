import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Tensoring a maximal array with an invertible matrix keeps it maximal (Bulutoglu–Kaziska).
`[Nonempty k]` is needed: for empty `k` the Kronecker product has no columns, so the empty sign
vector is orthogonal to every row. -/
theorem tensor_isMaximal {m n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    (A : Matrix m n ℤ) (H : Matrix k k ℤ) (hH : H.det ≠ 0) (hA : IsMaximal A) :
    IsMaximal (Matrix.kronecker H A) := by
  sorry

end PartialHad
