import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Section 7.1: rows `(i, h)` with `h ∉ C` are `W i ⊗ H h`; rows `(j, h)` with `h ∈ C` are
`E j ⊗ H h`. -/
def replaced {r e k : Type*} (W : Matrix r r ℤ) (E : Matrix e r ℤ) (H : Matrix k k ℤ)
    (C : Finset k) :
    Matrix ((r × {h // h ∉ C}) ⊕ (e × {h // h ∈ C})) (r × k) ℤ :=
  Matrix.of fun a c =>
    Sum.elim (fun p => W p.1 c.1 * H p.2.1 c.2) (fun p => E p.1 c.1 * H p.2.1 c.2) a

/-- Replacing the rows of one block by a maximal array keeps maximality. `[Nonempty k]` is needed
(for empty `k` there are no rows); `[Nonempty r]` is implied by `hE`. -/
theorem replace_isMaximal {r e k : Type*} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    [Nonempty k]
    (W : Matrix r r ℤ) (hW : W.det ≠ 0) (E : Matrix e r ℤ) (hE : IsMaximal E)
    (H : Matrix k k ℤ) (hH : H.det ≠ 0) (C : Finset k) :
    IsMaximal (replaced W E H C) := by
  sorry

end PartialHad
