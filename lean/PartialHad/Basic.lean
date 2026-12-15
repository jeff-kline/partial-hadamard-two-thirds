import Mathlib

/-!
# Definitions for the partial Hadamard formalization (round 1: statements only)
-/

namespace PartialHad

open Matrix

/-- Every entry of `x` is `1` or `-1`. -/
def IsSignVec {ι : Type*} (x : ι → ℤ) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- Every entry of `A` is `1` or `-1`. -/
def IsSignMat {m n : Type*} (A : Matrix m n ℤ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

/-- `A` is maximal: no sign vector is orthogonal to every row of `A`. -/
def IsMaximal {m n : Type*} [Fintype n] (A : Matrix m n ℤ) : Prop :=
  ∀ x : n → ℤ, IsSignVec x → A *ᵥ x ≠ 0

end PartialHad
