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

lemma replaced_inl {r e k : Type*} [Fintype r] [Fintype k] (W : Matrix r r ℤ) (E : Matrix e r ℤ)
    (H : Matrix k k ℤ) (C : Finset k) (x : r × k → ℤ) (i : r) (h : {h // h ∉ C}) :
    (replaced W E H C *ᵥ x) (Sum.inl (i, h)) =
      ∑ c₁, W i c₁ * ∑ c₂, H h.1 c₂ * x (c₁, c₂) := by
  simp only [replaced, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c₂ _ => by ring

lemma replaced_inr {r e k : Type*} [Fintype r] [Fintype k] (W : Matrix r r ℤ) (E : Matrix e r ℤ)
    (H : Matrix k k ℤ) (C : Finset k) (x : r × k → ℤ) (j : e) (h : {h // h ∈ C}) :
    (replaced W E H C *ᵥ x) (Sum.inr (j, h)) =
      ∑ c₁, E j c₁ * ∑ c₂, H h.1 c₂ * x (c₁, c₂) := by
  simp only [replaced, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    Sum.elim_inr]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c₂ _ => by ring

/-- Replacing the rows of one block by a maximal array keeps maximality. `[Nonempty k]` is needed
(for empty `k` there are no rows); `[Nonempty r]` is implied by `hE`. -/
theorem replace_isMaximal {r e k : Type*} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    [Nonempty k]
    (W : Matrix r r ℤ) (hW : W.det ≠ 0) (E : Matrix e r ℤ) (hE : IsMaximal E)
    (H : Matrix k k ℤ) (hH : H.det ≠ 0) (C : Finset k) :
    IsMaximal (replaced W E H C) := by
  unfold IsMaximal
  intro x hx h
  have hw : ∀ h' : k, h' ∉ C → ∀ c₁, ∑ c₂, H h' c₂ * x (c₁, c₂) = 0 := by
    intro h' hC
    have hz : W *ᵥ (fun c₁ => ∑ c₂, H h' c₂ * x (c₁, c₂)) = 0 := by
      funext i
      have h' := congrFun h (Sum.inl (i, ⟨h', hC⟩))
      rw [replaced_inl] at h'
      simpa [Matrix.mulVec, dotProduct] using h'
    exact fun c₁ => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hW hz) c₁
  have hE0 : ∀ (j : e) (h' : k), ∑ c₁, E j c₁ * ∑ c₂, H h' c₂ * x (c₁, c₂) = 0 := by
    intro j h'
    by_cases hC : h' ∈ C
    · have h'' := congrFun h (Sum.inr (j, ⟨h', hC⟩))
      rw [replaced_inr] at h''
      simpa using h''
    · simp [hw h' hC]
  have hz : ∀ j : e, ∀ c₂ : k, ∑ c₁, E j c₁ * x (c₁, c₂) = 0 := by
    intro j
    have hH0 : H *ᵥ (fun c₂ => ∑ c₁, E j c₁ * x (c₁, c₂)) = 0 := by
      funext h'
      have e1 : ∑ c₂, H h' c₂ * ∑ c₁, E j c₁ * x (c₁, c₂)
          = ∑ c₁, E j c₁ * ∑ c₂, H h' c₂ * x (c₁, c₂) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
      simpa [Matrix.mulVec, dotProduct, e1] using hE0 j h'
    exact fun c₂ => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hH hH0) c₂
  obtain ⟨c₂₀⟩ := ‹Nonempty k›
  refine hE (fun c₁ => x (c₁, c₂₀)) (fun c₁ => hx _) ?_
  funext j
  simpa [Matrix.mulVec, dotProduct] using hz j c₂₀

end PartialHad
