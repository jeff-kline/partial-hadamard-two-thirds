import PartialHad.Basic

namespace PartialHad

open Matrix

/-- The array of Section 5: the core `S` next to the blocks `P₀ ⊗ v₀` and `P₁ ⊗ v₁`. -/
def array {h t s₀ s₁ : ℕ} (S : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ) (v₀ v₁ : Fin t → ℤ)
    (P₀ : Matrix (Fin h) (Fin s₀) ℤ) (P₁ : Matrix (Fin h) (Fin s₁) ℤ) :
    Matrix (Fin h × Fin t) ((Fin h × Fin t) ⊕ (Fin s₀ ⊕ Fin s₁)) ℤ :=
  Matrix.of fun r c =>
    Sum.elim (fun q => S r q)
      (Sum.elim (fun c => P₀ r.1 c * v₀ r.2) (fun c => P₁ r.1 c * v₁ r.2)) c

/-- The maximality criterion of Section 5.  Degenerate cases: `t = 0` makes the array row-less (so
the statement would be false), hence `ht`; `h = 0` is excluded by `(s_j)^2 < 4 h μ_j`; `s_j = 0`
is allowed (then `P_j` has no columns) and the statement stays true. -/
theorem criterion_isMaximal {h t s₀ s₁ : ℕ}
    (S : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ) (v₀ v₁ : Fin t → ℤ)
    (P₀ : Matrix (Fin h) (Fin s₀) ℤ) (P₁ : Matrix (Fin h) (Fin s₁) ℤ)
    (T₀ T₁ : Matrix (Fin h) (Fin h) ℤ) (μ₀ μ₁ : ℤ)
    (ht : 0 < t)
    (hv₀ : IsSignVec v₀) (hv₁ : IsSignVec v₁) (hv : v₀ ⬝ᵥ v₁ = 0)
    (hP₀ : IsSignMat P₀) (hP₁ : IsSignMat P₁)
    (hPP₀ : P₀ * P₀ᵀ = (s₀ : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (hPP₁ : P₁ * P₁ᵀ = (s₁ : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (h4₀ : 4 ∣ s₀) (h4₁ : 4 ∣ s₁)
    (hS : S.det ≠ 0)
    (hc₀ : S * Matrix.kronecker (1 : Matrix (Fin h) (Fin h) ℤ) (Matrix.vecMulVec v₀ v₀) =
      Matrix.kronecker (1 : Matrix (Fin h) (Fin h) ℤ) (Matrix.vecMulVec v₀ v₀) * S)
    (hc₁ : S * Matrix.kronecker (1 : Matrix (Fin h) (Fin h) ℤ) (Matrix.vecMulVec v₁ v₁) =
      Matrix.kronecker (1 : Matrix (Fin h) (Fin h) ℤ) (Matrix.vecMulVec v₁ v₁) * S)
    (hT₀ : ∀ a : Fin h → ℤ, S *ᵥ (fun p => a p.1 * v₀ p.2) = fun p => 2 * (T₀ *ᵥ a) p.1 * v₀ p.2)
    (hT₁ : ∀ a : Fin h → ℤ, S *ᵥ (fun p => a p.1 * v₁ p.2) = fun p => 2 * (T₁ *ᵥ a) p.1 * v₁ p.2)
    (hTT₀ : T₀ * T₀ᵀ = μ₀ • (1 : Matrix (Fin h) (Fin h) ℤ)) (hμ₀ : Odd μ₀)
    (hTT₁ : T₁ * T₁ᵀ = μ₁ • (1 : Matrix (Fin h) (Fin h) ℤ)) (hμ₁ : Odd μ₁)
    (hb₀ : (s₀ : ℤ) ^ 2 < 4 * h * μ₀) (hb₁ : (s₁ : ℤ) ^ 2 < 4 * h * μ₁) :
    IsMaximal (array S v₀ v₁ P₀ P₁) := by
  sorry

/-- The smallest instance: `h = 1`, `t = 2`.  Its core `S = 6 • 1` is not a sign matrix; the
instance only shows that the hypotheses of `criterion_isMaximal` can be met together. -/
theorem criterion_instance :
    IsMaximal (array (h := 1) (t := 2) (s₀ := 4) (s₁ := 4)
      (6 • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℤ)) ![1, 1] ![1, -1]
      !![1, 1, 1, 1] !![1, 1, 1, 1]) := by
  sorry

end PartialHad
