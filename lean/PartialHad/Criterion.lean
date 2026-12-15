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

/-! ### The smallest instance: `h = 1`, `t = 2`

`h = 1` makes the parity step trivial, and the core `S = 6 • 1` is not a sign matrix; the
instance only shows that the hypotheses of `criterion_isMaximal` can be met together. -/

/-- Core `S = 6 • 1`. -/
def instS : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℤ := (6 : ℤ) • 1
/-- `v₀ = (1, 1)`. -/
def instV0 : Fin 2 → ℤ := ![1, 1]
/-- `v₁ = (1, -1)`. -/
def instV1 : Fin 2 → ℤ := ![1, -1]
/-- `P₀ = P₁ = (1 1 1 1)`. -/
def instP : Matrix (Fin 1) (Fin 4) ℤ := !![1, 1, 1, 1]
/-- `T₀ = T₁ = (3)`. -/
def instT : Matrix (Fin 1) (Fin 1) ℤ := !![3]

/-- Every hypothesis of `criterion_isMaximal` holds for the instance data
(`h = 1`, `t = 2`, `s₀ = s₁ = 4`, `μ₀ = μ₁ = 9`). -/
theorem criterion_instance_hyps :
    0 < 2 ∧ IsSignVec instV0 ∧ IsSignVec instV1 ∧ instV0 ⬝ᵥ instV1 = 0 ∧
    IsSignMat instP ∧ IsSignMat instP ∧
    instP * instPᵀ = ((4 : ℕ) : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) ∧
    instP * instPᵀ = ((4 : ℕ) : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) ∧
    4 ∣ (4 : ℕ) ∧ 4 ∣ (4 : ℕ) ∧
    instS.det ≠ 0 ∧
    instS * Matrix.kronecker (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.vecMulVec instV0 instV0) =
      Matrix.kronecker (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.vecMulVec instV0 instV0) * instS ∧
    instS * Matrix.kronecker (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.vecMulVec instV1 instV1) =
      Matrix.kronecker (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.vecMulVec instV1 instV1) * instS ∧
    (∀ a : Fin 1 → ℤ, instS *ᵥ (fun p => a p.1 * instV0 p.2) =
      fun p => 2 * (instT *ᵥ a) p.1 * instV0 p.2) ∧
    (∀ a : Fin 1 → ℤ, instS *ᵥ (fun p => a p.1 * instV1 p.2) =
      fun p => 2 * (instT *ᵥ a) p.1 * instV1 p.2) ∧
    instT * instTᵀ = (9 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) ∧ Odd (9 : ℤ) ∧
    instT * instTᵀ = (9 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) ∧ Odd (9 : ℤ) ∧
    ((4 : ℕ) : ℤ) ^ 2 < 4 * ((1 : ℕ) : ℤ) * 9 ∧ ((4 : ℕ) : ℤ) ^ 2 < 4 * ((1 : ℕ) : ℤ) * 9 := by
  have hS : ∀ w : Fin 1 × Fin 2 → ℤ, instS *ᵥ w = (6 : ℤ) • w := by
    intro w
    simp [instS, Matrix.smul_mulVec]
  have hT : ∀ (v : Fin 2 → ℤ) (a : Fin 1 → ℤ),
      instS *ᵥ (fun p : Fin 1 × Fin 2 => a p.1 * v p.2) =
        fun p => 2 * (instT *ᵥ a) p.1 * v p.2 := by
    intro v a
    funext p
    have hp : p.1 = 0 := Subsingleton.elim _ _
    rw [hS]
    simp [instT, hp, Matrix.mulVec, dotProduct] <;> ring
  have hc : ∀ v : Fin 2 → ℤ,
      instS * Matrix.kronecker (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.vecMulVec v v) =
        Matrix.kronecker (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.vecMulVec v v) * instS := by
    intro v
    simp [instS, Matrix.smul_mul, Matrix.mul_smul]
  have hP : ∀ i j, instP i j = 1 ∨ instP i j = -1 := by
    unfold instP; decide
  have hPP : instP * instPᵀ = ((4 : ℕ) : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    refine Matrix.ext ?_
    decide +kernel
  have hTT : instT * instTᵀ = (9 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    refine Matrix.ext ?_
    decide +kernel
  have hdet : instS.det ≠ 0 := by
    unfold instS
    rw [Matrix.det_smul, Matrix.det_one]
    simp
  refine ⟨by norm_num, ?_, ?_, ?_, hP, hP, hPP, hPP, dvd_refl _, dvd_refl _, hdet, hc _, hc _,
    hT _, hT _, hTT, ⟨4, by norm_num⟩, hTT, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
  · unfold IsSignVec; unfold instV0; decide
  · unfold IsSignVec; unfold instV1; decide
  · simp [instV0, instV1, dotProduct, Fin.sum_univ_two]

/-- The smallest instance is maximal, by `criterion_isMaximal` applied to
`criterion_instance_hyps`. -/
theorem criterion_instance :
    IsMaximal (array (h := 1) (t := 2) (s₀ := 4) (s₁ := 4) instS instV0 instV1 instP instP) := by
  obtain ⟨ht, hv₀, hv₁, hv, hP₀, hP₁, hPP₀, hPP₁, h4₀, h4₁, hS, hc₀, hc₁, hT₀, hT₁, hTT₀, hμ₀,
    hTT₁, hμ₁, hb₀, hb₁⟩ := criterion_instance_hyps
  exact criterion_isMaximal (h := 1) (t := 2) (s₀ := 4) (s₁ := 4) instS instV0 instV1 instP instP
    instT instT 9 9 ht hv₀ hv₁ hv hP₀ hP₁ hPP₀ hPP₁ h4₀ h4₁ hS hc₀ hc₁ hT₀ hT₁ hTT₀ hμ₀ hTT₁ hμ₁
    hb₀ hb₁

end PartialHad
