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

/-! ### Auxiliary lemmas (C1 to C13) -/

/-- `a ⊗ v`. -/
def tens {h t : ℕ} (a : Fin h → ℤ) (v : Fin t → ℤ) : Fin h × Fin t → ℤ :=
  fun p => a p.1 * v p.2

/-- The projector `1 ⊗ v vᵀ`. -/
abbrev Kk {t : ℕ} (h : ℕ) (v : Fin t → ℤ) : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ :=
  Matrix.kronecker (1 : Matrix (Fin h) (Fin h) ℤ) (Matrix.vecMulVec v v)

lemma dot_self_sign_fin {t : ℕ} {v : Fin t → ℤ} (hv : IsSignVec v) : v ⬝ᵥ v = (t : ℤ) := by
  simpa using dot_self_sign hv

lemma sign_ne_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (h : x ≠ y) :
    x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

lemma sign_eq_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (h : x ≠ -y) :
    x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

/-- C1. -/
lemma exists_agree_disagree {t : ℕ} (ht : 0 < t) {v₀ v₁ : Fin t → ℤ} (h₀ : IsSignVec v₀)
    (h₁ : IsSignVec v₁) (hv : v₀ ⬝ᵥ v₁ = 0) :
    (∃ b, v₀ b = v₁ b) ∧ (∃ b, v₀ b = -v₁ b) := by
  constructor
  · by_contra hcon
    have hall : ∀ b, v₀ b * v₁ b = -1 := fun b =>
      sign_ne_mul (h₀ b) (h₁ b) (fun h => hcon ⟨b, h⟩)
    have : v₀ ⬝ᵥ v₁ = -(t : ℤ) := by
      simp only [dotProduct, hall]
      simp
    omega
  · by_contra hcon
    have hall : ∀ b, v₀ b * v₁ b = 1 := fun b =>
      sign_eq_mul (h₀ b) (h₁ b) (fun h => hcon ⟨b, h⟩)
    have : v₀ ⬝ᵥ v₁ = (t : ℤ) := by
      simp only [dotProduct, hall]
      simp
    omega

/-- C2. -/
lemma coeff_cases {t : ℕ} (ht : 0 < t) {α₀ α₁ σ σ' : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (h1 : α₀ + α₁ = (t : ℤ) * σ) (h2 : α₀ - α₁ = (t : ℤ) * σ') :
    (α₁ = 0 ∧ (α₀ = t ∨ α₀ = -t)) ∨ (α₀ = 0 ∧ (α₁ = t ∨ α₁ = -t)) := by
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> omega

/-- C3. -/
lemma kron_vec_apply {h t : ℕ} (v : Fin t → ℤ) (x : Fin h × Fin t → ℤ) (i : Fin h) (b : Fin t) :
    (Kk h v *ᵥ x) (i, b) = v b * (v ⬝ᵥ fun b' => x (i, b')) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have e : (Kk h v) (i, b) (i, b') = v b * v b' := by
      show (1 : Matrix (Fin h) (Fin h) ℤ) i i * (Matrix.vecMulVec v v) b b' = _
      simp [Matrix.vecMulVec_apply]
    rw [e]; ring
  · intro j _ hj
    refine Finset.sum_eq_zero fun b' _ => ?_
    have e : (Kk h v) (i, b) (j, b') = 0 := by
      show (1 : Matrix (Fin h) (Fin h) ℤ) i j * (Matrix.vecMulVec v v) b b' = _
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    rw [e]; ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- C4. -/
lemma array_mulVec {h t s₀ s₁ : ℕ} (S : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ)
    (v₀ v₁ : Fin t → ℤ) (P₀ : Matrix (Fin h) (Fin s₀) ℤ) (P₁ : Matrix (Fin h) (Fin s₁) ℤ)
    (x : Fin h × Fin t → ℤ) (y₀ : Fin s₀ → ℤ) (y₁ : Fin s₁ → ℤ) :
    array S v₀ v₁ P₀ P₁ *ᵥ Sum.elim x (Sum.elim y₀ y₁) =
      S *ᵥ x + tens (P₀ *ᵥ y₀) v₀ + tens (P₁ *ᵥ y₁) v₁ := by
  funext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, array, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, tens]
  have e0 : ∑ c, P₀ i c * v₀ a * y₀ c = (∑ c, P₀ i c * y₀ c) * v₀ a := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
  have e1 : ∑ c, P₁ i c * v₁ a * y₁ c = (∑ c, P₁ i c * y₁ c) * v₁ a := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
  linarith [e0, e1]

lemma kron_tens {h t : ℕ} (v u : Fin t → ℤ) (w : Fin h → ℤ) :
    Kk h v *ᵥ tens w u = tens w (fun b => v b * (v ⬝ᵥ u)) := by
  funext ⟨i, b⟩
  rw [kron_vec_apply]
  simp only [tens, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ => by ring

/-- C5, first half. -/
lemma proj_self {h t : ℕ} {v : Fin t → ℤ} (hv : IsSignVec v) (w : Fin h → ℤ) :
    Kk h v *ᵥ tens w v = (t : ℤ) • tens w v := by
  rw [kron_tens, dot_self_sign_fin hv]
  funext p
  simp only [tens, Pi.smul_apply, smul_eq_mul]
  ring

/-- C5, second half. -/
lemma proj_other {h t : ℕ} {v u : Fin t → ℤ} (hvu : v ⬝ᵥ u = 0) (w : Fin h → ℤ) :
    Kk h v *ᵥ tens w u = 0 := by
  rw [kron_tens, hvu]
  funext p
  simp [tens]

/-- C6. -/
lemma core_in_V {h t : ℕ} (S : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ) {v₀ v₁ : Fin t → ℤ}
    (hv₀ : IsSignVec v₀) (hv₁ : IsSignVec v₁) (hv : v₀ ⬝ᵥ v₁ = 0) (hS : S.det ≠ 0)
    (hc₀ : S * Kk h v₀ = Kk h v₀ * S) (hc₁ : S * Kk h v₁ = Kk h v₁ * S)
    (x : Fin h × Fin t → ℤ) (g₀ g₁ : Fin h → ℤ)
    (hx : S *ᵥ x = -(tens g₀ v₀ + tens g₁ v₁)) :
    ∀ p : Fin h × Fin t, (t : ℤ) * x p =
      (v₀ ⬝ᵥ fun b => x (p.1, b)) * v₀ p.2 + (v₁ ⬝ᵥ fun b => x (p.1, b)) * v₁ p.2 := by
  have hvv : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact hv
  have hE : (Kk h v₀ + Kk h v₁) *ᵥ (S *ᵥ x) = (t : ℤ) • (S *ᵥ x) := by
    rw [hx, Matrix.add_mulVec, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_add,
      Matrix.mulVec_add, proj_self hv₀, proj_other hv, proj_other hvv, proj_self hv₁,
      smul_neg, smul_add]
    abel
  have hcomm : S * (Kk h v₀ + Kk h v₁) = (Kk h v₀ + Kk h v₁) * S := by
    rw [Matrix.mul_add, Matrix.add_mul, hc₀, hc₁]
  have hEx : (Kk h v₀ + Kk h v₁) *ᵥ x = (t : ℤ) • x := by
    have h1 : S *ᵥ ((Kk h v₀ + Kk h v₁) *ᵥ x - (t : ℤ) • x) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hE,
        Matrix.mulVec_smul]
      exact sub_self _
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero hS h1
    exact sub_eq_zero.mp h2
  rintro ⟨i, b⟩
  have := congrFun hEx (i, b)
  rw [Matrix.add_mulVec, Pi.add_apply, kron_vec_apply, kron_vec_apply, Pi.smul_apply,
    smul_eq_mul] at this
  dsimp only
  linarith

lemma agree_sum {α₀ α₁ xv v0 v1 T : ℤ} (hx : xv = 1 ∨ xv = -1) (h0 : v0 = 1 ∨ v0 = -1)
    (h1 : v1 = v0) (e : T * xv = α₀ * v0 + α₁ * v1) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ α₀ + α₁ = T * σ := by
  subst h1
  rcases hx with rfl | rfl <;> rcases h0 with rfl | rfl <;>
    first
    | exact ⟨1, Or.inl rfl, by linarith⟩
    | exact ⟨-1, Or.inr rfl, by linarith⟩

lemma disagree_sum {α₀ α₁ xv v0 v1 T : ℤ} (hx : xv = 1 ∨ xv = -1) (h0 : v0 = 1 ∨ v0 = -1)
    (h1 : v1 = -v0) (e : T * xv = α₀ * v0 + α₁ * v1) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ α₀ - α₁ = T * σ := by
  subst h1
  rcases hx with rfl | rfl <;> rcases h0 with rfl | rfl <;>
    first
    | exact ⟨1, Or.inl rfl, by linarith⟩
    | exact ⟨-1, Or.inr rfl, by linarith⟩

/-- C7. -/
lemma coeffs_sign {h t : ℕ} (ht : 0 < t) {v₀ v₁ : Fin t → ℤ} (hv₀ : IsSignVec v₀)
    (hv₁ : IsSignVec v₁) (hv : v₀ ⬝ᵥ v₁ = 0) {x : Fin h × Fin t → ℤ} (hx : IsSignVec x)
    (hV : ∀ p : Fin h × Fin t, (t : ℤ) * x p =
      (v₀ ⬝ᵥ fun b => x (p.1, b)) * v₀ p.2 + (v₁ ⬝ᵥ fun b => x (p.1, b)) * v₁ p.2) :
    ∃ a₀ a₁ : Fin h → ℤ, x = tens a₀ v₀ + tens a₁ v₁ ∧
      ∀ i, (a₁ i = 0 ∧ (a₀ i = 1 ∨ a₀ i = -1)) ∨ (a₀ i = 0 ∧ (a₁ i = 1 ∨ a₁ i = -1)) := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := exists_agree_disagree ht hv₀ hv₁ hv
  have hV' : ∀ (i : Fin h) (b : Fin t), (t : ℤ) * x (i, b) =
      (v₀ ⬝ᵥ fun b' => x (i, b')) * v₀ b + (v₁ ⬝ᵥ fun b' => x (i, b')) * v₁ b :=
    fun i b => hV (i, b)
  have key : ∀ i : Fin h, ∃ a₀ a₁ : ℤ, (v₀ ⬝ᵥ fun b => x (i, b)) = t * a₀ ∧
      (v₁ ⬝ᵥ fun b => x (i, b)) = t * a₁ ∧
      ((a₁ = 0 ∧ (a₀ = 1 ∨ a₀ = -1)) ∨ (a₀ = 0 ∧ (a₁ = 1 ∨ a₁ = -1))) := by
    intro i
    obtain ⟨σ, hσ, e1⟩ := agree_sum (hx (i, b)) (hv₀ b) hb.symm (hV' i b)
    obtain ⟨σ', hσ', e2⟩ := disagree_sum (hx (i, b')) (hv₀ b') (by linarith) (hV' i b')
    have hc := coeff_cases ht hσ hσ' e1 e2
    rcases hc with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨1, 0, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨-1, 0, by omega, by omega, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨0, 1, by omega, by omega, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨0, -1, by omega, by omega, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  choose a₀ a₁ h0 h1 hpat using key
  refine ⟨a₀, a₁, ?_, hpat⟩
  funext ⟨i, b⟩
  have := hV' i b
  rw [h0 i, h1 i] at this
  have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  apply mul_left_cancel₀ ht'
  show (t : ℤ) * x (i, b) = (t : ℤ) * (a₀ i * v₀ b + a₁ i * v₁ b)
  linarith

lemma tens_zero {t : ℕ} (ht : 0 < t) {v₀ v₁ : Fin t → ℤ} (hv₀ : IsSignVec v₀)
    (hv₁ : IsSignVec v₁) (hv : v₀ ⬝ᵥ v₁ = 0) {u₀ u₁ : ℤ}
    (e : ∀ b, u₀ * v₀ b + u₁ * v₁ b = 0) : u₀ = 0 ∧ u₁ = 0 := by
  have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have hvv : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact hv
  constructor
  · have h1 : ∑ b, v₀ b * (u₀ * v₀ b + u₁ * v₁ b) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [e b, mul_zero]
    have h2 : ∑ b, v₀ b * (u₀ * v₀ b + u₁ * v₁ b) = u₀ * (v₀ ⬝ᵥ v₀) + u₁ * (v₀ ⬝ᵥ v₁) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2, dot_self_sign_fin hv₀, hv] at h1
    have : u₀ * (t : ℤ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht'
  · have h1 : ∑ b, v₁ b * (u₀ * v₀ b + u₁ * v₁ b) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [e b, mul_zero]
    have h2 : ∑ b, v₁ b * (u₀ * v₀ b + u₁ * v₁ b) = u₀ * (v₁ ⬝ᵥ v₀) + u₁ * (v₁ ⬝ᵥ v₁) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2, dot_self_sign_fin hv₁, hvv] at h1
    have : u₁ * (t : ℤ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht'

/-- C8. -/
lemma T_eq {h t : ℕ} (ht : 0 < t) {v₀ v₁ : Fin t → ℤ} (hv₀ : IsSignVec v₀)
    (hv₁ : IsSignVec v₁) (hv : v₀ ⬝ᵥ v₁ = 0)
    (S : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ) (T₀ T₁ : Matrix (Fin h) (Fin h) ℤ)
    (hT₀ : ∀ a : Fin h → ℤ, S *ᵥ tens a v₀ = tens (fun i => 2 * (T₀ *ᵥ a) i) v₀)
    (hT₁ : ∀ a : Fin h → ℤ, S *ᵥ tens a v₁ = tens (fun i => 2 * (T₁ *ᵥ a) i) v₁)
    {x : Fin h × Fin t → ℤ} {a₀ a₁ g₀ g₁ : Fin h → ℤ}
    (hxa : x = tens a₀ v₀ + tens a₁ v₁)
    (hz : S *ᵥ x + tens g₀ v₀ + tens g₁ v₁ = 0) :
    (∀ i, 2 * (T₀ *ᵥ a₀) i = -g₀ i) ∧ (∀ i, 2 * (T₁ *ᵥ a₁) i = -g₁ i) := by
  subst hxa
  rw [Matrix.mulVec_add, hT₀, hT₁] at hz
  have key : ∀ i, 2 * (T₀ *ᵥ a₀) i + g₀ i = 0 ∧ 2 * (T₁ *ᵥ a₁) i + g₁ i = 0 := by
    intro i
    apply tens_zero ht hv₀ hv₁ hv
    intro b
    have := congrFun hz (i, b)
    simp only [Pi.add_apply, tens, Pi.zero_apply] at this
    linear_combination this
  exact ⟨fun i => by linarith [(key i).1], fun i => by linarith [(key i).2]⟩

/-- C9. -/
lemma rows_congr_mod4 {h s : ℕ} {P : Matrix (Fin h) (Fin s) ℤ} (hP : IsSignMat P)
    (hPP : P * Pᵀ = (s : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (h4 : 4 ∣ s)
    {y : Fin s → ℤ} (hy : IsSignVec y) (i i' : Fin h) :
    (4 : ℤ) ∣ (P *ᵥ y) i - (P *ᵥ y) i' := by
  by_cases hii : i = i'
  · subst hii; simp
  · have key : ∀ c, (4 : ℤ) ∣ (P i c - P i' c) * y c - (1 - P i c * P i' c) := by
      intro c
      rcases hP i c with h1 | h1 <;> rcases hP i' c with h2 | h2 <;>
        rcases hy c with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    have hs := Finset.dvd_sum (s := Finset.univ) fun c _ => key c
    have hPPii : ∑ c, P i c * P i' c = 0 := by
      have := congr_fun (congr_fun hPP i) i'
      rw [Matrix.mul_apply] at this
      simpa [Matrix.one_apply_ne hii, Matrix.smul_apply] using this
    have e1 : ∑ c, ((P i c - P i' c) * y c - (1 - P i c * P i' c)) =
        (P *ᵥ y) i - (P *ᵥ y) i' - s + ∑ c, P i c * P i' c := by
      simp only [Finset.sum_sub_distrib, sub_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
      ring
    rw [e1, hPPii] at hs
    have h4' : (4 : ℤ) ∣ (s : ℤ) := by exact_mod_cast h4
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := h4'
    exact ⟨a + b, by linarith⟩

/-- C10. -/
lemma const_mod2_of_T {h : ℕ} {T : Matrix (Fin h) (Fin h) ℤ} {μ : ℤ}
    (hTT : T * Tᵀ = μ • (1 : Matrix (Fin h) (Fin h) ℤ)) (hμ : Odd μ) {a : Fin h → ℤ}
    (hc : ∀ i i', (2 : ℤ) ∣ (T *ᵥ a) i - (T *ᵥ a) i') (i i' : Fin h) : (2 : ℤ) ∣ a i - a i' := by
  obtain ⟨Tb, hTbdef⟩ : ∃ Tb : Matrix (Fin h) (Fin h) (ZMod 2), ∀ i j, Tb i j = (T i j : ZMod 2) :=
    ⟨Matrix.of fun i j => (T i j : ZMod 2), fun _ _ => rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : Fin h → ZMod 2, ∀ i, ab i = (a i : ZMod 2) :=
    ⟨fun i => (a i : ZMod 2), fun _ => rfl⟩
  have hμ1 : (μ : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hμ
    rw [hk]
    push_cast
    have : (2 : ZMod 2) = 0 := by decide
    rw [this]
    simp
  have hentry : ∀ i j : Fin h, ∑ k, T i k * T j k = if i = j then μ else 0 := by
    intro i j
    have := congr_fun (congr_fun hTT i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hTb : Tb * Tbᵀ = 1 := by
    ext i j
    have e2 : (Tb * Tbᵀ) i j = ((∑ k, T i k * T j k : ℤ) : ZMod 2) := by
      simp [Matrix.mul_apply, hTbdef]
    rw [e2, hentry]
    by_cases hij : i = j <;> simp [hij, hμ1, Matrix.one_apply]
  have hTbT : Tbᵀ * Tb = 1 := mul_eq_one_comm.mp hTb
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  have hrow : ∀ i, ∑ k, Tb i k = 1 := by
    intro i
    have := congr_fun (congr_fun hTb i) i
    rw [Matrix.mul_apply] at this
    simpa [hsq] using this
  have hcast : ∀ i, (Tb *ᵥ ab) i = (((T *ᵥ a) i : ℤ) : ZMod 2) := by
    intro i
    simp [Matrix.mulVec, dotProduct, hTbdef, hab]
  have hconst : ∀ j, (Tb *ᵥ ab) j = (Tb *ᵥ ab) i := by
    intro j
    rw [hcast, hcast]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr (by exact_mod_cast hc i j)
  obtain ⟨c, hcdef⟩ : ∃ c : ZMod 2, c = (Tb *ᵥ ab) i := ⟨_, rfl⟩
  have hw : Tb *ᵥ (ab - fun _ => c) = 0 := by
    funext j
    rw [Matrix.mulVec_sub]
    have h1 : (Tb *ᵥ fun _ : Fin h => c) j = c := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_mul, hrow j, one_mul]
    show (Tb *ᵥ ab) j - (Tb *ᵥ fun _ : Fin h => c) j = 0
    rw [h1, hconst j, ← hcdef, sub_self]
  have hw0 : (ab - fun _ => c) = 0 := by
    have := congrArg (fun v => Tbᵀ *ᵥ v) hw
    simpa [Matrix.mulVec_mulVec, hTbT] using this
  have hi : ab i = c := by
    have := congr_fun hw0 i
    simpa [sub_eq_zero] using this
  have hi' : ab i' = c := by
    have := congr_fun hw0 i'
    simpa [sub_eq_zero] using this
  have hfin : ((a i' : ℤ) : ZMod 2) = ((a i : ℤ) : ZMod 2) := by
    rw [← hab, ← hab, hi, hi']
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hfin
  exact_mod_cast this

/-- C11. -/
lemma TtT {h : ℕ} {T : Matrix (Fin h) (Fin h) ℤ} {μ : ℤ} (hμ : μ ≠ 0)
    (hTT : T * Tᵀ = μ • (1 : Matrix (Fin h) (Fin h) ℤ)) :
    Tᵀ * T = μ • (1 : Matrix (Fin h) (Fin h) ℤ) := by
  have hq : (μ : ℚ) ≠ 0 := by exact_mod_cast hμ
  obtain ⟨Tq, hTq⟩ : ∃ Tq : Matrix (Fin h) (Fin h) ℚ, ∀ i j, Tq i j = (T i j : ℚ) :=
    ⟨Matrix.of fun i j => (T i j : ℚ), fun _ _ => rfl⟩
  have hentry : ∀ i j : Fin h, ∑ k, T i k * T j k = if i = j then μ else 0 := by
    intro i j
    have := congr_fun (congr_fun hTT i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have h1 : Tq * Tqᵀ = (μ : ℚ) • (1 : Matrix (Fin h) (Fin h) ℚ) := by
    ext i j
    have e := hentry i j
    have e' : ∑ k, (T i k : ℚ) * (T j k : ℚ) = if i = j then (μ : ℚ) else 0 := by
      by_cases hij : i = j
      · rw [if_pos hij] at e ⊢
        exact_mod_cast e
      · rw [if_neg hij] at e ⊢
        exact_mod_cast e
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hTq, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [e']
    by_cases hij : i = j <;> simp [hij]
  have h2 : ((μ : ℚ)⁻¹ • Tq) * Tqᵀ = 1 := by
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have h3 : Tqᵀ * ((μ : ℚ)⁻¹ • Tq) = 1 := mul_eq_one_comm.mp h2
  have h4 : Tqᵀ * Tq = (μ : ℚ) • (1 : Matrix (Fin h) (Fin h) ℚ) := by
    rw [Matrix.mul_smul] at h3
    calc Tqᵀ * Tq = (μ : ℚ) • ((μ : ℚ)⁻¹ • (Tqᵀ * Tq)) := by
          rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
      _ = (μ : ℚ) • 1 := by rw [h3]
  ext i j
  have e := congr_fun (congr_fun h4 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hTq, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · rw [if_pos hij] at e ⊢
    simp only [mul_one] at e ⊢
    exact_mod_cast e
  · rw [if_neg hij] at e ⊢
    simp only [mul_zero] at e ⊢
    exact_mod_cast e

/-- C12. -/
lemma norm_T_sign {h : ℕ} {T : Matrix (Fin h) (Fin h) ℤ} {μ : ℤ}
    (hTtT : Tᵀ * T = μ • (1 : Matrix (Fin h) (Fin h) ℤ)) {a : Fin h → ℤ} (ha : IsSignVec a) :
    (T *ᵥ a) ⬝ᵥ (T *ᵥ a) = μ * h := by
  have e1 : (T *ᵥ a) ⬝ᵥ (T *ᵥ a) = (Tᵀ *ᵥ (T *ᵥ a)) ⬝ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [e1, Matrix.mulVec_mulVec, hTtT, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
    dot_self_sign_fin ha]
  simp

/-- C13. -/
lemma bessel {h s : ℕ} {P : Matrix (Fin h) (Fin s) ℤ}
    (hPP : P * Pᵀ = (s : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) {y : Fin s → ℤ}
    (hy : IsSignVec y) : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) ≤ (s : ℤ) ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin h → ℤ, z = P *ᵥ y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin s → ℤ, q = Pᵀ *ᵥ z := ⟨_, rfl⟩
  rw [← hz]
  have e1 : z ⬝ᵥ (P *ᵥ y) = q ⬝ᵥ y := by
    rw [hq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [← hz] at e1
  have e2 : q ⬝ᵥ q = (P *ᵥ q) ⬝ᵥ z := by
    have h' : q ⬝ᵥ (Pᵀ *ᵥ z) = (P *ᵥ q) ⬝ᵥ z := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rwa [← hq] at h'
  have e3 : P *ᵥ q = (s : ℤ) • z := by
    rw [hq, Matrix.mulVec_mulVec, hPP, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [e3, smul_dotProduct, smul_eq_mul] at e2
  have cs : (q ⬝ᵥ y) ^ 2 ≤ (q ⬝ᵥ q) * (y ⬝ᵥ y) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q y
    simpa [dotProduct, sq] using this
  rw [← e1, e2, dot_self_sign_fin hy] at cs
  have hN : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_lt (sq_nonneg _) hlt'
  nlinarith [mul_lt_mul_of_pos_right hlt' hpos]

/-- The closing estimate of the criterion. -/
lemma final_contra {h s : ℕ} {P : Matrix (Fin h) (Fin s) ℤ} {T : Matrix (Fin h) (Fin h) ℤ}
    {μ : ℤ} (hPP : P * Pᵀ = (s : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (hTT : T * Tᵀ = μ • (1 : Matrix (Fin h) (Fin h) ℤ)) (hμ : Odd μ)
    {y : Fin s → ℤ} (hy : IsSignVec y) {a : Fin h → ℤ} (ha : IsSignVec a)
    (hl : ∀ i, 2 * (T *ᵥ a) i = -(P *ᵥ y) i) (hb : (s : ℤ) ^ 2 < 4 * h * μ) : False := by
  have hμ0 : μ ≠ 0 := by
    obtain ⟨k, hk⟩ := hμ
    omega
  have h1 := norm_T_sign (TtT hμ0 hTT) ha
  have h2 := bessel hPP hy
  have e : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = 4 * ((T *ᵥ a) ⬝ᵥ (T *ᵥ a)) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h' : (P *ᵥ y) i = -2 * (T *ᵥ a) i := by linarith [hl i]
    rw [h']
    ring
  rw [e, h1] at h2
  nlinarith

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
  intro w hw hw0
  obtain ⟨x, y₀, y₁, hwe⟩ : ∃ (x : Fin h × Fin t → ℤ) (y₀ : Fin s₀ → ℤ) (y₁ : Fin s₁ → ℤ),
      w = Sum.elim x (Sum.elim y₀ y₁) :=
    ⟨fun q => w (Sum.inl q), fun c => w (Sum.inr (Sum.inl c)),
      fun c => w (Sum.inr (Sum.inr c)), by
        funext c
        rcases c with q | c | c <;> rfl⟩
  subst hwe
  have hx : IsSignVec x := fun q => hw (Sum.inl q)
  have hy₀ : IsSignVec y₀ := fun c => hw (Sum.inr (Sum.inl c))
  have hy₁ : IsSignVec y₁ := fun c => hw (Sum.inr (Sum.inr c))
  rw [array_mulVec] at hw0
  have hh : 0 < h := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hb₀
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hb₀
    exact absurd hb₀ (not_lt.mpr (sq_nonneg _))
  have hxS : S *ᵥ x = -(tens (P₀ *ᵥ y₀) v₀ + tens (P₁ *ᵥ y₁) v₁) := by
    rw [add_assoc] at hw0
    exact eq_neg_of_add_eq_zero_left hw0
  have hV := core_in_V S hv₀ hv₁ hv hS hc₀ hc₁ x _ _ hxS
  obtain ⟨a₀, a₁, hxa, hpat⟩ := coeffs_sign ht hv₀ hv₁ hv hx hV
  obtain ⟨hT0, hT1⟩ := T_eq ht hv₀ hv₁ hv S T₀ T₁ hT₀ hT₁ hxa hw0
  have hpar₀ : ∀ i i', (2 : ℤ) ∣ (T₀ *ᵥ a₀) i - (T₀ *ᵥ a₀) i' := by
    intro i i'
    have h4 := rows_congr_mod4 hP₀ hPP₀ h4₀ hy₀ i i'
    have e1 := hT0 i
    have e2 := hT0 i'
    omega
  have hpar₁ : ∀ i i', (2 : ℤ) ∣ (T₁ *ᵥ a₁) i - (T₁ *ᵥ a₁) i' := by
    intro i i'
    have h4 := rows_congr_mod4 hP₁ hPP₁ h4₁ hy₁ i i'
    have e1 := hT1 i
    have e2 := hT1 i'
    omega
  have hc0 := fun i i' => const_mod2_of_T hTT₀ hμ₀ hpar₀ i i'
  have hc1 := fun i i' => const_mod2_of_T hTT₁ hμ₁ hpar₁ i i'
  rcases hpat ⟨0, hh⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsign : IsSignVec a₀ := by
      intro i
      have hpar := hc0 i ⟨0, hh⟩
      rcases hpat i with ⟨_, h3⟩ | ⟨h3, _⟩
      · exact h3
      · exfalso
        omega
    exact final_contra hPP₀ hTT₀ hμ₀ hy₀ hsign hT0 hb₀
  · have hsign : IsSignVec a₁ := by
      intro i
      have hpar := hc1 i ⟨0, hh⟩
      rcases hpat i with ⟨h3, _⟩ | ⟨_, h3⟩
      · exfalso
        omega
      · exact h3
    exact final_contra hPP₁ hTT₁ hμ₁ hy₁ hsign hT1 hb₁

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
    unfold instS
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hP : ∀ i j, instP i j = 1 ∨ instP i j = -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [instP]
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
