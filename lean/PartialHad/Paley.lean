import PartialHad.Basic

namespace PartialHad

open Matrix

/-- For a finite field of odd characteristic and `a ≠ b`,
`∑ z, χ ((z - a) (z - b)) = -1`. -/
theorem sum_quadraticChar_mul_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ z : F, quadraticChar F ((z - a) * (z - b)) = -1 := by
  obtain ⟨d, hd_def⟩ : ∃ d, d = b - a := ⟨_, rfl⟩
  have hd : d ≠ 0 := by rw [hd_def]; exact sub_ne_zero.mpr (Ne.symm hab)
  have h1 : ∑ z : F, quadraticChar F ((z - a) * (z - b))
      = ∑ w : F, quadraticChar F (w * (w - d)) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun z => ?_)
    have e : z - a - d = z - b := by rw [hd_def]; ring
    show quadraticChar F ((z - a) * (z - b)) = quadraticChar F ((z - a) * ((z - a) - d))
    rw [e]
  have h2 : ∀ w : F, quadraticChar F (w * (w - d))
      = quadraticChar F (1 - d * w⁻¹) - (if w = 0 then 1 else 0) := by
    intro w
    by_cases hw : w = 0
    · simp [hw, quadraticChar_zero]
    · have e : w * (w - d) = w ^ 2 * (1 - d * w⁻¹) := by
        linear_combination (w * d) * mul_inv_cancel₀ hw
      rw [e, map_mul, quadraticChar_sq_one' hw]
      simp [hw]
  have h3 : ∑ w : F, quadraticChar F (1 - d * w⁻¹) = ∑ y : F, quadraticChar F y := by
    refine Fintype.sum_bijective (fun w : F => 1 - d * w⁻¹) ?_ _ _ (fun w => rfl)
    apply Function.Injective.bijective_of_finite
    intro w w' h
    have h' : d * w⁻¹ = d * w'⁻¹ := sub_right_inj.mp h
    exact inv_injective (mul_left_cancel₀ hd h')
  rw [h1]
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, h3, quadraticChar_sum_zero hF]
  simp

section Weil

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- The sets of at most two positions. -/
def smallSets (s : ℕ) : Finset (Finset (Fin s)) := Finset.univ.filter (fun S => S.card ≤ 2)

/-- `g S z = ∏ i ∈ S, χ (z - a i)`. -/
def gProd (a : Fin s ↪ F) (S : Finset (Fin s)) (z : F) : ℤ := ∏ i ∈ S, quadraticChar F (z - a i)

/-- Pairwise correlation bound of the products `g S` off the point set `A = range a`. -/
def WeilBound (a : Fin s ↪ F) (B : ℤ) : Prop :=
  ∀ S ∈ smallSets s, ∀ S' ∈ smallSets s, S ≠ S' →
    |∑ z ∈ Finset.univ \ Finset.univ.image a, gProd a S z * gProd a S' z| ≤ B

lemma chi_abs_le_one (x : F) : |quadraticChar F x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, quadraticChar_zero]
  · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

lemma gProd_abs_le_one (a : Fin s ↪ F) (S : Finset (Fin s)) (z : F) : |gProd a S z| ≤ 1 := by
  unfold gProd
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => chi_abs_le_one _)

lemma gProd_eq_ite (a : Fin s ↪ F) (S : Finset (Fin s)) (z : F) :
    gProd a S z = ∏ i, if i ∈ S then quadraticChar F (z - a i) else 1 := by
  unfold gProd
  rw [Finset.prod_ite_mem_eq]

lemma gProd_mul (a : Fin s ↪ F) (S S' : Finset (Fin s)) (z : F) (hz : z ∉ Set.range a) :
    gProd a S z * gProd a S' z = gProd a (symmDiff S S') z := by
  rw [gProd_eq_ite, gProd_eq_ite, gProd_eq_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : z - a i ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩)
  have hsq : quadraticChar F (z - a i) * quadraticChar F (z - a i) = 1 := by
    rw [← pow_two]; exact quadraticChar_sq_one hne
  generalize quadraticChar F (z - a i) = c at hsq ⊢
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp [h1, h2, Finset.mem_symmDiff, hsq]

/-- For at most two positions the bound is `s + 1` (odd characteristic). -/
theorem weilBound_le_two (hF : ringChar F ≠ 2) (hs : s ≤ 2) (a : Fin s ↪ F) :
    WeilBound a ((s : ℤ) + 1) := by
  intro S _ S' _ hne
  have hcardA : (Finset.univ.image a).card ≤ s := by
    calc (Finset.univ.image a).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := by simp
  have hoff : ∀ z ∈ Finset.univ \ Finset.univ.image a,
      gProd a S z * gProd a S' z = gProd a (symmDiff S S') z := by
    intro z hz
    apply gProd_mul
    rintro ⟨i, hi⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hz
    exact hz i hi
  rw [Finset.sum_congr rfl hoff]
  obtain ⟨T, hT⟩ : ∃ T, T = symmDiff S S' := ⟨_, rfl⟩
  rw [← hT]
  have hTle : T.card ≤ 2 := (Finset.card_le_univ T).trans (by simpa using hs)
  have hTpos : 0 < T.card := by
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ S') := by
      by_contra hall
      push_neg at hall
      exact hne (Finset.ext hall)
    have : i ∈ T := by
      rw [hT, Finset.mem_symmDiff]
      tauto
    exact Finset.card_pos.mpr ⟨i, this⟩
  have hfull : (∑ z, gProd a T z = 0) ∨ (∑ z, gProd a T z = -1) := by
    rcases (by omega : T.card = 1 ∨ T.card = 2) with h1 | h2
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      left
      rw [hi]
      simp only [gProd, Finset.prod_singleton]
      calc ∑ z : F, quadraticChar F (z - a i) = ∑ w : F, quadraticChar F w :=
            Fintype.sum_equiv (Equiv.subRight (a i)) _ _ (fun z => rfl)
        _ = 0 := quadraticChar_sum_zero hF
    · obtain ⟨i, j, hij, hTij⟩ := Finset.card_eq_two.mp h2
      right
      rw [hTij]
      have hai : a i ≠ a j := fun h => hij (a.injective h)
      simp only [gProd, Finset.prod_pair hij]
      rw [← sum_quadraticChar_mul_sub hF hai]
      exact Finset.sum_congr rfl fun z _ => (map_mul _ _ _).symm
  have hsd := Finset.sum_sdiff (f := fun z => gProd a T z)
    (Finset.subset_univ (Finset.univ.image a))
  have hI : |∑ z ∈ Finset.univ.image a, gProd a T z| ≤ s := by
    calc |∑ z ∈ Finset.univ.image a, gProd a T z|
        ≤ ∑ z ∈ Finset.univ.image a, |gProd a T z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Finset.univ.image a, (1 : ℤ) :=
          Finset.sum_le_sum fun z _ => gProd_abs_le_one a T z
      _ = ((Finset.univ.image a).card : ℤ) := by simp
      _ ≤ s := by exact_mod_cast hcardA
  rw [abs_le] at hI ⊢
  rcases hfull with h | h <;> constructor <;> linarith [hI.1, hI.2, hsd]

/-- A `±1`-valued `c + ∑ u_i χ (z - a_i)` off `A` is `0 + (one character)` or the constant `±1`. -/
theorem paley_run (a : Fin s ↪ F) (B : ℤ) (hW : WeilBound a B)
    (hB : (((smallSets s).card : ℤ) - 1) * B < (Fintype.card F : ℤ) - s)
    (c : ℚ) (u : Fin s → ℚ)
    (h : ∀ z : F, z ∉ Set.range a → (c + ∑ i, u i * (quadraticChar F (z - a i) : ℚ)) ^ 2 = 1) :
    c = 0 ∨ ((c = 1 ∨ c = -1) ∧ ∀ i, u i = 0) := by
  sorry

end Weil

end PartialHad
