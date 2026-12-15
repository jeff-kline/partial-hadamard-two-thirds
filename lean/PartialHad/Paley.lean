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

/-- The points off the set `A = range a`. -/
def offA (a : Fin s ↪ F) : Finset F := Finset.univ \ Finset.univ.image a

lemma mem_offA (a : Fin s ↪ F) (z : F) : z ∈ offA a ↔ z ∉ Set.range a := by
  simp [offA, Set.mem_range]

lemma card_offA (a : Fin s ↪ F) : (offA a).card + s = Fintype.card F := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image a))
  rw [Finset.card_image_of_injective _ a.injective] at h
  simpa [offA] using h

/-- Independence of the products `g S` off `A`, from the correlation bound. -/
lemma indep (a : Fin s ↪ F) (B : ℤ) (hW : WeilBound a B)
    (hB : (((smallSets s).card : ℤ) - 1) * B < (Fintype.card F : ℤ) - s)
    (w : Finset (Fin s) → ℚ)
    (h0 : ∀ z : F, z ∉ Set.range a → ∑ S ∈ smallSets s, w S * (gProd a S z : ℚ) = 0) :
    ∀ S ∈ smallSets s, w S = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨S₁, hS₁, hne⟩ := hcon
  obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image (smallSets s) (fun S => |w S|) ⟨S₁, hS₁⟩
  have hm : 0 < |w S₀| := lt_of_lt_of_le (abs_pos.mpr hne) (hmax S₁ hS₁)
  obtain ⟨cor, hcor⟩ : ∃ cor : Finset (Fin s) → ℚ,
      ∀ T, cor T = ∑ z ∈ offA a, (gProd a S₀ z : ℚ) * (gProd a T z : ℚ) := ⟨_, fun _ => rfl⟩
  have hzero : ∑ S ∈ smallSets s, w S * cor S = 0 := by
    have h1 : ∑ z ∈ offA a, (gProd a S₀ z : ℚ) * ∑ S ∈ smallSets s, w S * (gProd a S z : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [h0 z ((mem_offA a z).mp hz), mul_zero]
    calc ∑ S ∈ smallSets s, w S * cor S
        = ∑ S ∈ smallSets s, ∑ z ∈ offA a, w S * ((gProd a S₀ z : ℚ) * (gProd a S z : ℚ)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [hcor, Finset.mul_sum]
      _ = ∑ z ∈ offA a, ∑ S ∈ smallSets s, w S * ((gProd a S₀ z : ℚ) * (gProd a S z : ℚ)) :=
          Finset.sum_comm
      _ = ∑ z ∈ offA a, (gProd a S₀ z : ℚ) * ∑ S ∈ smallSets s, w S * (gProd a S z : ℚ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ = 0 := h1
  have hdiag : cor S₀ = (Fintype.card F : ℚ) - s := by
    rw [hcor]
    have hsd : symmDiff S₀ S₀ = ∅ := by
      ext i; simp [Finset.mem_symmDiff]
    have key : ∀ z ∈ offA a, (gProd a S₀ z : ℚ) * (gProd a S₀ z : ℚ) = 1 := by
      intro z hz
      have h1 := gProd_mul a S₀ S₀ z ((mem_offA a z).mp hz)
      rw [hsd] at h1
      have h2 : gProd a ∅ z = 1 := by simp [gProd]
      rw [h2] at h1
      exact_mod_cast h1
    rw [Finset.sum_congr rfl key]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h3 : ((offA a).card : ℚ) + s = Fintype.card F := by exact_mod_cast card_offA a
    linarith
  have hoff : ∀ S' ∈ smallSets s, S' ≠ S₀ → |cor S'| ≤ (B : ℚ) := by
    intro S' hS' hne'
    have h1 : |∑ z ∈ offA a, gProd a S₀ z * gProd a S' z| ≤ B :=
      hW S₀ hS₀ S' hS' (Ne.symm hne')
    have h2 : cor S' = ((∑ z ∈ offA a, gProd a S₀ z * gProd a S' z : ℤ) : ℚ) := by
      simp [hcor]
    rw [h2, ← Int.cast_abs]
    exact_mod_cast h1
  have hsplit : w S₀ * cor S₀ + ∑ S ∈ (smallSets s).erase S₀, w S * cor S = 0 :=
    (Finset.add_sum_erase (smallSets s) (fun S => w S * cor S) hS₀).trans hzero
  have hc1 : 1 ≤ (smallSets s).card := Finset.card_pos.mpr ⟨S₀, hS₀⟩
  have hcs : (((smallSets s).erase S₀).card : ℚ) = ((smallSets s).card : ℚ) - 1 := by
    rw [Finset.card_erase_of_mem hS₀, Nat.cast_sub hc1]; simp
  have hRle : |∑ S ∈ (smallSets s).erase S₀, w S * cor S|
      ≤ (((smallSets s).card : ℚ) - 1) * (|w S₀| * B) := by
    calc |∑ S ∈ (smallSets s).erase S₀, w S * cor S|
        ≤ ∑ S ∈ (smallSets s).erase S₀, |w S * cor S| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (smallSets s).erase S₀, (|w S₀| * (B : ℚ)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSm := Finset.mem_erase.mp hS
          rw [abs_mul]
          exact mul_le_mul (hmax S hSm.2) (hoff S hSm.2 hSm.1) (abs_nonneg _) (abs_nonneg _)
      _ = (((smallSets s).card : ℚ) - 1) * (|w S₀| * B) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcs]
  have hN : |w S₀| * ((Fintype.card F : ℚ) - s)
      ≤ (((smallSets s).card : ℚ) - 1) * (|w S₀| * B) := by
    have e : w S₀ * ((Fintype.card F : ℚ) - s) = - ∑ S ∈ (smallSets s).erase S₀, w S * cor S := by
      rw [hdiag] at hsplit; linarith
    calc |w S₀| * ((Fintype.card F : ℚ) - s)
        ≤ |w S₀| * |(Fintype.card F : ℚ) - s| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ = |w S₀ * ((Fintype.card F : ℚ) - s)| := (abs_mul _ _).symm
      _ = |∑ S ∈ (smallSets s).erase S₀, w S * cor S| := by rw [e, abs_neg]
      _ ≤ _ := hRle
  have hB' : (((smallSets s).card : ℚ) - 1) * B < (Fintype.card F : ℚ) - s := by
    exact_mod_cast hB
  have := mul_lt_mul_of_pos_left hB' hm
  nlinarith

/-- Index differences: `dlt p q` is the symmetric difference of the sets attached to `p`, `q`
(`none` stands for the empty set, `some i` for `{i}`). -/
def dlt : Option (Fin s) → Option (Fin s) → Finset (Fin s)
  | none, none => ∅
  | none, some j => {j}
  | some i, none => {i}
  | some i, some j => if i = j then ∅ else {i, j}

lemma dlt_mem (p q : Option (Fin s)) : dlt p q ∈ smallSets s := by
  rcases p with _ | i <;> rcases q with _ | j
  · simp [dlt, smallSets]
  · simp [dlt, smallSets]
  · simp [dlt, smallSets]
  · by_cases hij : i = j
    · simp [dlt, smallSets, hij]
    · simp [dlt, smallSets, hij, Finset.card_le_two]

lemma dlt_eq_empty (p q : Option (Fin s)) : dlt p q = ∅ ↔ p = q := by
  rcases p with _ | i <;> rcases q with _ | j
  · simp [dlt]
  · simp [dlt]
  · simp [dlt]
  · by_cases hij : i = j
    · simp [dlt, hij]
    · simp [dlt, hij]

lemma dlt_eq_single (i : Fin s) (p q : Option (Fin s)) :
    dlt p q = {i} ↔ (p = none ∧ q = some i) ∨ (p = some i ∧ q = none) := by
  rcases p with _ | j <;> rcases q with _ | k
  · simp [dlt]
  · simp [dlt]
  · simp [dlt]
  · by_cases hjk : j = k
    · simp [dlt, hjk]
    · simp only [dlt, if_neg hjk]
      constructor
      · intro h
        exfalso
        have := congrArg Finset.card h
        rw [Finset.card_pair hjk, Finset.card_singleton] at this
        omega
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> simp at h

/-- Coefficient vector `(c, u)` indexed by `Option (Fin s)`. -/
def vv (c : ℚ) (u : Fin s → ℚ) : Option (Fin s) → ℚ
  | none => c
  | some i => u i

/-- The functions `1` and `χ (z - a i)`, indexed by `Option (Fin s)`. -/
def psi (a : Fin s ↪ F) (z : F) : Option (Fin s) → ℚ
  | none => 1
  | some i => (quadraticChar F (z - a i) : ℚ)

lemma psi_mul (a : Fin s ↪ F) (z : F) (hz : z ∉ Set.range a) (p q : Option (Fin s)) :
    psi a z p * psi a z q = (gProd a (dlt p q) z : ℚ) := by
  rcases p with _ | i <;> rcases q with _ | j
  · simp [psi, dlt, gProd]
  · simp [psi, dlt, gProd]
  · simp [psi, dlt, gProd]
  · by_cases hij : i = j
    · subst hij
      have hne : z - a i ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩)
      have hsq : (quadraticChar F (z - a i) : ℚ) * (quadraticChar F (z - a i) : ℚ) = 1 := by
        have := quadraticChar_sq_one hne
        rw [pow_two] at this
        exact_mod_cast this
      have e1 : dlt (some i) (some i) = (∅ : Finset (Fin s)) := by simp [dlt]
      have e2 : gProd a (∅ : Finset (Fin s)) z = 1 := by simp [gProd]
      rw [e1, e2, Int.cast_one]
      exact hsq
    · simp [psi, dlt, gProd, hij, Finset.prod_pair hij]

/-- A `±1`-valued `c + ∑ u_i χ (z - a_i)` off `A` is `0 + (one character)` or the constant `±1`. -/
theorem paley_run (a : Fin s ↪ F) (B : ℤ) (hW : WeilBound a B)
    (hB : (((smallSets s).card : ℤ) - 1) * B < (Fintype.card F : ℤ) - s)
    (c : ℚ) (u : Fin s → ℚ)
    (h : ∀ z : F, z ∉ Set.range a → (c + ∑ i, u i * (quadraticChar F (z - a i) : ℚ)) ^ 2 = 1) :
    c = 0 ∨ ((c = 1 ∨ c = -1) ∧ ∀ i, u i = 0) := by
  obtain ⟨aT, haT⟩ : ∃ aT : Finset (Fin s) → ℚ, ∀ T, aT T =
      ∑ p, ∑ q, (if dlt p q = T then vv c u p * vv c u q else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Finset (Fin s) → ℚ, ∀ T, w T = aT T - (if T = ∅ then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hid : ∀ z : F, ∑ T ∈ smallSets s, aT T * (gProd a T z : ℚ)
      = ∑ p, ∑ q, vv c u p * vv c u q * (gProd a (dlt p q) z : ℚ) := by
    intro z
    calc ∑ T ∈ smallSets s, aT T * (gProd a T z : ℚ)
        = ∑ T ∈ smallSets s, ∑ p, ∑ q,
            (if dlt p q = T then vv c u p * vv c u q * (gProd a T z : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [haT T, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [ite_mul, zero_mul]
      _ = ∑ p, ∑ q, ∑ T ∈ smallSets s,
            (if dlt p q = T then vv c u p * vv c u q * (gProd a T z : ℚ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ p, ∑ q, vv c u p * vv c u q * (gProd a (dlt p q) z : ℚ) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_ite_eq, if_pos (dlt_mem p q)]
  have hempty : (∅ : Finset (Fin s)) ∈ smallSets s := by simp [smallSets]
  have hw0 : ∀ z : F, z ∉ Set.range a → ∑ T ∈ smallSets s, w T * (gProd a T z : ℚ) = 0 := by
    intro z hz
    have e2 : ∑ T ∈ smallSets s, (if T = ∅ then (1 : ℚ) else 0) * (gProd a T z : ℚ) = 1 := by
      simp [ite_mul, Finset.sum_ite_eq', hempty, gProd]
    have e3 : ∑ T ∈ smallSets s, aT T * (gProd a T z : ℚ)
        = (c + ∑ i, u i * (quadraticChar F (z - a i) : ℚ)) ^ 2 := by
      rw [hid z]
      have hs : ∑ p, vv c u p * psi a z p = c + ∑ i, u i * (quadraticChar F (z - a i) : ℚ) := by
        rw [Fintype.sum_option]
        simp [vv, psi]
      calc ∑ p, ∑ q, vv c u p * vv c u q * (gProd a (dlt p q) z : ℚ)
          = ∑ p, ∑ q, (vv c u p * psi a z p) * (vv c u q * psi a z q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← psi_mul a z hz p q]; ring
        _ = (∑ p, vv c u p * psi a z p) * (∑ q, vv c u q * psi a z q) :=
            (Finset.sum_mul_sum _ _ _ _).symm
        _ = (c + ∑ i, u i * (quadraticChar F (z - a i) : ℚ)) ^ 2 := by rw [hs, sq]
    have e4 : ∑ T ∈ smallSets s, w T * (gProd a T z : ℚ)
        = ∑ T ∈ smallSets s, aT T * (gProd a T z : ℚ)
          - ∑ T ∈ smallSets s, (if T = ∅ then (1 : ℚ) else 0) * (gProd a T z : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hwdef T, sub_mul]
    rw [e4, e2, e3, h z hz]; ring
  have hall := indep a B hW hB w hw0
  have haT0 : aT ∅ = c * c + ∑ i, u i * u i := by
    rw [haT]
    simp only [dlt_eq_empty]
    simp [Finset.sum_ite_eq, Fintype.sum_option, vv]
  have haT1 : ∀ i, aT {i} = c * u i + u i * c := by
    intro i
    rw [haT]
    simp only [dlt_eq_single]
    simp [Fintype.sum_option, vv]
    try ring
  have h0 : c * c + ∑ i, u i * u i = 1 := by
    have := hall ∅ hempty
    rw [hwdef, if_pos rfl, haT0] at this
    linarith
  have h1 : ∀ i, c * u i = 0 := by
    intro i
    have := hall {i} (by simp [smallSets])
    rw [hwdef, if_neg (Finset.singleton_ne_empty i), haT1] at this
    linarith
  by_cases hc : c = 0
  · left; exact hc
  · right
    have hu : ∀ i, u i = 0 := fun i => (mul_eq_zero.mp (h1 i)).resolve_left hc
    have hs0 : ∑ i, u i * u i = 0 := Finset.sum_eq_zero fun i _ => by rw [hu i]; ring
    have hcc : c * c = 1 := by linarith
    refine ⟨?_, hu⟩
    have : (c - 1) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith

lemma WeilBound.mono {a : Fin s ↪ F} {B B' : ℤ} (h : WeilBound a B) (hBB : B ≤ B') :
    WeilBound a B' :=
  fun S hS S' hS' hne => (h S hS S' hS' hne).trans hBB

end Weil

end PartialHad
