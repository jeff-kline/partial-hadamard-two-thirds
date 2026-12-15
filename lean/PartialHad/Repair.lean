import PartialHad.Basic
import PartialHad.Parity
import PartialHad.Paley

namespace PartialHad

open Matrix

/-- `N k = 1 + k + k (k - 1) / 2` (natural-number division): the number of sets `S ⊆ Fin k`
with `|S| ≤ 2`. -/
def pairCount (k : ℕ) : ℕ := 1 + k + k * (k - 1) / 2

/-- The columns lying on no run. -/
def badSet {F ι : Type*} {M : ℕ} (R : Fin M → F ↪ ι) : Set ι := (⋃ m, Set.range (R m))ᶜ

/-- N1: `parity_mod4` for any finite index type. -/
lemma parity_mod4' {ι : Type*} [Fintype ι] (a b e : ι → ℤ) (ha : IsSignVec a)
    (hb : IsSignVec b) (he : IsSignVec e) :
    (4 : ℤ) ∣ a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + Fintype.card ι := by
  have key : ∀ i, (4 : ℤ) ∣ a i * b i - a i * e i - b i * e i + 1 := by
    intro i
    rcases ha i with h1 | h1 <;> rcases hb i with h2 | h2 <;> rcases he i with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num
  have hsum : a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + (Fintype.card ι : ℤ)
      = ∑ i, (a i * b i - a i * e i - b i * e i + 1) := by
    simp [dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum]
  exact Finset.dvd_sum (fun i _ => key i)

/-- N2: a family of mutually orthogonal sign vectors cannot have a nontrivial combination
vanishing off a small set. -/
lemma dominant_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (f : Fin m → ι → ℤ)
    (hf : ∀ i, IsSignVec (f i))
    (hff : ∀ i j, f i ⬝ᵥ f j = if i = j then (Fintype.card ι : ℤ) else 0) (Y : Finset ι)
    (hY : m * Y.card < Fintype.card ι) (w : Fin m → ℚ)
    (hw : ∀ c, c ∉ Y → ∑ i, w i * (f i c : ℚ) = 0) : w = 0 := by
  by_contra hne
  have hne' : ∃ i, w i ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact hne (funext h')
  obtain ⟨i₁, hi₁⟩ := hne'
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |w i|) ⟨i₁, Finset.mem_univ _⟩
  have hm : 0 < |w i₀| := lt_of_lt_of_le (abs_pos.mpr hi₁) (hmax i₁ (Finset.mem_univ _))
  obtain ⟨G, hG⟩ : ∃ G : Fin m → ℚ, ∀ i, G i = ∑ c ∈ Yᶜ, (f i₀ c : ℚ) * (f i c : ℚ) :=
    ⟨_, fun _ => rfl⟩
  have hzero : ∑ i, w i * G i = 0 := by
    have e : ∑ c ∈ Yᶜ, (f i₀ c : ℚ) * ∑ i, w i * (f i c : ℚ) = ∑ i, w i * G i := by
      simp only [hG, Finset.mul_sum]
      exact (Finset.sum_comm).trans
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring)
    rw [← e]
    exact Finset.sum_eq_zero fun c hc => by rw [hw c (Finset.mem_compl.mp hc), mul_zero]
  have hdiag : G i₀ = (Fintype.card ι : ℚ) - Y.card := by
    rw [hG]
    have : ∀ c ∈ Yᶜ, (f i₀ c : ℚ) * (f i₀ c : ℚ) = 1 := by
      intro c _
      rcases hf i₀ c with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ Y)]
  have hoff : ∀ i, i ≠ i₀ → |G i| ≤ Y.card := by
    intro i hi
    have hfull : ∑ c, (f i₀ c : ℚ) * (f i c : ℚ) = 0 := by
      have := hff i₀ i
      rw [if_neg (Ne.symm hi)] at this
      have h2 : ((f i₀ ⬝ᵥ f i : ℤ) : ℚ) = 0 := by rw [this]; simp
      simpa [dotProduct] using h2
    have hsplit := Finset.sum_compl_add_sum Y (fun c => (f i₀ c : ℚ) * (f i c : ℚ))
    rw [hfull] at hsplit
    rw [hG]
    have hY' : |∑ c ∈ Y, (f i₀ c : ℚ) * (f i c : ℚ)| ≤ Y.card := by
      calc |∑ c ∈ Y, (f i₀ c : ℚ) * (f i c : ℚ)|
          ≤ ∑ c ∈ Y, |(f i₀ c : ℚ) * (f i c : ℚ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c ∈ Y, (1 : ℚ) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rcases hf i₀ c with h | h <;> rcases hf i c with h' | h' <;> rw [h, h'] <;> norm_num
        _ = Y.card := by simp
    have : ∑ c ∈ Yᶜ, (f i₀ c : ℚ) * (f i c : ℚ) = -∑ c ∈ Y, (f i₀ c : ℚ) * (f i c : ℚ) := by
      linarith
    rw [this, abs_neg]
    exact hY'
  have hsplit : w i₀ * G i₀ + ∑ i ∈ Finset.univ.erase i₀, w i * G i = 0 :=
    (Finset.add_sum_erase Finset.univ (fun i => w i * G i) (Finset.mem_univ i₀)).trans hzero
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos i₀)
  have hRle : |∑ i ∈ Finset.univ.erase i₀, w i * G i|
      ≤ ((m : ℚ) - 1) * (|w i₀| * Y.card) := by
    calc |∑ i ∈ Finset.univ.erase i₀, w i * G i|
        ≤ ∑ i ∈ Finset.univ.erase i₀, |w i * G i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, (|w i₀| * (Y.card : ℚ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne := (Finset.mem_erase.mp hi).1
          rw [abs_mul]
          exact mul_le_mul (hmax i (Finset.mem_univ i)) (hoff i hne) (abs_nonneg _)
            (abs_nonneg _)
      _ = ((m : ℚ) - 1) * (|w i₀| * Y.card) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
          simp only [Finset.card_univ, Fintype.card_fin]
          rw [Nat.cast_sub hm1]
          push_cast
          ring
  have e : w i₀ * ((Fintype.card ι : ℚ) - Y.card)
      = - ∑ i ∈ Finset.univ.erase i₀, w i * G i := by
    rw [hdiag] at hsplit
    linarith
  have hN : |w i₀| * ((Fintype.card ι : ℚ) - Y.card)
      ≤ ((m : ℚ) - 1) * (|w i₀| * Y.card) := by
    calc |w i₀| * ((Fintype.card ι : ℚ) - Y.card)
        ≤ |w i₀| * |(Fintype.card ι : ℚ) - Y.card| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ = |w i₀ * ((Fintype.card ι : ℚ) - Y.card)| := (abs_mul _ _).symm
      _ = |∑ i ∈ Finset.univ.erase i₀, w i * G i| := by rw [e, abs_neg]
      _ ≤ _ := hRle
  have hY' : (m : ℚ) * Y.card < Fintype.card ι := by exact_mod_cast hY
  nlinarith [mul_pos hm (sub_pos.mpr hY')]

/-! ### Counting sets of size at most two -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma card_smallSets_le (s : ℕ) : (smallSets s).card ≤ pairCount s := by
  have hsub : smallSets s ⊆ (Finset.powersetCard 0 (Finset.univ : Finset (Fin s)) ∪
      Finset.powersetCard 1 Finset.univ) ∪ Finset.powersetCard 2 Finset.univ := by
    intro S hS
    simp only [smallSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_union_le (Finset.powersetCard 0 (Finset.univ : Finset (Fin s)))
    (Finset.powersetCard 1 Finset.univ)
  have c0 : (Finset.powersetCard 0 (Finset.univ : Finset (Fin s))).card = 1 := by
    simp [Finset.card_powersetCard]
  have c1 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin s))).card = s := by
    simp [Finset.card_powersetCard]
  have c2 : (Finset.powersetCard 2 (Finset.univ : Finset (Fin s))).card = s * (s - 1) / 2 := by
    simp [Finset.card_powersetCard, Nat.choose_two_right]
  unfold pairCount
  omega

lemma weilBound_nonneg {s : ℕ} {a : Fin s ↪ F} {B : ℤ} (hs : 0 < s) (h : WeilBound a B) :
    0 ≤ B := by
  have h0 : (∅ : Finset (Fin s)) ∈ smallSets s := by simp [smallSets]
  have h1 : ({⟨0, hs⟩} : Finset (Fin s)) ∈ smallSets s := by simp [smallSets]
  have := h ∅ h0 {⟨0, hs⟩} h1 (Finset.singleton_ne_empty _).symm
  exact le_trans (abs_nonneg _) this

lemma hB_s {s k : ℕ} {B : ℤ} (a : Fin s ↪ F) (hW : WeilBound a B) (hsk : s ≤ k)
    (hB : ((pairCount k : ℤ) - 1) * B < (Fintype.card F : ℤ) - k) :
    (((smallSets s).card : ℤ) - 1) * B < (Fintype.card F : ℤ) - s := by
  have hcard := card_smallSets_le s
  have hdiv : s * (s - 1) / 2 ≤ k * (k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hsk (Nat.sub_le_sub_right hsk 1))
  have hpc : pairCount s ≤ pairCount k := by
    unfold pairCount
    omega
  have hmem0 : (∅ : Finset (Fin s)) ∈ smallSets s := by simp [smallSets]
  have hpos : 1 ≤ (smallSets s).card := Finset.card_pos.mpr ⟨∅, hmem0⟩
  by_cases hs : s = 0
  · subst hs
    have h1 : (smallSets 0).card = 1 := by
      have : pairCount 0 = 1 := by simp [pairCount]
      omega
    rw [h1]
    have hc : 0 < Fintype.card F := Fintype.card_pos
    have e0 : (((1 : ℕ) : ℤ) - 1) * B = 0 := by norm_num
    rw [e0]
    omega
  · have hB0 := weilBound_nonneg (Nat.pos_of_ne_zero hs) hW
    have h2 : (((smallSets s).card : ℤ) - 1) ≤ ((pairCount k : ℤ) - 1) := by
      have : ((smallSets s).card : ℤ) ≤ pairCount k := by exact_mod_cast hcard.trans hpc
      linarith
    have h3 : (((smallSets s).card : ℤ) - 1) * B ≤ ((pairCount k : ℤ) - 1) * B :=
      mul_le_mul_of_nonneg_right h2 hB0
    have : (s : ℤ) ≤ k := by exact_mod_cast hsk
    linarith

/-- Grouping the run positions of the deleted rows. -/
lemma group_positions {k : ℕ} (p' : Fin k → F) (coef : Fin k → ℚ) :
    ∃ (s : ℕ) (a : Fin s ↪ F) (u : Fin s → ℚ), s ≤ k ∧ Set.range a = Set.range p' ∧
      ∀ q : F, ∑ i, coef i * (quadraticChar F (q - p' i) : ℚ)
        = ∑ l, u l * (quadraticChar F (q - a l) : ℚ) := by
  classical
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Finset F, Pm = Finset.univ.image p' := ⟨_, rfl⟩
  have hP : ∀ y, y ∈ Pm ↔ ∃ i, p' i = y := by
    intro y
    rw [hPm]
    simp
  have hmem : ∀ i, p' i ∈ Pm := fun i => (hP _).mpr ⟨i, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin k → Fin Pm.card,
      ∀ i, (Pm.equivFin.symm (σ i)).1 = p' i :=
    ⟨fun i => Pm.equivFin ⟨p' i, hmem i⟩, fun i => by simp⟩
  have hinj : Function.Injective (fun l : Fin Pm.card => (Pm.equivFin.symm l).1) :=
    fun l l' h => Pm.equivFin.symm.injective (Subtype.ext h)
  refine ⟨Pm.card, ⟨fun l => (Pm.equivFin.symm l).1, hinj⟩,
    fun l => ∑ i ∈ Finset.univ.filter (fun i => σ i = l), coef i, ?_, ?_, ?_⟩
  · rw [hPm]
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := p')
  · ext y
    constructor
    · rintro ⟨l, rfl⟩
      obtain ⟨i, hi⟩ := (hP _).mp (Pm.equivFin.symm l).2
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, hσ i⟩
  · intro q
    calc ∑ i, coef i * (quadraticChar F (q - p' i) : ℚ)
        = ∑ i, coef i * (quadraticChar F (q - (Pm.equivFin.symm (σ i)).1) : ℚ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hσ i]
      _ = ∑ l, ∑ i ∈ Finset.univ.filter (fun i => σ i = l),
            coef i * (quadraticChar F (q - (Pm.equivFin.symm (σ i)).1) : ℚ) :=
          (Finset.sum_fiberwise Finset.univ σ _).symm
      _ = ∑ l, (∑ i ∈ Finset.univ.filter (fun i => σ i = l), coef i) *
            (quadraticChar F (q - (Pm.equivFin.symm l).1) : ℚ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]

end Count

/-! ### The data of the repair argument -/

/-- The hypotheses of `no_net_gain` used by the per-vector argument, bundled. -/
structure RData (F : Type*) [Field F] [Fintype F] [DecidableEq F] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (M r k : ℕ) where
  R : Fin M → F ↪ ι
  b : ℕ
  hb : b = (badSet R).ncard
  A' : Fin r → ι → ℤ
  d : Fin k → ι → ℤ
  ε : Fin k → Fin M → ℤ
  p : Fin k → Fin M → F
  B : ℤ
  i₀ : Fin r
  hn : Fintype.card ι % 8 = 4
  hA' : ∀ i, IsSignVec (A' i)
  hd : ∀ i, IsSignVec (d i)
  hdd : ∀ i i', d i ⬝ᵥ d i' = if i = i' then (Fintype.card ι : ℤ) else 0
  hAd : ∀ i i', A' i ⬝ᵥ d i' = 0
  hmax : ∀ x : ι → ℤ, IsSignVec x → (∀ i, A' i ⬝ᵥ x = 0) → (∀ i, d i ⬝ᵥ x = 0) → False
  hker : ∀ z : ι → ℚ, (∀ i, (fun c => (A' i c : ℚ)) ⬝ᵥ z = 0) →
    (∀ i, (fun c => (d i c : ℚ)) ⬝ᵥ z = 0) → ∀ m q q', z (R m q) = z (R m q')
  hε : ∀ i m, ε i m = 1 ∨ ε i m = -1
  hp : ∀ i m q, q ≠ p i m → d i (R m q) = ε i m * quadraticChar F (q - p i m)
  hweil : ∀ s ≤ k, ∀ a : Fin s ↪ F, WeilBound a B
  hB : ((pairCount k : ℤ) - 1) * B < (Fintype.card F : ℤ) - k
  hc₂ : k * (b + k * M) < Fintype.card ι

/-- `badSet` as a `Finset`. -/
noncomputable def badFin {F ι : Type*} [Fintype ι] {M : ℕ} (R : Fin M → F ↪ ι) : Finset ι := by
  classical exact Finset.univ.filter (fun c => c ∈ badSet R)

lemma mem_badFin {F ι : Type*} [Fintype ι] {M : ℕ} (R : Fin M → F ↪ ι) (c : ι) :
    c ∈ badFin R ↔ c ∈ badSet R := by
  simp [badFin]

lemma coe_badFin {F ι : Type*} [Fintype ι] {M : ℕ} (R : Fin M → F ↪ ι) :
    (badFin R : Set ι) = badSet R := by
  ext c
  simp [mem_badFin]

lemma card_badFin {F ι : Type*} [Fintype ι] {M : ℕ} (R : Fin M → F ↪ ι) :
    (badFin R).card = (badSet R).ncard := by
  rw [← coe_badFin, Set.ncard_coe_finset]

namespace RData

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {M r k : ℕ}

/-- N3: the coefficient `c i = (x · d i) / n`. -/
noncomputable def cc (D : RData F ι M r k) (x : ι → ℤ) (i : Fin k) : ℚ :=
  ((x ⬝ᵥ D.d i : ℤ) : ℚ) / (Fintype.card ι : ℚ)

/-- N3: the residual `z = x - ∑ c i d i`. -/
noncomputable def zz (D : RData F ι M r k) (x : ι → ℤ) : ι → ℚ :=
  fun c => (x c : ℚ) - ∑ i, D.cc x i * (D.d i c : ℚ)

lemma dot_zz (D : RData F ι M r k) (u x : ι → ℤ) :
    (fun c => (u c : ℚ)) ⬝ᵥ D.zz x
      = ((u ⬝ᵥ x : ℤ) : ℚ) - ∑ i, D.cc x i * ((u ⬝ᵥ D.d i : ℤ) : ℚ) := by
  simp only [zz, dotProduct, mul_sub, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  congr 1
  refine (Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

lemma card_pos' (D : RData F ι M r k) : (Fintype.card ι : ℚ) ≠ 0 := by
  have := D.hn
  exact Nat.cast_ne_zero.mpr (by omega)

lemma zz_orth (D : RData F ι M r k) {x : ι → ℤ} (hxA : ∀ i, D.A' i ⬝ᵥ x = 0) :
    (∀ i, (fun c => (D.A' i c : ℚ)) ⬝ᵥ D.zz x = 0) ∧
      (∀ i, (fun c => (D.d i c : ℚ)) ⬝ᵥ D.zz x = 0) := by
  constructor
  · intro i
    rw [dot_zz, hxA i]
    simp [D.hAd]
  · intro i
    rw [dot_zz]
    simp only [D.hdd]
    have h1 : ∑ i', D.cc x i' * ((if i = i' then (Fintype.card ι : ℤ) else 0 : ℤ) : ℚ)
        = D.cc x i * (Fintype.card ι : ℚ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg (Ne.symm hj)]
        simp
      · intro h'
        exact absurd (Finset.mem_univ i) h'
    have hn0 : (Fintype.card ι : ℚ) ≠ 0 := D.card_pos'
    rw [h1, dotProduct_comm (D.d i) x, sub_eq_zero]
    unfold RData.cc
    first
    | (field_simp; done)
    | (field_simp; ring)
    | rw [div_mul_cancel₀ _ D.card_pos']

lemma four_dvd (D : RData F ι M r k) {x : ι → ℤ} (hx : IsSignVec x)
    (hxA : ∀ i, D.A' i ⬝ᵥ x = 0) (i : Fin k) : (4 : ℤ) ∣ x ⬝ᵥ D.d i := by
  have h := parity_mod4' x (D.d i) (D.A' D.i₀) hx (D.hd i) (D.hA' D.i₀)
  have h1 : x ⬝ᵥ D.A' D.i₀ = 0 := by rw [dotProduct_comm]; exact hxA _
  have h2 : D.d i ⬝ᵥ D.A' D.i₀ = 0 := by rw [dotProduct_comm]; exact D.hAd _ _
  have hn := D.hn
  rw [h1, h2] at h
  omega

/-- N5: `m₀ z` is an integer vector with all entries of the same parity. -/
lemma same_parity (D : RData F ι M r k) {x : ι → ℤ} (hx : IsSignVec x)
    (hxA : ∀ i, D.A' i ⬝ᵥ x = 0) :
    ∃ (Z : ι → ℤ) (m₀ : ℤ), Odd m₀ ∧ (∀ c, (Z c : ℚ) = m₀ * D.zz x c) ∧
      ∀ c c', (2 : ℤ) ∣ Z c - Z c' := by
  have hn := D.hn
  obtain ⟨m₀, hcard4, hodd⟩ : ∃ m₀ : ℤ, (Fintype.card ι : ℤ) = 4 * m₀ ∧ Odd m₀ :=
    ⟨((Fintype.card ι / 8 : ℕ) : ℤ) * 2 + 1, by omega,
      ⟨((Fintype.card ι / 8 : ℕ) : ℤ), by omega⟩⟩
  have hdv : ∀ i, ∃ jj : ℤ, x ⬝ᵥ D.d i = 4 * jj := fun i => D.four_dvd hx hxA i
  choose j hj using hdv
  have hm0q : (m₀ : ℚ) ≠ 0 := by
    have : m₀ ≠ 0 := by
      obtain ⟨t, ht⟩ := hodd
      omega
    exact_mod_cast this
  have hnq : (Fintype.card ι : ℚ) = 4 * m₀ := by exact_mod_cast hcard4
  have hcc : ∀ i, (m₀ : ℚ) * D.cc x i = j i := by
    intro i
    unfold RData.cc
    rw [hj i, hnq]
    push_cast
    first
    | (field_simp; done)
    | (field_simp; ring)
  refine ⟨fun c => m₀ * x c - ∑ i, j i * D.d i c, m₀, hodd, ?_, ?_⟩
  · intro c
    simp only [RData.zz]
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← hcc i]; ring
  · intro c c'
    have e : (m₀ * x c - ∑ i, j i * D.d i c) - (m₀ * x c' - ∑ i, j i * D.d i c')
        = m₀ * (x c - x c') - ∑ i, j i * (D.d i c - D.d i c') := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hs : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (2 : ℤ) ∣ a - b := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    show (2 : ℤ) ∣ (m₀ * x c - ∑ i, j i * D.d i c) - (m₀ * x c' - ∑ i, j i * D.d i c')
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left (hs _ _ (hx c) (hx c')) _)
      (Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (hs _ _ (D.hd i c) (D.hd i c')) _)

/-- N6: on each run the residual is constant, equal to `0` or to `±1` with the run
contribution of `∑ c i d i` vanishing off the positions. -/
lemma run_dichotomy (D : RData F ι M r k) {x : ι → ℤ} (hx : IsSignVec x)
    (hxA : ∀ i, D.A' i ⬝ᵥ x = 0) (m : Fin M) :
    ∃ ζ : ℚ, (∀ q, D.zz x (D.R m q) = ζ) ∧
      (ζ = 0 ∨ ((ζ = 1 ∨ ζ = -1) ∧ ∀ q : F, (∀ i, q ≠ D.p i m) →
        ∑ i, D.cc x i * (D.d i (D.R m q) : ℚ) = 0)) := by
  obtain ⟨hzA, hzd⟩ := D.zz_orth hxA
  have hconst := D.hker (D.zz x) hzA hzd m
  refine ⟨D.zz x (D.R m 0), fun q => hconst q 0, ?_⟩
  obtain ⟨s, a, u, hsk, hrange, hsum⟩ :=
    group_positions (fun i => D.p i m) (fun i => D.cc x i * (D.ε i m : ℚ))
  have hq : ∀ q : F, (∀ i, q ≠ D.p i m) →
      ∑ i, D.cc x i * (D.d i (D.R m q) : ℚ) = ∑ l, u l * (quadraticChar F (q - a l) : ℚ) := by
    intro q hq
    rw [← hsum q]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.hp i m q (hq i)]
    push_cast
    ring
  have hpal := paley_run a D.B (D.hweil s hsk a) (hB_s a (D.hweil s hsk a) hsk D.hB)
    (D.zz x (D.R m 0)) u (by
      intro z hz
      have hz2 : z ∉ Set.range (fun i => D.p i m) := by
        rw [← hrange]; exact hz
      have hz' : ∀ i, z ≠ D.p i m := fun i h => hz2 ⟨i, h.symm⟩
      have e1 := hq z hz'
      have e2 : D.zz x (D.R m 0) = D.zz x (D.R m z) := (hconst 0 z)
      have e3 : (x (D.R m z) : ℚ) = D.zz x (D.R m 0) + ∑ i, D.cc x i * (D.d i (D.R m z) : ℚ) := by
        rw [e2]
        simp only [RData.zz]
        ring
      rw [← e1, ← e3]
      rcases hx (D.R m z) with h | h <;> rw [h] <;> norm_num)
  rcases hpal with h0 | ⟨h1, hu⟩
  · exact Or.inl h0
  · refine Or.inr ⟨h1, fun q hq' => ?_⟩
    rw [hq q hq']
    exact Finset.sum_eq_zero fun l _ => by rw [hu l, zero_mul]

/-- N7 to N9: for one vector, a representation on the good columns. -/
lemma per_x (D : RData F ι M r k) {x : ι → ℤ} (hx : IsSignVec x)
    (hxA : ∀ i, D.A' i ⬝ᵥ x = 0) :
    ∃ C : Fin k → ℚ, ∀ c, c ∉ badSet D.R → (x c : ℚ) = ∑ i, C i * (D.d i c : ℚ) := by
  choose ζ hζ hdich using fun m => D.run_dichotomy hx hxA m
  obtain ⟨Z, m₀, hodd, hZ, hpar⟩ := D.same_parity hx hxA
  have hmem : ∀ c, c ∉ badSet D.R → ∃ m q, D.R m q = c := by
    intro c hc
    have hc' : ¬ c ∉ ⋃ m, Set.range (D.R m) := hc
    rw [not_not] at hc'
    obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hc'
    exact ⟨m, q, hq⟩
  have hx0 : ∀ c, (x c : ℚ) = D.zz x c + ∑ i, D.cc x i * (D.d i c : ℚ) := by
    intro c
    simp only [RData.zz]
    ring
  by_cases hall0 : ∀ m, ζ m = 0
  · refine ⟨D.cc x, fun c hc => ?_⟩
    obtain ⟨m, q, rfl⟩ := hmem c hc
    rw [hx0, hζ m q, hall0 m, zero_add]
  · exfalso
    push_neg at hall0
    obtain ⟨m₁, hm₁⟩ := hall0
    have hnz : ∀ m, ζ m ≠ 0 := by
      intro m hm
      have h1 : ζ m₁ = 1 ∨ ζ m₁ = -1 := ((hdich m₁).resolve_left hm₁).1
      have hz1 := hZ (D.R m₁ 0)
      have hz2 := hZ (D.R m 0)
      rw [hζ m₁ 0] at hz1
      rw [hζ m 0, hm] at hz2
      have hpar' := hpar (D.R m₁ 0) (D.R m 0)
      obtain ⟨t, ht⟩ := hodd
      rw [mul_zero] at hz2
      have e2 : Z (D.R m 0) = 0 := by exact_mod_cast hz2
      rcases h1 with h1 | h1
      · rw [h1, mul_one] at hz1
        have e1 : Z (D.R m₁ 0) = m₀ := by exact_mod_cast hz1
        omega
      · rw [h1, mul_neg_one] at hz1
        have e1 : Z (D.R m₁ 0) = -m₀ := by exact_mod_cast hz1
        omega
    obtain ⟨Y, hY⟩ : ∃ Y : Finset ι, Y = badFin D.R ∪
        (Finset.univ : Finset (Fin M × Fin k)).image
          (fun mi => D.R mi.1 (D.p mi.2 mi.1)) := ⟨_, rfl⟩
    have hYcard : Y.card ≤ D.b + k * M := by
      have h1 : (badFin D.R).card = D.b := by rw [card_badFin, ← D.hb]
      have h2 : ((Finset.univ : Finset (Fin M × Fin k)).image
          (fun mi => D.R mi.1 (D.p mi.2 mi.1))).card ≤ k * M := by
        refine Finset.card_image_le.trans ?_
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact (mul_comm M k).le
      rw [hY]
      exact (Finset.card_union_le _ _).trans (by omega)
    have hYk : k * Y.card < Fintype.card ι :=
      lt_of_le_of_lt (Nat.mul_le_mul_left k hYcard) D.hc₂
    have hsum0 : ∀ c, c ∉ Y → ∑ i, D.cc x i * (D.d i c : ℚ) = 0 := by
      intro c hc
      have hcb : c ∉ badSet D.R := fun h =>
        hc (by rw [hY]; exact Finset.mem_union_left _ ((mem_badFin _ _).mpr h))
      obtain ⟨m, q, rfl⟩ := hmem c hcb
      refine ((hdich m).resolve_left (hnz m)).2 q (fun i hqi => hc ?_)
      rw [hY]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(m, i), Finset.mem_univ _, ?_⟩)
      show D.R m (D.p i m) = D.R m q
      rw [hqi]
    have hcz := dominant_zero D.d D.hd D.hdd Y hYk (D.cc x) hsum0
    have hzero : ∀ i, x ⬝ᵥ D.d i = 0 := by
      intro i
      have h0 : D.cc x i = 0 := congrFun hcz i
      unfold RData.cc at h0
      have h1 : ((x ⬝ᵥ D.d i : ℤ) : ℚ) = 0 := (div_eq_zero_iff.mp h0).resolve_right D.card_pos'
      exact_mod_cast h1
    exact D.hmax x hx hxA (fun i => by rw [dotProduct_comm]; exact hzero i)

end RData

end PartialHad
