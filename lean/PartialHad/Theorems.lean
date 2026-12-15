import PartialHad.Basic
import PartialHad.Repair

namespace PartialHad

open Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- No net gain (Section 6, abstract form).  `b` is the number of columns on no run. -/
theorem no_net_gain (hF : ringChar F ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M r k : ℕ) [Nonempty (Fin r)]
    (R : Fin M → F ↪ ι)
    (hR : ∀ m m', m ≠ m' → Disjoint (Set.range (R m)) (Set.range (R m')))
    (b : ℕ) (hb : b = (badSet R).ncard)
    (A' : Fin r → ι → ℤ) (d : Fin k → ι → ℤ)
    (ε : Fin k → Fin M → ℤ) (p : Fin k → Fin M → F) (B : ℤ)
    (hn : Fintype.card ι % 8 = 4)
    (hA' : ∀ i, IsSignVec (A' i)) (hd : ∀ i, IsSignVec (d i))
    (hdd : ∀ i i', d i ⬝ᵥ d i' = if i = i' then (Fintype.card ι : ℤ) else 0)
    (hAd : ∀ i i', A' i ⬝ᵥ d i' = 0)
    (hmax : ∀ x : ι → ℤ, IsSignVec x → (∀ i, A' i ⬝ᵥ x = 0) → (∀ i, d i ⬝ᵥ x = 0) → False)
    (hker : ∀ z : ι → ℚ, (∀ i, (fun c => (A' i c : ℚ)) ⬝ᵥ z = 0) →
      (∀ i, (fun c => (d i c : ℚ)) ⬝ᵥ z = 0) → ∀ m q q', z (R m q) = z (R m q'))
    (hε : ∀ i m, ε i m = 1 ∨ ε i m = -1)
    (hp : ∀ i m q, q ≠ p i m → d i (R m q) = ε i m * quadraticChar F (q - p i m))
    (hweil : ∀ s ≤ k, ∀ a : Fin s ↪ F, WeilBound a B)
    (hB : ((pairCount k : ℤ) - 1) * B < (Fintype.card F : ℤ) - k)
    (hc₁ : (k + 1) * b < Fintype.card ι) (hc₂ : k * (b + k * M) < Fintype.card ι) :
    ¬ ∃ x : Fin (k + 1) → ι → ℤ, (∀ j, IsSignVec (x j)) ∧
      (∀ j j', j ≠ j' → x j ⬝ᵥ x j' = 0) ∧ ∀ i j, A' i ⬝ᵥ x j = 0 := by
  classical
  rintro ⟨x, hxs, hxo, hxA⟩
  obtain ⟨D, hDR, hDd, hDA⟩ : ∃ D : RData F ι M r k, D.R = R ∧ D.d = d ∧ D.A' = A' :=
    ⟨⟨R, b, hb, A', d, ε, p, B, Classical.arbitrary (Fin r), hn, hA', hd, hdd, hAd, hmax, hker,
      hε, hp, hweil, hB, hc₂⟩, rfl, rfl, rfl⟩
  choose C hC using fun j => D.per_x (hxs j) (fun i => by rw [hDA]; exact hxA i j)
  have hC' : ∀ j c, c ∉ badSet R → (x j c : ℚ) = ∑ i, C j i * (d i c : ℚ) := by
    intro j c hc
    have := hC j c (by rw [hDR]; exact hc)
    rwa [hDd] at this
  have hfin : Module.finrank ℚ (Fin k → ℚ) < Module.finrank ℚ (Fin (k + 1) → ℚ) := by simp
  obtain ⟨w, hw0, hwk⟩ : ∃ w : Fin (k + 1) → ℚ, w ≠ 0 ∧
      Matrix.vecMul w (Matrix.of fun (j : Fin (k + 1)) (i : Fin k) => C j i) = 0 := by
    have hker' := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (Matrix.of fun (j : Fin (k + 1)) (i : Fin k) => C j i).vecMulLinear) hfin
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker'
    exact ⟨w, hw0, by simpa using LinearMap.mem_ker.mp hw⟩
  have hcomb : ∀ c, c ∉ badSet R → ∑ j, w j * (x j c : ℚ) = 0 := by
    intro c hc
    calc ∑ j, w j * (x j c : ℚ) = ∑ j, w j * ∑ i, C j i * (d i c : ℚ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hC' j c hc]
      _ = ∑ i, (∑ j, w j * C j i) * (d i c : ℚ) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact (Finset.sum_comm).trans
            (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have := congrFun hwk i
          have e : (∑ j, w j * C j i) = 0 := by simpa [Matrix.vecMul, dotProduct] using this
          rw [e, zero_mul]
  have hbF : (badFin R).card = b := by rw [card_badFin, ← hb]
  have hxx : ∀ j j', x j ⬝ᵥ x j' = if j = j' then (Fintype.card ι : ℤ) else 0 := by
    intro j j'
    by_cases h : j = j'
    · subst h
      simp [dot_self_sign (hxs j)]
    · simp [h, hxo j j' h]
  have hw := dominant_zero x hxs hxx (badFin R) (by rw [hbF]; exact hc₁) w
    (fun c hc => hcomb c (fun h => hc ((mem_badFin R c).mpr h)))
  exact hw0 hw

lemma pairCount_le_four {k : ℕ} (hk : k ≤ 2) : pairCount k ≤ 4 := by
  interval_cases k <;> simp [pairCount]

/-- The same for `k ≤ 2`, with the character-sum hypotheses replaced by `12 ≤ |F|`
(`B = 3`, and `3 * 3 < 12 - 2`). -/
theorem no_net_gain_le_two (hF : ringChar F ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M r k : ℕ) [Nonempty (Fin r)]
    (R : Fin M → F ↪ ι)
    (hR : ∀ m m', m ≠ m' → Disjoint (Set.range (R m)) (Set.range (R m')))
    (b : ℕ) (hb : b = (badSet R).ncard)
    (A' : Fin r → ι → ℤ) (d : Fin k → ι → ℤ)
    (ε : Fin k → Fin M → ℤ) (p : Fin k → Fin M → F)
    (hk : k ≤ 2) (hcard : 12 ≤ Fintype.card F)
    (hn : Fintype.card ι % 8 = 4)
    (hA' : ∀ i, IsSignVec (A' i)) (hd : ∀ i, IsSignVec (d i))
    (hdd : ∀ i i', d i ⬝ᵥ d i' = if i = i' then (Fintype.card ι : ℤ) else 0)
    (hAd : ∀ i i', A' i ⬝ᵥ d i' = 0)
    (hmax : ∀ x : ι → ℤ, IsSignVec x → (∀ i, A' i ⬝ᵥ x = 0) → (∀ i, d i ⬝ᵥ x = 0) → False)
    (hker : ∀ z : ι → ℚ, (∀ i, (fun c => (A' i c : ℚ)) ⬝ᵥ z = 0) →
      (∀ i, (fun c => (d i c : ℚ)) ⬝ᵥ z = 0) → ∀ m q q', z (R m q) = z (R m q'))
    (hε : ∀ i m, ε i m = 1 ∨ ε i m = -1)
    (hp : ∀ i m q, q ≠ p i m → d i (R m q) = ε i m * quadraticChar F (q - p i m))
    (hc₁ : (k + 1) * b < Fintype.card ι) (hc₂ : k * (b + k * M) < Fintype.card ι) :
    ¬ ∃ x : Fin (k + 1) → ι → ℤ, (∀ j, IsSignVec (x j)) ∧
      (∀ j j', j ≠ j' → x j ⬝ᵥ x j' = 0) ∧ ∀ i j, A' i ⬝ᵥ x j = 0 := by
  refine no_net_gain hF M r k R hR b hb A' d ε p 3 hn hA' hd hdd hAd hmax hker hε hp ?_ ?_ hc₁ hc₂
  · intro s hs a
    have hs2 : s ≤ 2 := hs.trans hk
    refine (weilBound_le_two hF hs2 a).mono ?_
    have : (s : ℤ) ≤ 2 := by exact_mod_cast hs2
    linarith
  · have := pairCount_le_four hk
    have hk' : (k : ℤ) ≤ 2 := by exact_mod_cast hk
    omega

/-! ### The Paley order-20 instance -/

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Paley Hadamard matrix of order 20: row 0 all ones; row `p + 1` has `-1` in column 0, `1` in
column `p + 1` and `χ (q - p)` in column `q + 1` for `q ≠ p`.  The shifts by 1 in the row and
column indices cancel, so the character argument is `(c : ZMod 19) - (a : ZMod 19)` and no
truncated subtraction occurs. -/
def paley20 : Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun a c =>
    if a.val = 0 then 1
    else if c.val = 0 then -1
    else if a.val = c.val then 1
    else quadraticChar (ZMod 19) ((c.val : ZMod 19) - (a.val : ZMod 19))

/-- The single run `q ↦ q + 1`. -/
def run20 : ZMod 19 ↪ Fin 20 :=
  ⟨fun q => ⟨q.val + 1, by have := ZMod.val_lt q; omega⟩, by
    intro a b h
    simp only [Fin.mk.injEq] at h
    exact ZMod.val_injective 19 (by omega)⟩

/-- Retained rows: row `0` and rows `3, …, 19`. -/
def keep20 (i : Fin 18) : Fin 20 := ⟨if i.val = 0 then 0 else i.val + 2, by split_ifs <;> omega⟩

/-- Deleted rows: `1` and `2`. -/
def del20 (i : Fin 2) : Fin 20 := ⟨i.val + 1, by omega⟩

/-- The single run, as a family indexed by `Fin 1`. -/
def R20 : Fin 1 → ZMod 19 ↪ Fin 20 := fun _ => run20

/-- Retained rows of the instance. -/
def A20 : Fin 18 → Fin 20 → ℤ := fun i => paley20 (keep20 i)

/-- Deleted rows of the instance. -/
def d20 : Fin 2 → Fin 20 → ℤ := fun i => paley20 (del20 i)

/-- Run signs `ε = 1`. -/
def ε20 : Fin 2 → Fin 1 → ℤ := fun _ _ => 1

/-- Run positions `p i = i`. -/
def p20 : Fin 2 → Fin 1 → ZMod 19 := fun i _ => (i.val : ZMod 19)

/-! #### Kernel-computable form of the Paley matrix -/

/-- The quadratic character of `ZMod 19`, as an explicit table (squares: 1, 4, 5, 6, 7, 9, 11,
16, 17). -/
def chi19 (a : ZMod 19) : ℤ :=
  if a = 0 then 0 else if a.val ∈ ([1, 4, 5, 6, 7, 9, 11, 16, 17] : List ℕ) then 1 else -1

lemma chi19_eq (a : ZMod 19) : quadraticChar (ZMod 19) a = chi19 a := by
  have key : ∀ a : ZMod 19, a ≠ 0 → ((∃ r : ZMod 19, a = r * r) ↔
      a.val ∈ ([1, 4, 5, 6, 7, 9, 11, 16, 17] : List ℕ)) := by decide +kernel
  rw [quadraticChar_apply]
  unfold quadraticCharFun chi19
  by_cases h0 : a = 0
  · simp [h0]
  · have h := key a h0
    by_cases hs : IsSquare a
    · have h' : a.val ∈ ([1, 4, 5, 6, 7, 9, 11, 16, 17] : List ℕ) := h.mp hs
      simp [h0, hs, h']
    · have h' : ¬ a.val ∈ ([1, 4, 5, 6, 7, 9, 11, 16, 17] : List ℕ) := fun hh => hs (h.mpr hh)
      simp [h0, hs, h']

/-- `paley20` with the character replaced by its table. -/
def paley20c : Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun a c =>
    if a.val = 0 then 1
    else if c.val = 0 then -1
    else if a.val = c.val then 1
    else chi19 ((c.val : ZMod 19) - (a.val : ZMod 19))

lemma paley20_eq : paley20 = paley20c := by
  ext a c
  simp only [paley20, paley20c, Matrix.of_apply, chi19_eq]

/-- A few entries below the diagonal (`c < a`), checked by `decide`: `χ(c - a)` is `±1`. -/
lemma paley20_entries :
    paley20 5 3 = 1 ∧ paley20 2 1 = -1 ∧ paley20 19 1 = 1 ∧ paley20 10 4 = -1 := by
  rw [paley20_eq]
  decide +kernel

/-- Every entry below the diagonal is `±1`. -/
lemma paley20_lower_sign :
    ∀ a c : Fin 20, c.val < a.val → paley20 a c = 1 ∨ paley20 a c = -1 := by
  have aux : ∀ a c : Fin 20, ¬ (c.val < a.val) ∨ paley20c a c = 1 ∨ paley20c a c = -1 := by
    decide +kernel
  intro a c h
  rw [paley20_eq]
  rcases aux a c with h' | h'
  · exact absurd h h'
  · exact h'

lemma paley20c_cols :
    ∀ c c' : Fin 20, ∑ r, paley20c r c * paley20c r c' = if c = c' then 20 else 0 := by
  decide +kernel

lemma paley20c_keep_sign : ∀ (i : Fin 18) (c : Fin 20),
    paley20c (keep20 i) c = 1 ∨ paley20c (keep20 i) c = -1 := by
  decide +kernel

lemma paley20c_del_sign : ∀ (i : Fin 2) (c : Fin 20),
    paley20c (del20 i) c = 1 ∨ paley20c (del20 i) c = -1 := by
  decide +kernel

lemma paley20c_dd : ∀ i i' : Fin 2,
    ∑ c, paley20c (del20 i) c * paley20c (del20 i') c = if i = i' then 20 else 0 := by
  decide +kernel

lemma paley20c_ad : ∀ (i : Fin 18) (i' : Fin 2),
    ∑ c, paley20c (keep20 i) c * paley20c (del20 i') c = 0 := by
  decide +kernel

lemma paley20_rows : ∀ r : Fin 20, (∃ i : Fin 18, keep20 i = r) ∨ (∃ i : Fin 2, del20 i = r) := by
  decide +kernel

lemma paley20_hp : ∀ (i : Fin 2) (q : ZMod 19), q ≠ (i.val : ZMod 19) →
    paley20c (del20 i) (run20 q) = 1 * chi19 (q - (i.val : ZMod 19)) := by
  decide +kernel

lemma paley20_kernel {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : Fin 20 → R)
    (h : ∀ r, ∑ c, (paley20 r c : R) * z c = 0) : z = 0 := by
  funext c0
  have colsR : ∀ c, ∑ r, (paley20 r c0 : R) * (paley20 r c : R)
      = if c0 = c then (20 : R) else 0 := by
    intro c
    have h1 := paley20c_cols c0 c
    rw [← paley20_eq] at h1
    by_cases hc : c0 = c
    · rw [if_pos hc] at h1 ⊢
      have := congrArg (Int.cast : ℤ → R) h1
      push_cast at this
      exact this
    · rw [if_neg hc] at h1 ⊢
      have := congrArg (Int.cast : ℤ → R) h1
      push_cast at this
      exact this
  have e : ∑ r, (paley20 r c0 : R) * (∑ c, (paley20 r c : R) * z c) = 20 * z c0 := by
    calc ∑ r, (paley20 r c0 : R) * (∑ c, (paley20 r c : R) * z c)
        = ∑ c, (∑ r, (paley20 r c0 : R) * (paley20 r c : R)) * z c := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact (Finset.sum_comm).trans
            (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring)
      _ = ∑ c, (if c0 = c then (20 : R) else 0) * z c :=
          Finset.sum_congr rfl fun c _ => by rw [colsR c]
      _ = 20 * z c0 := by simp [ite_mul, Finset.sum_ite_eq]
  have e0 : ∑ r, (paley20 r c0 : R) * (∑ c, (paley20 r c : R) * z c) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [h r, mul_zero]
  rw [e0] at e
  have h20 : (20 : R) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp e.symm).resolve_left h20

lemma badSet_R20 : badSet R20 = {(0 : Fin 20)} := by
  have key : ∀ c : Fin 20, (∃ q : ZMod 19, run20 q = c) ↔ c ≠ 0 := by decide +kernel
  ext c
  constructor
  · intro h
    have h' : c ∉ ⋃ m, Set.range (R20 m) := h
    by_contra hc0
    exact h' (Set.mem_iUnion.mpr ⟨0, (key c).mpr fun h0 => hc0 (Set.mem_singleton_iff.mpr h0)⟩)
  · intro h hmem
    rw [Set.mem_singleton_iff] at h
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
    exact (key c).mp hm h

/-- Every hypothesis of `no_net_gain_le_two` holds for the Paley matrix of order 20 with the rows
`1` and `2` deleted (`k = 2`, `M = 1`, `n = 20`, `b = 1`).  The matrix is square and
nonsingular, so the maximality and kernel hypotheses hold trivially and the conclusion already
follows by counting.  The instance exercises neither the parity step nor the Paley-run lemma; it
only shows that the hypotheses can be met. -/
theorem paley20_instance :
    ringChar (ZMod 19) ≠ 2 ∧
    (∀ m m' : Fin 1, m ≠ m' → Disjoint (Set.range (R20 m)) (Set.range (R20 m'))) ∧
    (1 = (badSet R20).ncard) ∧
    (2 ≤ 2) ∧ 12 ≤ Fintype.card (ZMod 19) ∧
    Fintype.card (Fin 20) % 8 = 4 ∧
    (∀ i, IsSignVec (A20 i)) ∧ (∀ i, IsSignVec (d20 i)) ∧
    (∀ i i', d20 i ⬝ᵥ d20 i' = if i = i' then (Fintype.card (Fin 20) : ℤ) else 0) ∧
    (∀ i i', A20 i ⬝ᵥ d20 i' = 0) ∧
    (∀ x : Fin 20 → ℤ, IsSignVec x → (∀ i, A20 i ⬝ᵥ x = 0) → (∀ i, d20 i ⬝ᵥ x = 0) → False) ∧
    (∀ z : Fin 20 → ℚ, (∀ i, (fun c => (A20 i c : ℚ)) ⬝ᵥ z = 0) →
      (∀ i, (fun c => (d20 i c : ℚ)) ⬝ᵥ z = 0) → ∀ m q q', z (R20 m q) = z (R20 m q')) ∧
    (∀ i m, ε20 i m = 1 ∨ ε20 i m = -1) ∧
    (∀ i m q, q ≠ p20 i m → d20 i (R20 m q) = ε20 i m * quadraticChar (ZMod 19) (q - p20 i m)) ∧
    (2 + 1) * 1 < Fintype.card (Fin 20) ∧ 2 * (1 + 2 * 1) < Fintype.card (Fin 20) := by
  have hrows : ∀ (x : Fin 20 → ℤ), (∀ i, A20 i ⬝ᵥ x = 0) → (∀ i, d20 i ⬝ᵥ x = 0) →
      ∀ r, ∑ c, (paley20 r c : ℤ) * x c = 0 := by
    intro x hA hd r
    rcases paley20_rows r with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hA i
    · exact hd i
  refine ⟨?_, ?_, ?_, le_refl 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ZMod.ringChar_zmod_n]; norm_num
  · intro m m' h
    exact absurd (Subsingleton.elim m m') h
  · rw [badSet_R20]; simp
  · rw [ZMod.card]; norm_num
  · simp
  · intro i c
    show paley20 (keep20 i) c = 1 ∨ paley20 (keep20 i) c = -1
    rw [paley20_eq]
    exact paley20c_keep_sign i c
  · intro i c
    show paley20 (del20 i) c = 1 ∨ paley20 (del20 i) c = -1
    rw [paley20_eq]
    exact paley20c_del_sign i c
  · intro i i'
    show ∑ c, paley20 (del20 i) c * paley20 (del20 i') c =
      if i = i' then ((Fintype.card (Fin 20) : ℕ) : ℤ) else 0
    rw [paley20_eq, Fintype.card_fin]
    simpa using paley20c_dd i i'
  · intro i i'
    show ∑ c, paley20 (keep20 i) c * paley20 (del20 i') c = 0
    rw [paley20_eq]
    exact paley20c_ad i i'
  · intro x hx hA hd
    have hz := paley20_kernel x (hrows x hA hd)
    have h0 : x 0 = 0 := congrFun hz 0
    rcases hx 0 with h | h <;> omega
  · intro z hA hd m q q'
    have hz : z = 0 := paley20_kernel z (fun r => by
      rcases paley20_rows r with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hA i
      · exact hd i)
    rw [hz]
    rfl
  · intro i m
    exact Or.inl rfl
  · intro i m q hq
    have key := paley20_hp i q hq
    show paley20 (del20 i) (run20 q) = 1 * quadraticChar (ZMod 19) (q - (i.val : ZMod 19))
    rw [paley20_eq, chi19_eq]
    exact key
  · simp
  · simp

/-- The conclusion of `no_net_gain_le_two` for the Paley data of order 20, by application. -/
theorem paley20_applies :
    ¬ ∃ x : Fin (2 + 1) → Fin 20 → ℤ, (∀ j, IsSignVec (x j)) ∧
      (∀ j j', j ≠ j' → x j ⬝ᵥ x j' = 0) ∧ ∀ i j, A20 i ⬝ᵥ x j = 0 := by
  obtain ⟨hF, hR, hb, hk, hcard, hn, hA', hd, hdd, hAd, hmax, hker, hε, hp, hc₁, hc₂⟩ :=
    paley20_instance
  exact no_net_gain_le_two (F := ZMod 19) hF (ι := Fin 20) 1 18 2 R20 hR 1 hb A20 d20 ε20 p20 hk
    hcard hn hA' hd hdd hAd hmax hker hε hp hc₁ hc₂

end PartialHad
