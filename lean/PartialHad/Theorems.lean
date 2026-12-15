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
  sorry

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
  sorry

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
  sorry

/-- The conclusion of `no_net_gain_le_two` for the Paley data of order 20, by application. -/
theorem paley20_applies :
    ¬ ∃ x : Fin (2 + 1) → Fin 20 → ℤ, (∀ j, IsSignVec (x j)) ∧
      (∀ j j', j ≠ j' → x j ⬝ᵥ x j' = 0) ∧ ∀ i j, A20 i ⬝ᵥ x j = 0 := by
  obtain ⟨hF, hR, hb, hk, hcard, hn, hA', hd, hdd, hAd, hmax, hker, hε, hp, hc₁, hc₂⟩ :=
    paley20_instance
  exact no_net_gain_le_two (F := ZMod 19) hF (ι := Fin 20) 1 18 2 R20 hR 1 hb A20 d20 ε20 p20 hk
    hcard hn hA' hd hdd hAd hmax hker hε hp hc₁ hc₂

end PartialHad
