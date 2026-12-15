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
column `p + 1` and `χ (q - p)` in column `q + 1` for `q ≠ p`. -/
def paley20 : Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun a c =>
    if a.val = 0 then 1
    else if c.val = 0 then -1
    else if a.val = c.val then 1
    else quadraticChar (ZMod 19) ((c.val - 1 : ℕ) - (a.val - 1 : ℕ))

/-- The single run `q ↦ q + 1`. -/
def run20 : ZMod 19 ↪ Fin 20 :=
  ⟨fun q => ⟨q.val + 1, by have := ZMod.val_lt q; omega⟩, by
    intro a b h
    sorry⟩

/-- Retained rows: row `0` and rows `3, …, 19`. -/
def keep20 (i : Fin 18) : Fin 20 := ⟨if i.val = 0 then 0 else i.val + 2, by split_ifs <;> omega⟩

/-- The hypotheses of `no_net_gain_le_two` hold for the Paley matrix of order 20 with the rows
`1` and `2` deleted (`k = 2`, `M = 1`, `n = 20`, `b = 1`).  This instance is degenerate (the
array is square), and only shows that the hypotheses can be met. -/
theorem paley20_instance :
    Fintype.card (Fin 20) % 8 = 4 ∧
    (∀ i : Fin 18, IsSignVec (paley20 (keep20 i))) ∧
    (∀ i : Fin 2, IsSignVec (paley20 ⟨i.val + 1, by omega⟩)) ∧
    (∀ i i' : Fin 2, paley20 ⟨i.val + 1, by omega⟩ ⬝ᵥ paley20 ⟨i'.val + 1, by omega⟩ =
      if i = i' then (20 : ℤ) else 0) ∧
    (∀ (i : Fin 18) (i' : Fin 2),
      paley20 (keep20 i) ⬝ᵥ paley20 ⟨i'.val + 1, by omega⟩ = 0) ∧
    (∀ x : Fin 20 → ℤ, IsSignVec x → (∀ i : Fin 18, paley20 (keep20 i) ⬝ᵥ x = 0) →
      (∀ i : Fin 2, paley20 ⟨i.val + 1, by omega⟩ ⬝ᵥ x = 0) → False) ∧
    (∀ z : Fin 20 → ℚ, (∀ i : Fin 18, (fun c => (paley20 (keep20 i) c : ℚ)) ⬝ᵥ z = 0) →
      (∀ i : Fin 2, (fun c => (paley20 ⟨i.val + 1, by omega⟩ c : ℚ)) ⬝ᵥ z = 0) →
      ∀ q q' : ZMod 19, z (run20 q) = z (run20 q')) ∧
    (∀ i : Fin 2, ∀ q : ZMod 19, q ≠ (i.val : ZMod 19) →
      paley20 ⟨i.val + 1, by omega⟩ (run20 q) = 1 * quadraticChar (ZMod 19) (q - (i.val : ZMod 19))) ∧
    (Set.ncard (badSet (fun _ : Fin 1 => run20)) = 1) ∧
    12 ≤ Fintype.card (ZMod 19) := by
  sorry

end PartialHad
