import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Row masks of the 18 by 32 seed array. -/
def mask : Fin 18 → ℕ :=
  ![0, 65535, 1846784684, 1038104290, 1390773965, 458462550, 484214974, 1658460883, 230085209,
    66740716, 1370200874, 191707701, 2064434160, 648980246, 913392443, 506194115, 2017210703,
    1806748711]

/-- The seed array: entry `-1` where the bit of the mask is set. -/
def E : Matrix (Fin 18) (Fin 32) ℤ :=
  Matrix.of fun i j => if Nat.testBit (mask i) j.val then -1 else 1

/-- Certificate coefficients. -/
def cert : Fin 18 → ℤ :=
  ![-79, -370, 102, -644, -738, -587, 53, 567, 159, 126, 746, 108, 322, -39, -213, 582, 135, -230]

/-- `cert ᵥ* E = 16 • certU`. -/
def certU : Fin 32 → ℤ :=
  ![0, 0, 180, 0, 0, 0, 56, 0, -15, 0, 326, -182, -27, 0, -47, 0, 0, -207, 0, -325, -14, 1, 166,
    0, 0, 0, 0, 0, 43, 0, -113, 0]

theorem E_orth : E * Eᵀ = (32 : ℤ) • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by
  refine Matrix.ext ?_
  decide +kernel

theorem E_cert : Matrix.vecMul cert E = (16 : ℤ) • certU := by
  funext j
  revert j
  decide +kernel

/-- `goZero n w acc = false` means: no choice of signs makes `acc + ∑_{j<n} ± w j` vanish
(zero weights are skipped). -/
def goZero : ℕ → (ℕ → ℤ) → ℤ → Bool
  | 0, _, acc => acc == 0
  | n + 1, w, acc =>
    if w 0 = 0 then goZero n (fun j => w (j + 1)) acc
    else goZero n (fun j => w (j + 1)) (acc + w 0) || goZero n (fun j => w (j + 1)) (acc - w 0)

theorem goZero_sound : ∀ (n : ℕ) (w : ℕ → ℤ) (acc : ℤ), goZero n w acc = false →
    ∀ x : ℕ → ℤ, (∀ j, x j = 1 ∨ x j = -1) → acc + ∑ j ∈ Finset.range n, w j * x j ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro w acc h x hx
    simp only [goZero, beq_eq_false_iff_ne] at h
    simpa using h
  | succ n ih =>
    intro w acc h x hx
    rw [Finset.sum_range_succ']
    unfold goZero at h
    by_cases h0 : w 0 = 0
    · rw [if_pos h0] at h
      have key : acc + ∑ j ∈ Finset.range n, w (j + 1) * x (j + 1) ≠ 0 :=
        ih (fun j => w (j + 1)) acc h (fun j => x (j + 1)) (fun j => hx _)
      rw [h0, zero_mul, add_zero]
      exact key
    · rw [if_neg h0] at h
      simp only [Bool.or_eq_false_iff] at h
      obtain ⟨h1, h2⟩ := h
      have k1 : acc + w 0 + ∑ j ∈ Finset.range n, w (j + 1) * x (j + 1) ≠ 0 :=
        ih (fun j => w (j + 1)) (acc + w 0) h1 (fun j => x (j + 1)) (fun j => hx _)
      have k2 : acc - w 0 + ∑ j ∈ Finset.range n, w (j + 1) * x (j + 1) ≠ 0 :=
        ih (fun j => w (j + 1)) (acc - w 0) h2 (fun j => x (j + 1)) (fun j => hx _)
      rcases hx 0 with hx0 | hx0 <;> rw [hx0] <;> intro hh
      · exact k1 (by linarith)
      · exact k2 (by linarith)

/-- The weight sequence of `certU`, padded by zeros. -/
def wU (j : ℕ) : ℤ := if h : j < 32 then certU ⟨j, h⟩ else 0

theorem goZero_certU : goZero 32 wU 0 = false := by
  decide +kernel

/-- No signed sum of the entries of `certU` vanishes. -/
theorem certU_signed_ne_zero (x : Fin 32 → ℤ) (hx : IsSignVec x) : certU ⬝ᵥ x ≠ 0 := by
  let x' : ℕ → ℤ := fun j => if h : j < 32 then x ⟨j, h⟩ else 1
  have hx' : ∀ j, x' j = 1 ∨ x' j = -1 := by
    intro j
    by_cases h : j < 32
    · simp only [x', dif_pos h]; exact hx _
    · simp only [x', dif_neg h]; left; rfl
  have key := goZero_sound 32 wU 0 goZero_certU x' hx'
  have hsum : certU ⬝ᵥ x = 0 + ∑ j ∈ Finset.range 32, wU j * x' j := by
    rw [zero_add, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [wU, x', i.isLt]
  rw [hsum]
  exact key

theorem E_isMaximal : IsMaximal E := by
  unfold IsMaximal
  intro x hx h
  have h1 : cert ⬝ᵥ (E *ᵥ x) = 0 := by rw [h]; simp
  rw [Matrix.dotProduct_mulVec, E_cert, smul_dotProduct] at h1
  have h2 : (16 : ℤ) * (certU ⬝ᵥ x) = 0 := by simpa using h1
  exact certU_signed_ne_zero x hx (by linarith)

end PartialHad
