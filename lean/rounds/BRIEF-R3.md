# Round 3 brief: criterion_isMaximal and no_net_gain by small lemmas

Same rules as BRIEF.md. Do not change pinned statements. Write each lemma below as its own declaration (proof `sorry` until done), push in batches, and prove them in order. Each lemma is small; prefer many short lemmas to one long proof. Caps: 8 CI runs this round; stall rule unchanged. Write `lean/rounds/R3-report.md` before handing back, and hand back only after the last run finishes.

Notation: `x ⊗ v` below means `fun p : Fin h × Fin t => x p.1 * v p.2`.

## Criterion.lean (for `criterion_isMaximal`; keep `hc₀`, `hc₁`)

C1 `exists_agree_disagree`: `0 < t`, `IsSignVec v₀`, `IsSignVec v₁`, `v₀ ⬝ᵥ v₁ = 0` ⊢ `(∃ b, v₀ b = v₁ b) ∧ (∃ b, v₀ b = -v₁ b)`. (If all agree, `v₀ ⬝ᵥ v₁ = t`; if all disagree, `= -t`.)

C2 `coeff_cases`: `0 < t`, `α₀ α₁ σ σ' : ℤ`, `σ = 1 ∨ σ = -1`, `σ' = 1 ∨ σ' = -1`, `α₀ + α₁ = t * σ`, `α₀ - α₁ = t * σ'` ⊢ `(α₁ = 0 ∧ (α₀ = t ∨ α₀ = -t)) ∨ (α₀ = 0 ∧ (α₁ = t ∨ α₁ = -t))`. (`omega`/`nlinarith` after cases.)

C3 `kron_vec_apply`: `(Matrix.kronecker 1 (Matrix.vecMulVec v v) *ᵥ x) (i, b) = v b * (v ⬝ᵥ fun b' => x (i, b'))`.

C4 `array_mulVec`: for `w = Sum.elim x (Sum.elim y₀ y₁)`, `(array S v₀ v₁ P₀ P₁ *ᵥ w) = S *ᵥ x + (P₀ *ᵥ y₀) ⊗ v₀ + (P₁ *ᵥ y₁) ⊗ v₁`. (Split the sum over `⊕` with `Fintype.sum_sum_type`.)

C5 `proj_tensor`: with `K_j = Matrix.kronecker 1 (vecMulVec v_j v_j)`: `K_j *ᵥ (w ⊗ v_j) = (t : ℤ) • (w ⊗ v_j)` and `K_j *ᵥ (w ⊗ v_{1-j}) = 0` (from C3, `v_j ⬝ᵥ v_j = t` for a sign vector, `v₀ ⬝ᵥ v₁ = 0`).

C6 `core_in_V`: hypotheses of the criterion, `S *ᵥ x = -((P₀ *ᵥ y₀) ⊗ v₀ + (P₁ *ᵥ y₁) ⊗ v₁)` ⊢ `∀ p, (t : ℤ) * x p = α₀ p.1 * v₀ p.2 + α₁ p.1 * v₁ p.2` where `α_j i = v_j ⬝ᵥ fun b => x (i, b)`. Route: `E = K₀ + K₁`; by C5, `E *ᵥ (S *ᵥ x) = t • (S *ᵥ x)`; by `hc₀`, `hc₁`, `S *ᵥ (E *ᵥ x - t • x) = 0`; `Matrix.eq_zero_of_mulVec_eq_zero hS` gives `E *ᵥ x = t • x`; then C3.

C7 `coeffs_sign`: from C6, C1, C2 and `IsSignVec x`: there are `a₀ a₁ : Fin h → ℤ` with `x = a₀ ⊗ v₀ + a₁ ⊗ v₁` and, for each `i`, `(a₁ i = 0 ∧ (a₀ i = 1 ∨ a₀ i = -1)) ∨ (a₀ i = 0 ∧ (a₁ i = 1 ∨ a₁ i = -1))`. (`a_j i = α_j i / t`; at an agreeing `b`, `t x(i,b) = (α₀+α₁) v₀ b`; at a disagreeing `b'`, `t x(i,b') = (α₀-α₁) v₀ b'`.)

C8 `T_eq`: from C7, `hT₀`, `hT₁`, C4 and `array *ᵥ w = 0`: `2 • (T_j *ᵥ a_j) = -(P_j *ᵥ y_j)` for `j = 0, 1`. Route: `S *ᵥ x = (2 • T₀ *ᵥ a₀) ⊗ v₀ + (2 • T₁ *ᵥ a₁) ⊗ v₁` (linearity, `Matrix.mulVec_add`); so `((2 T₀ a₀ + P₀ y₀) ⊗ v₀) + ((2 T₁ a₁ + P₁ y₁) ⊗ v₁) = 0`; take `∑_b v_j b * (·) (i, b)` and divide by `t > 0`.

C9 `rows_congr_mod4`: `IsSignMat P`, `P * Pᵀ = s • 1`, `4 ∣ s`, `IsSignVec y` ⊢ `∀ i i', (P *ᵥ y) i ≡ (P *ᵥ y) i' [ZMOD 4]`. Route: coordinatewise `(p - p') * y ≡ 1 - p * p' [ZMOD 4]` for signs (16 cases); sum: `(Py)_i - (Py)_{i'} ≡ s - (P Pᵀ) i i' = s ≡ 0` for `i ≠ i'`.

C10 `const_mod2_of_T`: `T * Tᵀ = μ • 1`, `Odd μ`, `∀ i i', (T *ᵥ a) i ≡ (T *ᵥ a) i' [ZMOD 2]` ⊢ `∀ i i', a i ≡ a i' [ZMOD 2]`. Route over `ZMod 2`: `T̄ = T.map (Int.cast)`; `T̄ * T̄ᵀ = 1`, so `T̄` is invertible (`Matrix.mul_eq_one_comm`, or `isUnit_det`); row sums `∑_k T̄ i k = ∑_k T̄ i k ^ 2 = (T̄ T̄ᵀ) i i = 1` (`x^2 = x` in `ZMod 2`), so `T̄ *ᵥ 1 = 1`; with `T̄ *ᵥ ā = c • 1 = T̄ *ᵥ (c • 1)`, injectivity gives `ā = c • 1`. (`h = 0` is vacuous.)

C11 `TtT`: `T * Tᵀ = μ • 1`, `μ ≠ 0` ⊢ `Tᵀ * T = μ • 1` (cast to `ℚ`, `Matrix.mul_eq_one_comm` on `(μ⁻¹ • T) * Tᵀ = 1`, cast back).

C12 `norm_T_sign`: C11 and `IsSignVec a` ⊢ `(T *ᵥ a) ⬝ᵥ (T *ᵥ a) = μ * h` (`dotProduct_mulVec`, `vecMul_mulVec`, `a ⬝ᵥ a = h`).

C13 `bessel`: `P * Pᵀ = s • 1`, `IsSignVec y` (length `s`) ⊢ `(P *ᵥ y) ⬝ᵥ (P *ᵥ y) ≤ s ^ 2`. Route: `z = P y`; `z ⬝ᵥ z = y ⬝ᵥ (Pᵀ z)`; `(Pᵀ z) ⬝ᵥ (Pᵀ z) = z ⬝ᵥ (P Pᵀ z) = s (z ⬝ᵥ z)`; Cauchy–Schwarz `Finset.sum_mul_sq_le_sq_mul_sq`: `(z ⬝ᵥ z)^2 ≤ (y ⬝ᵥ y) * s * (z ⬝ᵥ z) = s^2 (z ⬝ᵥ z)`; divide when `z ⬝ᵥ z > 0`.

Assembly of `criterion_isMaximal`: take `w` sign with `array *ᵥ w = 0`, split `w = Sum.elim x (Sum.elim y₀ y₁)`, get C6 → C7 → C8. `b_j = T_j a_j` has all entries congruent mod 2 (C9 and `P_j y_j = -2 b_j`: `2(b i - b i') ≡ 0 [ZMOD 4]`). C10: `a_j` constant mod 2. If `a₀ 0` is odd then all `a₀ i = ±1` (C7); otherwise all `a₀ i = 0`, so all `a₁ i = ±1`. For that `j`: `4 μ_j h = (2 T_j a_j) ⬝ᵥ (2 T_j a_j) = (P_j y_j) ⬝ᵥ (P_j y_j) ≤ s_j^2` (C12, C8, C13), contradicting `hb_j`. (`h ≥ 1` follows from `hb_j`.)

## Repair.lean (for `no_net_gain`)

N1 `parity_mod4'`: `parity_mod4` for any `Fintype ι` (`(4 : ℤ) ∣ a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + Fintype.card ι`).

N2 `dominant_zero`: `f : Fin m → ι → ℤ` sign vectors with `f i ⬝ᵥ f j = if i = j then n else 0` (`n = card ι`), `Y : Finset ι`, `m * Y.card < n`, `w : Fin m → ℚ` with `∀ c ∉ Y, ∑ i, w i * f i c = 0` ⊢ `w = 0`. Route: pick `i₀` maximizing `|w i|`; pair with `f i₀` over `c ∉ Y`: `0 = ∑_i w_i ∑_{c ∉ Y} f_i c f_{i₀} c`; the `i₀` term is `w_{i₀} (n - |Y|)`, every other term has `|∑_{c ∉ Y} f_i f_{i₀}| = |∑_{c ∈ Y} f_i f_{i₀}| ≤ |Y|`; so `|w_{i₀}| (n - |Y|) ≤ (m - 1) |Y| |w_{i₀}|`, forcing `w_{i₀} = 0`.

N3 `decomp`: `c i = (x ⬝ᵥ d i : ℚ) / n`, `z = x - ∑ i, c i • d i` (in `ι → ℚ`) is orthogonal to every `A' i` and `d i` (by `hAd`, `hdd`).

N4 `four_dvd`: `4 ∣ x ⬝ᵥ d i` (N1 with `e = A' i₀`, `hAd`, the hypothesis on `x`, `hn`).

N5 `same_parity`: with `m₀ = n / 4` (odd, from `hn`) and `j i = x ⬝ᵥ d i / 4`, the integer vector `Z = m₀ • x - ∑ i, j i • d i` satisfies `(m₀ : ℚ) • z = Z` (cast) and `∀ c c', Z c ≡ Z c' [ZMOD 2]` (entries of `x`, `d i` are odd).

N6 `run_dichotomy`: for a run `m`: with `ζ` the constant value of `z` on it (from `hker` and N3), `ζ = 0 ∨ ((ζ = 1 ∨ ζ = -1) ∧ ∀ q, (∀ i, q ≠ p i m) → ∑ i, c i * d i (R m q) = 0)`. Route: positions `Pm = Finset.univ.image (fun i => p i m)`, `s = Pm.card ≤ k`, an embedding `a : Fin s ↪ F` from `Pm.equivFin.symm`; coefficients `u l = ∑ i in univ.filter (p · m = a l), c i * ε i m`; for `q ∉ Pm`, `x (R m q) = ζ + ∑ l, u l * χ (q - a l)` (by `hp` and regrouping, `Finset.sum_fiberwise`); `x (R m q) ^ 2 = 1`; apply `paley_run` with `hweil s` and `hB` (monotonicity: `pairCount s ≤ pairCount k`, `B ≥ 0` from `hweil 1` when `k ≥ 1`; treat `k = 0` separately: then `s = 0`); in the second case `∑ i, c i * d i (R m q) = ∑ l, u l * χ(q - a l) = 0`.

N7 `zeta_all_same`: by N5 and `m₀` odd, either every run value is `0` or every run value is `±1`. (Run values lie in `{0, ±1}` by N6; `m₀ ζ ≡ ζ [ZMOD 2]`.)

N8 `case_pm_one`: if every run value is `±1`, then `x` is a sign vector orthogonal to every row: by N6, `∑ i, c i • d i` vanishes off `Y = bad ∪ ⋃_m R m '' Pm` with `Y.card ≤ b + k * M`; N2 with `f = d`, `m = k`, `hc₂` gives `c = 0`; so `x ⬝ᵥ d i = 0`, contradicting `hmax`.

N9 `case_zero`: if every run value is `0`, then `x c = ∑ i, c i * d i c` for every good column `c`.

Assembly of `no_net_gain`: given `x : Fin (k+1) → ι → ℤ`, each `x j` falls under N9 (N8 is impossible): `x j c = ∑ i, C j i * d i c` on good columns. The matrix `C : Fin (k+1) → Fin k → ℚ` has a nonzero `w : Fin (k+1) → ℚ` with `∑ j, w j * C j i = 0` for all `i` (more rows than columns: `Matrix.exists_vecMul_eq_zero_iff` or a finrank argument). Then `∑ j, w j * x j c = 0` on good columns; N2 with `f = x`, `m = k + 1`, `Y = bad` (as a `Finset`, card `b`), `hc₁` gives `w = 0`: contradiction.

`no_net_gain_le_two`: apply `no_net_gain` with `B = 3`, using `weilBound_le_two` and monotonicity of `WeilBound` in `B`; check `(pairCount k - 1) * 3 < card F - k` for `k ≤ 2`, `card F ≥ 12`.

`paley20_instance`: as planned in the round-2 report (kernel `decide` for entry facts; `paley20_inj` via `∑ r, H r c₀ * H r c = if c₀ = c then 20 else 0`). If `quadraticChar (ZMod 19)` does not evaluate in the kernel, prove a table lemma `quadraticChar (ZMod 19) a = chi19 a` with `chi19` given by the list of squares mod 19, via `quadraticChar_apply` / `quadraticCharFun` and `decide` over the 19 elements.
