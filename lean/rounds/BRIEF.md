# Lean brief: partial Hadamard paper, version 1.1.0

Worktree: `/Users/klinellc/Documents/hm-ai/partial-hadamard-two-thirds-lean`, branch `lean` of the public repository `jeff-kline/partial-hadamard-two-thirds`. Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). A read-only Mathlib source tree for name lookups is at `/private/tmp/claude-501/s/302803125284/scratchpad/mathlib-src/mathlib4-fc4f59e577feb1a4956671bc04ac18aaaf8cd842/` (use `rg`). There is no local Lean; compile through GitHub Actions (`.github/workflows/lean.yml`, triggered by pushes to `lean` touching `lean/**`). `lean/ALLOW_SORRY` makes CI report placeholders instead of failing during development.

The paper is `paper/main.tex` in the same worktree (Sections 5, 6 and 7.1); the plan with the approved scope is `audit/lean-plan.md` on the main branch (`/Users/klinellc/Documents/hm-ai/partial-hadamard-two-thirds_release/audit/lean-plan.md`).

## Rules

- Python only through `~/.venvs/claude/bin/python`, never the system interpreter.
- Commit with the repository-local identity (already set: `2778446+jeff-kline@users.noreply.github.com`). End commit messages with `Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>`.
- Push only the `lean` branch (`git push origin lean`). Never push `main`, never tag, never change repository settings.
- No `axiom`, no `native_decide`, no `admit`. `sorry` only while `ALLOW_SORRY` exists.
- Batch work: write whole files, push once, wait for the run with `gh run watch <id> --exit-status` (as a tracked background job), read the whole log, fix every error in one push. At most 4 CI runs per round. If the same declaration fails 3 consecutive runs, stop and report it.
- Hand back only after the CI outcome is known. Report: commits, run IDs with duration and outcome, remaining `sorry`s, and any statement you had to change (with the reason).
- Check every Mathlib name against the source tree before using it.
- Put `import Mathlib` in `PartialHad/Basic.lean`; every other file imports `PartialHad.Basic` (or files that import it).

## Files

```
lean/PartialHad.lean          -- root: imports every file below
lean/PartialHad/Basic.lean    -- definitions (IsSignVec, IsSignMat, IsMaximal), helper lemmas
lean/PartialHad/Tensor.lean   -- A1
lean/PartialHad/Criterion.lean-- A2 and its instance
lean/PartialHad/Replace.lean  -- A3
lean/PartialHad/Seed.lean     -- A4
lean/PartialHad/Parity.lean   -- B1
lean/PartialHad/Paley.lean    -- B2, B3
lean/PartialHad/Repair.lean   -- B4 helpers and the assembly proof
lean/PartialHad/Theorems.lean -- final statements no_net_gain, no_net_gain_le_two, instances
lean/PartialHadAudit.lean     -- #print axioms for every pinned name (fully qualified)
```

## Definitions (Basic.lean), namespace `PartialHad`

```lean
def IsSignVec {ι : Type*} (x : ι → ℤ) : Prop := ∀ i, x i = 1 ∨ x i = -1
def IsSignMat {m n : Type*} (A : Matrix m n ℤ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1
/-- `A` is maximal: no sign vector is orthogonal to every row of `A`. -/
def IsMaximal {m n : Type*} [Fintype n] (A : Matrix m n ℤ) : Prop :=
  ∀ x : n → ℤ, IsSignVec x → A *ᵥ x ≠ 0
```

Useful Mathlib facts to look for: `Matrix.eq_zero_of_mulVec_eq_zero` (a matrix over a domain with nonzero determinant has trivial kernel), `Matrix.det_ne_zero_of_sum_row_lt_diag` (strict diagonal dominance), `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz over an ordered ring), `Matrix.kronecker`, `Matrix.vecMulVec`, `quadraticChar`, `quadraticChar_sum_zero`, `quadraticChar_sq_one`, `finrank_span_le_card`.

## Part A

### A1 `tensor_isMaximal` (Bulutoglu–Kaziska)

```lean
theorem tensor_isMaximal {m n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℤ) (H : Matrix k k ℤ) (hH : H.det ≠ 0) (hA : IsMaximal A) :
    IsMaximal (Matrix.kronecker H A)
```
(Stronger than the paper, which takes `H` Hadamard; `H` invertible is all that is used. If `k` is empty, `kronecker H A` has no columns... check: then the empty vector is a sign vector and `A *ᵥ x = 0`, so add `[Nonempty k]` if the statement is false at empty `k`; test this degenerate case first.)
Route: write `x (i, j) = X i j`. Then `(kronecker H A *ᵥ x) (a, b) = ∑ i, H a i * (A *ᵥ X i) b`. If this is zero for all `(a, b)`, then for each `b` the vector `i ↦ (A *ᵥ X i) b` lies in the kernel of `H`, hence is zero. So `A *ᵥ X i = 0` for any `i`, and `X i` is a sign vector, contradicting `hA`.

### A2 `criterion_isMaximal` (Section 5)

Data: `h t s₀ s₁ : ℕ`; core `S : Matrix (Fin h × Fin t) (Fin h × Fin t) ℤ`; `v₀ v₁ : Fin t → ℤ`; `P₀ : Matrix (Fin h) (Fin s₀) ℤ`, `P₁ : Matrix (Fin h) (Fin s₁) ℤ`; `T₀ T₁ : Matrix (Fin h) (Fin h) ℤ`; `μ₀ μ₁ : ℤ`. The array
```lean
def array (S) (v₀ v₁) (P₀ P₁) : Matrix (Fin h × Fin t) ((Fin h × Fin t) ⊕ (Fin s₀ ⊕ Fin s₁)) ℤ :=
  Matrix.of fun r c => match r, c with
  | r, Sum.inl q => S r q
  | (i, a), Sum.inr (Sum.inl c) => P₀ i c * v₀ a
  | (i, a), Sum.inr (Sum.inr c) => P₁ i c * v₁ a
```
Hypotheses (for `j = 0, 1`):
- `ht : 0 < t` (needed: at `t = 0` the array has no rows and the statement is false);
- `IsSignVec v₀`, `IsSignVec v₁`, `v₀ ⬝ᵥ v₁ = 0`;
- `IsSignMat P_j`, `P_j * P_jᵀ = (s_j : ℤ) • 1`, `4 ∣ s_j`;
- `S.det ≠ 0`;
- `S * Matrix.kronecker 1 (Matrix.vecMulVec v_j v_j) = Matrix.kronecker 1 (Matrix.vecMulVec v_j v_j) * S`;
- `∀ a : Fin h → ℤ, S *ᵥ (fun p => a p.1 * v_j p.2) = fun p => 2 * (T_j *ᵥ a) p.1 * v_j p.2`;
- `T_j * T_jᵀ = μ_j • 1`, `Odd μ_j`;
- `(s_j : ℤ)^2 < 4 * h * μ_j`.
Conclusion: `IsMaximal (array S v₀ v₁ P₀ P₁)`.

Route (integer form). Let `(x, y₀, y₁)` be a sign vector with `array *ᵥ (x,y₀,y₁) = 0`, i.e. `S *ᵥ x + ∑_j (P_j y_j) ⊗ v_j = 0`.
1. Let `E = ∑_j kronecker 1 (vecMulVec v_j v_j)`. Then `E` maps `(P_j y_j) ⊗ v_j` to `t • (P_j y_j) ⊗ v_j` (since `v_j ⬝ᵥ v_j = t`, `v₀ ⬝ᵥ v₁ = 0`), so `E (S x) = t • S x`. Commuting gives `S (E x - t • x) = 0`, hence `E x = t • x` by `det S ≠ 0`.
2. Put `α_j i = v_j ⬝ᵥ x_i` (`x_i b = x (i, b)`). Step 1 says `t * x (i, b) = α₀ i * v₀ b + α₁ i * v₁ b`. Orthogonal sign vectors of positive length agree at some `b` and disagree at some `b'`. Hence `α₀ i + α₁ i = ± t` and `α₀ i - α₁ i = ± t`, so `(α₀ i, α₁ i) ∈ {(±t, 0), (0, ±t)}`. Put `a_j i = α_j i / t ∈ {0, 1, -1}`: exactly one of `a₀ i, a₁ i` is nonzero, and `x = ∑_j a_j ⊗ v_j`.
3. Applying the `T_j` hypothesis: `S x = ∑_j 2 (T_j a_j) ⊗ v_j`. Comparing with `-(P_j y_j) ⊗ v_j` (take the inner product with `e_i ⊗ v_j` and divide by `t > 0`): `2 * T_j *ᵥ a_j = - P_j *ᵥ y_j`.
4. Parity of `b_j := T_j *ᵥ a_j`: for signs, `(p - p') * y ≡ 1 - p * p' (mod 4)`, so for rows `i ≠ i'` of `P_j`, `(P_j y)_i - (P_j y)_{i'} ≡ s_j - ⟨P_j i, P_j i'⟩ = s_j ≡ 0 (mod 4)`. Hence all `b_j i` are congruent mod 2.
5. `T_j` mod 2: each row has `∑_k T(i,k)^2 = μ_j` odd, so each row sum is odd (`n ≡ n^2 mod 2`). `det(T_j)^2 = det(T_j T_jᵀ) = μ_j^h` is odd, so `T_j` is invertible over `ZMod 2`. Over `ZMod 2`: `T̄ ā = c • 1` and `T̄ 1 = 1` give `ā = c • 1`. So `a_j` is constant mod 2.
6. By step 2 some `j` has `a_j i ≠ 0` for every `i` (if `a₀` is even everywhere, `a₁` is odd everywhere). For that `j`, `a_j` is a sign vector of length `h`.
7. Bessel: `T_jᵀ T_j = μ_j • 1` (square matrices; over `ℚ` from `T T ᵀ = μ • 1`, `μ ≠ 0`), so `‖T_j a_j‖² = μ_j * h`. With `z = P_j y_j`: `‖Pᵀ z‖² = s_j ‖z‖²` and `‖z‖² = y ⬝ᵥ (Pᵀ z)`, so by Cauchy–Schwarz `‖z‖⁴ = (y ⬝ᵥ Pᵀz)² ≤ ‖y‖² ‖Pᵀ z‖² = s_j · s_j ‖z‖²` (as `‖y‖² = s_j`), i.e. `‖z‖² ≤ s_j²`. And `‖z‖² = 4 ‖T_j a_j‖² = 4 μ_j h`. Contradiction with `s_j² < 4 h μ_j`.

Instance `criterion_instance`: `h = 1`, `t = 2`, `v₀ = ![1, 1]`, `v₁ = ![1, -1]`, `S = 6 • 1`, `T_j = !![3]`, `μ_j = 9`, `s_j = 4`, `P_j = !![1, 1, 1, 1]`. All hypotheses by `decide`/`simp`/`norm_num`. (This core is not a sign matrix; say so in a docstring.)

### A3 `replace_isMaximal` (Section 7.1)

```lean
theorem replace_isMaximal {r e k : Type*} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k] [Nonempty k]
    (W : Matrix r r ℤ) (hW : W.det ≠ 0) (E : Matrix e r ℤ) (hE : IsMaximal E)
    (H : Matrix k k ℤ) (hH : H.det ≠ 0) (C : Finset k) :
    IsMaximal (replaced W E H C)
```
where `replaced W E H C : Matrix ((r × {h // h ∉ C}) ⊕ (e × {h // h ∈ C})) (r × k) ℤ` has row `(i, h)` equal to `W i ⊗ H h` on the left part and `E j ⊗ H h` on the right part (entry at column `(c₁, c₂)` is `W i c₁ * H h c₂`, resp. `E j c₁ * H h c₂`).
Route: with `Z c₁ c₂ = x (c₁, c₂)`, the row conditions say `(W Z Hᵀ) i h = 0` for `h ∉ C` and `(E Z Hᵀ) j h = 0` for `h ∈ C`. The first gives `(Z Hᵀ) · h = 0` for `h ∉ C` (det `W ≠ 0`), so `E Z Hᵀ = 0` everywhere, so `E Z = 0` (det `H ≠ 0`, apply to transposes). Any column `c₂` of `Z` is a sign vector killed by `E`: contradiction.

### A4 `E_orth`, `E_isMaximal` (Section 7.1)

`E : Matrix (Fin 18) (Fin 32) ℤ`, `E i j = if Nat.testBit (mask i) j then -1 else 1`, masks in this order:
`0, 65535, 1846784684, 1038104290, 1390773965, 458462550, 484214974, 1658460883, 230085209, 66740716, 1370200874, 191707701, 2064434160, 648980246, 913392443, 506194115, 2017210703, 1806748711`.
- `E_orth : E * Eᵀ = (32 : ℤ) • 1` by `decide` (or `decide +kernel`).
- `E_isMaximal : IsMaximal E`. Certificate: `c = ![-79, -370, 102, -644, -738, -587, 53, 567, 159, 126, 746, 108, 322, -39, -213, 582, 135, -230]`; `vecMul c E = 16 • u` for an explicit `u : Fin 32 → ℤ` (compute it in the venv and write it literally; 14 nonzero entries with absolute values 180, 56, 15, 326, 182, 27, 47, 207, 325, 14, 1, 166, 43, 113). If `E *ᵥ x = 0` then `16 * (u ⬝ᵥ x) = c ⬝ᵥ (E *ᵥ x) = 0`. Show `u ⬝ᵥ x ≠ 0` for every sign `x`: prove a general lemma that every signed sum `∑ ε_j u_j` lies in a set `signedSums (List.ofFn u)` computed recursively (`signedSums [] = {0}`, `signedSums (a :: l) = image (· + a) ∪ image (· - a)`), and check `0 ∉ signedSums …` by `decide`. If a `Finset ℤ` is too slow in the kernel, encode the set as a `Nat` bitmask with offset 1702 (`shiftLeft`/`shiftRight`/`lor` are fast in the kernel) and prove the soundness lemma for the bitmask. Keep the computation under a minute of CI.

## Part B

### B1 `parity_mod4` (Section 6)

```lean
theorem parity_mod4 {n : ℕ} (a b e : Fin n → ℤ) (ha : IsSignVec a) (hb : IsSignVec b) (he : IsSignVec e) :
    (4 : ℤ) ∣ a ⬝ᵥ b - a ⬝ᵥ e - b ⬝ᵥ e + n
```
Route: coordinatewise `a b - a e - b e + 1 = (a - e)(b - e)` and `a - e, b - e ∈ {0, ±2}`.

### B2 `sum_quadraticChar_mul_sub`

For a finite field `F` with `ringChar F ≠ 2` and `a ≠ b`: `∑ z, quadraticChar F ((z - a) * (z - b)) = -1`. (Check Mathlib first: there may be a lemma for sums of `χ` of quadratic polynomials.) Route: substitute `z = a + w`, factor `w²`, reduce to `∑_{v ≠ 0} χ(1 + d v) = -1` for `d ≠ 0`, i.e. `∑_y χ(y) - χ(1) = -1` using `quadraticChar_sum_zero`.

### B3 `WeilBound`, `weilBound_le_two`, `paley_run`

Write `χ = quadraticChar F` (values in `ℤ`), `A = Set.range a` for `a : Fin s ↪ F`, `g S z = ∏ i ∈ S, χ (z - a i)` for `S : Finset (Fin s)` with `S.card ≤ 2`, and `𝒮 = {S | S.card ≤ 2}`.
```lean
def WeilBound (a : Fin s ↪ F) (B : ℤ) : Prop :=
  ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → |∑ z ∈ (Finset.univ \ Finset.image a univ), g S z * g S' z| ≤ B
```
- `weilBound_le_two : s ≤ 2 → WeilBound a (s + 1)`, from B2 and `∑ z, χ (z - a) = 0` (off `A`, products reduce to `χ` of a linear or quadratic polynomial with distinct roots; removing the `s` points of `A` changes a full sum by at most `s`).
- `paley_run`: if `WeilBound a B`, `(𝒮.card - 1) * B < Fintype.card F - s`, and `c : ℚ`, `u : Fin s → ℚ` satisfy `(c + ∑ i, u i * χ (z - a i))^2 = 1` for all `z ∉ A`, then `c = 0 ∨ ((c = 1 ∨ c = -1) ∧ ∀ i, u i = 0)`.
Route: off `A`, `χ (z - a i)^2 = 1`, so `F² - 1 = (c² + ∑ u_i² - 1) g ∅ + ∑_i 2 c u_i g {i} + ∑_{i<j} 2 u_i u_j g {i,j}` vanishes on `z ∉ A`. Independence of the `g S` on `z ∉ A`: if `∑_S w_S g S z = 0` for all `z ∉ A`, pick `S₀` with `|w_{S₀}|` maximal and pair with `g S₀`: `0 = w_{S₀} (card F - s) + ∑_{S ≠ S₀} w_S ⟨g S₀, g S⟩`, and `|∑_{S≠S₀} …| ≤ (𝒮.card - 1) B |w_{S₀}| < (card F - s) |w_{S₀}|` unless `w_{S₀} = 0`. So every coefficient is zero: `c u_i = 0`, `u_i u_j = 0` for `i ≠ j`, `c² + ∑ u_i² = 1`.

### B4–B5 `no_net_gain` (Section 6, abstract form)

Data: a finite field `F` with `ringChar F ≠ 2`; columns `ι` (`Fintype`, `DecidableEq`), `n = Fintype.card ι`; runs `R : Fin M → F ↪ ι` with pairwise disjoint ranges; `good = ⋃ m, range (R m)`, `bad = goodᶜ`, `b = bad.card`; retained rows `A' : Fin r → ι → ℤ` with `[Nonempty (Fin r)]` (i.e. `0 < r`); deleted rows `d : Fin k → ι → ℤ`; Paley data `ε : Fin k → Fin M → ℤ`, `p : Fin k → Fin M → F`.
Hypotheses:
- `n % 8 = 4`;
- every `A' i`, `d i` is a sign vector;
- `d i ⬝ᵥ d i' = if i = i' then n else 0`; `A' i ⬝ᵥ d i' = 0`;
- maximality of the full array: every sign `x` with `A' i ⬝ᵥ x = 0` for all `i` and `d i ⬝ᵥ x = 0` for all `i` leads to `False`;
- kernel constant on runs: every `z : ι → ℚ` orthogonal to all `A' i` and all `d i` (cast to `ℚ`) satisfies `z (R m q) = z (R m q')`;
- Paley runs: `ε i m = 1 ∨ ε i m = -1`, and `d i (R m q) = ε i m * χ (q - p i m)` for `q ≠ p i m`;
- character sums: `∀ s ≤ k, ∀ a : Fin s ↪ F, WeilBound a B`, and `(N k - 1) * B < Fintype.card F - k` with `N k = 1 + k + k * (k - 1) / 2`;
- counts: `(k + 1) * b < n` and `k * (b + k * M) < n`.
Conclusion: there are no `x : Fin (k + 1) → ι → ℤ` with every `x j` a sign vector, `x j ⬝ᵥ x j' = 0` for `j ≠ j'`, and `A' i ⬝ᵥ x j = 0` for all `i, j`.

`no_net_gain_le_two` (in `Theorems.lean`): the same with `k ≤ 2` and the character-sum hypotheses replaced by `12 ≤ Fintype.card F` (use `weilBound_le_two`, `B = 3`; check the arithmetic `3 * 3 < card F - 2`; adjust the threshold if needed and report).

Route for one `x = x j`:
1. `c i = (x ⬝ᵥ d i) / n ∈ ℚ`; `z = x - ∑ c i • d i` is orthogonal to all `A' i` and all `d i`, so it is constant on each run: value `ζ m`.
2. Parity: by B1 with `e = A' i₀`, `4 ∣ x ⬝ᵥ d i`. With `m₀ = n / 4` (odd), `m₀ • z = m₀ • x - ∑ (x ⬝ᵥ d i / 4) • d i` is an integer vector whose coordinates all have the same parity (all entries of `x`, `d i` are odd).
3. On run `m`, off the positions `p · m`: `x (R m q) = ζ m + ∑_{p} u_p χ (q - p)` with `u_p = ∑_{i : p i m = p} c i * ε i m` over the distinct positions (at most `k` of them). Apply `paley_run`: `ζ m = 0`, or `ζ m = ±1` and every `u_p = 0`.
4. By step 2, either `ζ m = 0` for all `m`, or `ζ m = ±1` for all `m` (`m₀` odd).
5. Case `ζ = ±1`: `∑ c i • d i` vanishes on good columns off the exceptional positions, a set missing at most `b + k M` columns. The restricted Gram matrix of the `d i` is within `b + k M` of `n • 1` entrywise; `k (b + k M) < n` makes it strictly diagonally dominant, so all `c i = 0`, so `x = z` is a sign vector orthogonal to every row: contradiction with maximality.
6. Case `ζ = 0`: `x = ∑ c i • d i` on good columns.
7. All `k + 1` vectors `x j` restricted to good columns lie in the span of the `k` restrictions of `d i`; their Gram matrix there is within `b` of `n • 1`, and `(k + 1) b < n` makes it strictly diagonally dominant, so they are linearly independent: contradiction with `finrank_span_le_card`.

Instance `paley20_instance`: `F = ZMod 19`, `ι = Fin 20`, one run `q ↦ q + 1`, the Paley Hadamard matrix of order 20 (row 0 all ones; row `p + 1` has `-1` in column 0, `1` in column `p + 1`, and `χ (q - p)` in column `q + 1`, `q ≠ p`), `k = 2` deleted rows `1` and `2`, the other 18 retained. Show every hypothesis of `no_net_gain_le_two` holds (`n = 20`, `b = 1`, `M = 1`). The kernel hypothesis holds because the matrix is invertible. Docstring: this instance is degenerate (the array is square), and only shows the hypotheses can be met.

## Round 1 (this round): statements only

1. Write all files with definitions and every pinned statement above; proofs `sorry`. Test each statement at degenerate values (empty types, `t = 0`, `k = 0`, `s = 0`) in your head or numerically and adjust hypotheses so no statement is false; report each adjustment.
2. Numerically mirror (venv): the A2 instance, the A4 certificate vector `u`, the Paley order-20 instance.
3. `PartialHadAudit.lean`: `#print axioms` for every pinned name, fully qualified.
4. Commit `lean/`, `.github/workflows/lean.yml`, push `lean`, wait for CI, read the log. The run should succeed with `sorry` warnings only.
5. Write `lean/rounds/R1-report.md` (commits, runs, statements and adjustments) and hand back. Do not start proofs this round.
