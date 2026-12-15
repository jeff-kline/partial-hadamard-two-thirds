# Round 3 report (Lean lane, Claude Sonnet 5.5)

Result: no `sorry` remains in `lean/PartialHad/*.lean`. The last green run (49447329651) audits every pinned declaration at `propext, Classical.choice, Quot.sound` only. No pinned statement was changed. No `axiom`, no `native_decide`.

## Commits (branch `lean`)
- bf3f362 batch 1: five round-2 fixes, C1-C13 and the assembly of `criterion_isMaximal`, N1-N9 and the assembly of `no_net_gain`, `no_net_gain_le_two`, `paley20_instance`
- batch 2: fix `agree_sum` call, `const_mod2_of_T`, `hB_s`, `group_positions`, `zz_orth`
- batch 3, batch 4: `paley20_lower_sign` (Decidable instance not found, twice)
- batch 5: general lower-sign lemma dropped; green

## CI runs (5 of 8)
- 49445975944: failed. Criterion 182 (named-argument misuse of `agree_sum`), Criterion 311 (`simp` rewrote `c` via `hcdef`), Repair 161 (`simp` turned membership into `∅ = default` at `s = 0`), Repair 200 (`rw` motive on `Pm.equivFin`), Repair 300 (`field_simp` without the nonzero fact).
- 49446371607: failed. Only Theorems.lean 194: `Decidable (∀ a c : Fin 20, c < a → ...)` not synthesized.
- 49446681250 (1m55s): failed, same declaration with `c.val < a.val`.
- 49446997074 (1m54s): failed, same declaration with a disjunctive form (`¬ c.val < a.val ∨ ...`).
- 49447329651 (2m20s): success.
The three failures on `paley20_lower_sign` hit the stall rule; the lemma was removed.

## Proved this round (axioms: propext, Classical.choice, Quot.sound)
`criterion_isMaximal` via C1 `exists_agree_disagree`, C2 `coeff_cases`, C3 `kron_vec_apply`, C4 `array_mulVec`, `kron_tens`, C5 `proj_self`/`proj_other`, C6 `core_in_V`, C7 `coeffs_sign` (+ `agree_sum`, `disagree_sum`), `tens_zero`, C8 `T_eq`, C9 `rows_congr_mod4`, C10 `const_mod2_of_T` (over `ZMod 2`), C11 `TtT` (over `ℚ`), C12 `norm_T_sign`, C13 `bessel`, `final_contra`; `criterion_instance_hyps` and `criterion_instance` (round-2 errors fixed).
`no_net_gain` and `no_net_gain_le_two` via N1 `parity_mod4'`, N2 `dominant_zero`, `card_smallSets_le`, `weilBound_nonneg`, `hB_s`, `group_positions`, the bundle `RData` with N3 `cc`/`zz`/`dot_zz`/`zz_orth`, N4 `four_dvd`, N5 `same_parity`, N6 `run_dichotomy` (uses `paley_run`), N7-N9 inside `per_x`, `WeilBound.mono`, `pairCount_le_four`.
`paley_run` (round-2 errors fixed).
`paley20_instance` and `paley20_applies`: `chi19` table with `chi19_eq : quadraticChar (ZMod 19) a = chi19 a`, `paley20_eq : paley20 = paley20c`, entry facts by `decide +kernel`, kernel/invertibility via `paley20_kernel` (column orthogonality), `badSet_R20 = {0}`.

## Fidelity audit item
`paley20_entries` checks four entries with `c < a` by `decide +kernel` (values 1, -1, 1, -1 at (5,3), (2,1), (19,1), (10,4)). The general statement `∀ a c, c < a → entry = ±1` could not be stated for `decide` (instance not found, three attempts), so it is not in the file. Python check of the same matrix: H H^T = H^T H = 20 I, entries as listed.

## Audit lines of run 49447329651
All twenty `#print axioms` lines read `depends on axioms: [propext, Classical.choice, Quot.sound]` (tensor_isMaximal, criterion_isMaximal, criterion_instance, replace_isMaximal, E_orth, E_cert, certU_signed_ne_zero, E_isMaximal, parity_mod4, sum_quadraticChar_mul_sub, weilBound_le_two, paley_run, no_net_gain, no_net_gain_le_two, paley20_instance, paley20_applies, criterion_instance_hyps, goZero_sound, goZero_certU, replaced_inl).

## Remaining
No `sorry`. `lean/ALLOW_SORRY` is still present; deleting it is a release step. Warnings only: deprecated `push_neg`, `if_pos`, `if_neg`.

## Tokens
Roughly 250k tokens for the round (long blind-writing pass, then four small fix batches).
