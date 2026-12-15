# Round 1 report (statements only)

Lane: Claude Sonnet 5.5 (Lean prover lane). Tokens: not measurable from inside the lane; roughly 60-80k.

## Commits and runs
- 1 statements commit on `lean` (workflow, lakefile, manifest, toolchain, ALLOW_SORRY, all `lean/PartialHad*` files).
- Run 49440088742: success, build job 2m0s. Mathlib import + 9 files built in about 1m55s. Only warnings: `declaration uses sorry` and a Mathlib module-system notice for `import Mathlib`.
- The report commit touches `lean/`, so it triggers one more run (see end of this file if appended).

## Remaining sorries (all proofs; no axioms, no native_decide)
tensor_isMaximal, criterion_isMaximal, criterion_instance, replace_isMaximal, E_orth, E_cert,
certU_signed_ne_zero, E_isMaximal, parity_mod4, sum_quadraticChar_mul_sub, weilBound_le_two,
paley_run, no_net_gain, no_net_gain_le_two, paley20_instance, plus the injectivity field of `run20`.

## Statement adjustments / additions
- tensor_isMaximal: added `[Nonempty k]` (empty `k` gives no columns, statement false).
- replace_isMaximal: `[Nonempty k]` as in brief; `[Nonempty r]` is implied by `hE` (empty `r` makes `IsMaximal E` false).
- criterion_isMaximal: `ht : 0 < t` as in brief; `h = 0` is excluded by `s^2 < 4 h mu`; `s_j = 0` checked true.
- Seed: added `cert`, `certU`, `E_cert`, `certU_signed_ne_zero` as separate statements.
- no_net_gain: `b` is a variable with `hb : b = (badSet R).ncard`; `pairCount k = 1 + k + k(k-1)/2`; `B : ℤ` is a variable; `[Nonempty (Fin r)]`. Casts: `hker` uses entries cast to ℚ.
- no_net_gain_le_two: threshold `12 ≤ |F|` checked: k=2 needs `(4-1)*3 = 9 < |F| - 2`, i.e. `|F| >= 12`. Unchanged.
- paley20_instance: stated as a conjunction of the hypotheses of `no_net_gain_le_two` for concrete data (`paley20`, `run20`, `keep20`); rows 1, 2 deleted (p = 0, 1, epsilon = 1). Needs local instance `Fact (Nat.Prime 19)`.

## Numerical mirrors (venv)
- E * E^T = 32 I: true. cert * E = 16 u with u as in the brief (14 nonzero entries, abs values match); 0 is NOT a signed sum of u (range of sums -1702..1702).
- A2 instance: P P^T = 4, v0.v1 = 0, S commutes with vv^T, S v_j = 6 v_j, 16 < 36: all hold.
- Paley order 20 (p = 19): H H^T = 20 I, |det| = 20^10.
