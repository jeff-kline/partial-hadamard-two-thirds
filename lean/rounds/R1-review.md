# Round 1 review (orchestrator, 14 December 2026)

Checked from the files at e60c398, not from the lane's report: definitions match the brief; every pinned statement is present; no `axiom` or `native_decide`; `sorry` only in proof bodies (and in the injectivity proof of `run20`); CI runs 49440088742 and 49440445745 succeeded.

Statements checked against the paper and the brief:

- `IsMaximal`, `tensor_isMaximal` (with `[Nonempty k]`), `replace_isMaximal`, `E_*`, `certU` (the nonzero entries match the certificate), `parity_mod4`, `sum_quadraticChar_mul_sub`, `WeilBound`, `weilBound_le_two`, `paley_run`: accepted.
- `criterion_isMaximal`: accepted. The `s_j = 0` note is right (then `T_j a_j = 0` forces `a_j = 0`).
- `no_net_gain`: accepted after checking the degenerate cases: `k = 0` reduces to maximality; `M = 0` makes `hc₁` false; a negative `B` makes `hweil` false at `s = 1` when `k ≥ 1`; for `s < k` the bound `hB` at `k` implies the bound at `s` when `B ≥ 0`.
- `no_net_gain_le_two`: accepted; `B = 3` from `weilBound_le_two` and monotonicity in `B`; `9 < |F| - 2` at `k = 2`.

Changes required in round 2:

1. `criterion_instance` proves `IsMaximal` directly, which does not show that the hypotheses of `criterion_isMaximal` can be met. Replace it by `criterion_instance_hyps`, a conjunction of every hypothesis of `criterion_isMaximal` for the instance data (with `T_j = !![3]`, `μ_j = 9`), and `criterion_instance`, proved only by applying `criterion_isMaximal` to those data and hypotheses.
2. `paley20_instance`: add `ringChar (ZMod 19) ≠ 2`, the disjointness, `ε = 1`, and the two count inequalities, so that it lists every hypothesis of `no_net_gain_le_two`. Add `paley20_applies`, the conclusion of `no_net_gain_le_two` for these data, proved only by applying `no_net_gain_le_two`.
3. Prove the injectivity in `run20`.
