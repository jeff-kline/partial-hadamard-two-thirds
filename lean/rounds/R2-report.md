# Round 2 report (written by the orchestrator from the lane's hand-back)

Commits: 24bc64c (batch 1), 7633e83 (batch 1 fixes; paley20 character argument cast to ZMod 19; instance docstrings), 91d1060 (batch 2).

CI runs (3 of 6):
- 49441859880: failed (kronecker_apply rewrite in Tensor; simp unfolding quadraticChar in Paley; rfl on True in Seed).
- 49442235222: success, build 2m47s.
- 49442761586: failed. Errors: Criterion.lean:90:90 unsolved goals; Criterion.lean:94:18 failed to synthesize; Paley.lean:198:8 rewrite pattern not found; Paley.lean:269:6 and 288:4 unsolved goals.

Proved and checked by 49442235222 (axioms: propext, Classical.choice, Quot.sound): tensor_isMaximal, replace_isMaximal (+ replaced_inl, replaced_inr), E_orth, E_cert (decide +kernel), certU_signed_ne_zero (goZero_sound, goZero_certU), E_isMaximal, parity_mod4, sum_quadraticChar_mul_sub, weilBound_le_two.

Written, failing in 49442761586: paley_run (helpers offA, indep, dlt, dlt_mem, dlt_eq_empty, dlt_eq_single, vv, psi, psi_mul), criterion_instance_hyps, criterion_instance (by application).

Still sorry: criterion_isMaximal, no_net_gain, no_net_gain_le_two, paley20_instance; paley20_applies is by application of no_net_gain_le_two.

R1-review changes: all three done. Fidelity addenda: (1) cast fix done, entry checks by decide not yet added; (2) hc₀, hc₁ kept; (3) docstrings done. No pinned statement changed.

Tokens: lane estimate 250–300k for round 2.
