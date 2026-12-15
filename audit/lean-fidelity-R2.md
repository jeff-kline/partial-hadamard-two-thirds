# Lean statement-fidelity re-audit of the completed formalization (14 December 2026)

Auditor: process-separated Claude Opus agent, cold, read-only. Audited commit c0ea942 of branch `lean` (no `sorry`; `ALLOW_SORRY` removed). CI run 49448149299 (success, build job 2m07s): all 20 names in `PartialHadAudit.lean` depend only on `propext`, `Classical.choice`, `Quot.sound`.

Verdict: PASS WITH CHANGES (documentation only; no errors, no fidelity problems).

Checks: pinned statements unchanged from 1a04a05 apart from the reviewed instance changes (whitespace-normalized comparison); definitions unchanged; `criterion_instance` and `paley20_applies` are proved only by applying `criterion_isMaximal` and `no_net_gain_le_two` to data whose hypotheses are proved in `criterion_instance_hyps` and `paley20_instance`; instance data match their docstrings; no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `opaque`, `set_option` or custom syntax.

| Finding | Label | Disposition |
|---|---|---|
| `no_net_gain` does not use `hF` (odd characteristic) or `hR` (disjoint runs) | gap (minor; hypotheses unneeded) | Kept; prose will not say the formal proof needs disjointness |
| Independence in Section 6 is proved by row dominance from the largest coefficient, not an operator-norm estimate | documentation | Paper's Lean paragraph describes the route |
| The parity step clears the odd factor $n/4$ instead of using rationals with odd denominator | documentation | Same |
| Weil's bound a hypothesis for general $k$; `hker`, `hp` abstract Young's block structure; `hc₀`, `hc₁` redundant but kept | documentation | Prose says so |
| Workflow comment mentions `ALLOW_SORRY`; placeholder grep only catches line-initial `axiom`; no independent kernel replay | documentation | Covered by `#print axioms`; noted |
