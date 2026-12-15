# Lean statement-fidelity audit, round 1 (14 December 2026)

Auditor: process-separated Claude Opus agent, cold; statements only (all proofs `sorry`), Lean worktree commit 1a04a05. Seed data rechecked numerically, including a meet-in-the-middle search over all 2^32 sign vectors.

Verdict: PASS WITH CHANGES. Every pinned statement judged true and faithful at the level of an abstract core.

| Finding | Label | Disposition |
|---|---|---|
| 1. `criterion_instance` and `paley20_instance` do not show that all hypotheses hold together | gap | Same as the round-1 review: hypothesis conjunctions plus applications proved only through the theorems (round 2) |
| 2. Criterion hypotheses match Section 5 ($4\mid s_j$, $\mu_j$ odd, $s_j^2<4h\mu_j$, $T_j$, $t>0$); the paper's arrays meet them on paper | — | No action |
| 3. The commuting hypotheses `hc₀`, `hc₁` are redundant given `hT_j` and $\det S\ne0$ | sharpening | Lane allowed to drop them (round 2) |
| 4. `no_net_gain` is faithful; its counts are exactly the dominance conditions behind the paper's $o(n)$ bounds; the paper's estimates and Weil ($B=\lfloor3\sqrt P\rfloor+k$) supply them. Optional lemma linking Section 5 to Section 6 in Lean | — / gap (optional) | No action; link lemma out of scope for 1.1.0 |
| 5. `weilBound_le_two` could state bound 1, giving $|F|\ge6$ | sharpening | Not taken; immaterial to the paper |
| 6. `no_net_gain_le_two` is correct; it is a Weil-free special case for $k\le2$, outside the paper's range, and does not give the $n^{1/12}$ bound | documentation | Prose will say so |
| 7. Orthogonality of the replaced array, $AA^{\mathsf T}=nI$ for the Section 5 arrays and the deficit counts are not formalized | documentation | Prose will not imply otherwise |
| 8. Possible truncated ℕ subtraction in `paley20` | possible error | Rewritten with casts to `ZMod 19` (round 2), entries checked by `decide` |

Suggested release wording: "Lean 4 checks the abstract maximality criterion of Section 5, under hypotheses that encode Young's block algebra; the tensoring and replacement steps; the maximality of the $18\times32$ array $E$; and an abstract form of the no-net-gain argument behind Theorem 3. That last part is unconditional for at most two deleted rows and, for general $k$, assumes Weil's character-sum bound as a hypothesis. That Young's arrays satisfy these hypotheses, and the estimates that allow $k$ up to $P^{1/4}/4$, are checked on paper." Do not say that Theorem 1 or Theorem 3 is formalized.
