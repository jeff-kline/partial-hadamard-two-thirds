# Lean prose-versus-code check (14 December 2026)

Auditor: process-separated Claude Sonnet agent, cold, read-only, against the Lean source in `lean/` and CI run 49448149299. Scope: every sentence describing the formalization in `paper/main.tex` (paragraph "Formal verification", Section 9), `README.md` (Paper and verification), `VERIFICATION.md` (Lean formalization) and the `Makefile` `lean` target.

First pass (commit 258a250): PASS WITH CHANGES. Findings and dispositions:

| Finding | Label | Disposition |
|---|---|---|
| "Young's block relations as hypotheses" loose | documentation | Hypotheses of `criterion_isMaximal` listed in paper terms |
| "invertible matrix" imprecise over the integers (Lean: det ≠ 0) | documentation | "nonsingular integer matrix" |
| "one row group" loose | documentation | "the rows $W\otimes h$, for a chosen set of rows $h$, by $E\otimes h$" |
| Section 6 parenthetical omits hypotheses (maximality, $n\equiv4$ mod 8, Weil bound) | documentation (overstated) | Full hypothesis list in the paper |
| "for $k\le2$ it is unconditional" overstated (only the Weil hypothesis is discharged) | documentation (overstated) | Reworded in paper and README |
| Route sentence could be read as covering the Paley-run lemma | documentation | Names the final independence step |
| "residual", "column counts" not paper terms | documentation | Replaced by the run-constancy statement and the two inequalities |
| VERIFICATION "merged unchanged" (lakefile version changed) | documentation (misdescribed) | States the one change |

Recheck of the revised sentences: PASS WITH CHANGES. Three omissions (criterion hypotheses on $v_j$, $P_j$, $4\mid s_j$, $T_j$ integral; the size condition $(N-1)B<\lvert\F\rvert-k$; odd characteristic in the $k\le2$ case), all applied in the agent's suggested form. README and VERIFICATION sentences SUPPORTED.

Verdict: PASS (after the changes above; final text pending author approval).

Addendum (14 December 2026, later): the abstract (and its README mirror) gained the sentence "Lean 4 checks the abstract maximality criterion, the certificate for the $18\times32$ array and an abstract form of the deletion argument; the link to Young's arrays is proved on paper." It condenses the README paragraph checked above (SUPPORTED); the root agent checked it against `criterion_isMaximal`, `E_isMaximal` and `no_net_gain`. A cold check of this sentence is still due before the tag.

Cold check of the abstract sentence (14 December 2026, Claude Sonnet, read-only, commit e7fc256): PASS WITH CHANGES. Every clause SUPPORTED; finding: in context a reader could take the criterion as maximality of Young's arrays and the deletion argument as Theorem 3, and the sentence does not say that Weil's bound is assumed for general $k$ (documentation). The agent's replacement wording said Weil's bound is "proved on paper", which is wrong (the paper cites it). The root agent offered a corrected rewording; the author kept the approved sentence ("leave it alone, it's fine"). Section 9 and the README state the full scope.
