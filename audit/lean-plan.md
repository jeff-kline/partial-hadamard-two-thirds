# Lean formalization plan (proposed 14 December 2026, not yet approved)

Target: version 1.1.0, Lean in `lean/`, developed on a `lean` branch. Budget route: frontier-written route and statements, one Sonnet prover lane, cold Opus fidelity audit, `audit/lean-prose-check.md` before the tag.

## Scope table

| ID | Statement | Paper | Difficulty | In/out |
|---|---|---|---|---|
| A1 | Tensoring lemma: if $A$ is maximal and $H$ is Hadamard, $H\otimes A$ is maximal (Bulutoglu–Kaziska) | Section 5 | low | in |
| A2 | Maximality criterion, abstract: $A=[S\mid P_0\otimes v_0\mid P_1\otimes v_1]$ with $\det S\ne0$, $S$ commuting with $I_h\otimes v_jv_j^{\mathsf T}$, $S(a\otimes v_j)=2(T_ja)\otimes v_j$, $T_jT_j^{\mathsf T}=\mu_jI$ with $\mu_j$ odd, $P_jP_j^{\mathsf T}=s_jI$, $4\mid s_j$, $4h\mu_j>s_j^2$ $\Rightarrow$ $A$ maximal | Section 5 | medium | in |
| A3 | Replacement lemma: in $W\otimes H$, replacing $W\otimes h$ by $E\otimes h$ for some rows $h$ keeps maximality when $E$ is maximal | Section 7.1 | low | in |
| A4 | The $18\times32$ array $E$ has orthogonal rows, and is maximal by a one-row certificate: $c^{\mathsf T}E/16$ with $c=(-79,-370,102,-644,-738,-587,53,567,159,126,746,108,322,-39,-213,582,135,-230)$ has 14 nonzero entries with absolute values summing to 1702 and no subset summing to 851, so no sign vector is orthogonal to it. Checked numerically 2026-12-14 (minimum signed sum 2). Lean route: kernel `decide` for the certificate entries, and a subset-sum reachability computation with a soundness lemma | Section 7.1 | low | in |
| B1 | Parity identity $\langle a,b\rangle\equiv\langle a,e\rangle+\langle b,e\rangle-n\pmod4$ for sign vectors | Section 6 | low | in |
| B2 | $\sum_z\chi((z-a)(z-b))=-1$ for $a\ne b$ in $\mathbb F_P$ | Section 6 (used for $k\le2$) | low | in |
| B3 | Paley-run lemma under a character-sum bound hypothesis `WeilBound P k B` and $N(B+k)<P-k$; `WeilBound P 2 1` proved from B2 | Section 6 | medium | in |
| B4 | Gram perturbation and dimension: vectors with Gram within $b$ entrywise of $nI$, $(k+1)b<n$, are independent | Section 6 | low–medium | in |
| B5 | Assembly: abstract array with retained rows, deleted rows meeting Paley runs on good columns, kernel constant on runs, maximal, $n\equiv4\bmod8$, $(k+1)\cdot b<n$, $k\cdot b'<n$ $\Rightarrow$ no $k+1$ new orthogonal sign rows; unconditional for $k\le2$, conditional on `WeilBound` in general | Section 6 | medium–high | in |
| — | Theorem 1, Koukoulopoulos, Kolpakov packets, Young's construction, the limit of Section 2, Weil's bound itself | Sections 2–4, 7–8 | — | out |

## Non-vacuity

- A2: instance with $h=1$, $t=2$, $v_0=(1,1)$, $v_1=(1,-1)$, $S=3Q_0+3Q_1$, $T_j=(3)$, $s_j=4$; consistent hypotheses, but $S$ is not a sign matrix. A small sign instance is a probe (the parameters force $h\ge24$ at $t=4$).
- B5 at $k\le2$: the Paley Hadamard matrix of order 20 ($P=19$, $n\equiv4\bmod8$), checked numerically 2026-12-14; it is a degenerate instance (square array), and the docs must say so.

## Numerical pre-checks (2026-12-14, `~/.venvs/claude`)

- B2 for $P\le31$; the $s\le2$ Gram matrix has diagonal $P-2$ and off-diagonal row sums at most 3, dominant for $P\ge7$.
- B1 on 2000 random triples.
- Paley order 20: orthogonal, and rows restricted to $\mathbb F_{19}$ are $\chi(q-p)$ off $q=p$.

## Stays on paper

That Young's arrays satisfy A2's hypotheses (his block algebra and Section 5's inequalities), and B5's hypotheses (block types, energy count, kernel structure), with $k$ up to $P^{1/4}/4$ through Weil's bound.

## Review of the plan (14 December 2026)

A reviewer supplied the A4 certificate and asked that prose say the *abstract criterion* is machine-checked, with the link to Young's arrays on paper. Priority order: B4–B5 first, A2 next; non-vacuity probes get a bounded effort.
