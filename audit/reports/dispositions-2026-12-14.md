# Findings and dispositions, 14 December 2026

## Cold end-to-end proof audit of `paper/main.tex` (candidate 3218899)

Verdict: VERIFIED. No error, gap or missing hypothesis in Sections 2–7. Checked against Young v1 (local TeX: Lemma 2, equations (5) and (8), Sections 2–3), Kolpakov v2 (fetched: equation (2), Lemmas 4–5, the paragraph before Lemma 8) and Koukoulopoulos Theorem 1.3 (fetched); `code/seed_check.py` rerun and passed. The full diff against the working note found no content change in Sections 2–7 beyond a quantifier made explicit in Corollary 2 and the added Sylvester factor in the Diakin remark (checked correct). Taken as inputs: Young's Lemma 2 and block algebra, Kolpakov's and Koukoulopoulos's proofs, Verheiden, Diakin, Beder, Bulutoglu–Kaziska, Paley.

| # | Finding (all documentation) | Disposition |
| --- | --- | --- |
| 1 | "Hence $d\ge1$" silently uses $\nu_2(m)<k/2<\nu_2(32K)$ | Fixed: clause added in Section 2 |
| 2 | Abstract says two changes, Section 1 said three inputs | Section 1 now says two inputs change and the core grows as a result; README wording goes to the author with the abstract revision |
| 3 | The $n-8$ deduction from Verheiden needs the theorem for every set of at least $n-7$ rows | Fixed: deduction removed; Section 1 now states only the $n-7$ completion and Diakin's example |
| 4 | "This question goes back at least to Beder" has no referent | Fixed: replaced by "Maximal sets of orthogonal sign rows were studied by Beder and by Bulutoglu and Kaziska" |
| 5 | Section 6.1 should cite Kolpakov's equation (2) and Lemma 5 | Fixed |
| 6 | $H=X^{1/2+o(1)}$ is not a hypothesis of Theorem 1.3 | No change: the sentence records the size, not a hypothesis |

## Claims and citation audit

Locators confirmed: Young Lemma 2, Section 2 "Choice of primes", $t\asymp n^{1/4}$, $K\asymp n^{1/32}$, the $x^{7/12+\varepsilon}$ condition, Young cites Kolpakov; Kolpakov v2 equation (2), Lemma 5, the paragraph before Lemma 8; Koukoulopoulos Theorem 1.3 (hypothesis $Q^2\le h/x^{1/15+\varepsilon}$); Diakin Theorem 1; de Launey–Levin Theorem A; Crossref data for all journal entries.

| Finding | Disposition |
| --- | --- |
| M1: abstract "a term forced by its Gram identity" omits that the term comes from the residue condition of Young's Lemma 2 (the proof audit judged the scope correct, since Young's other branch gives a full Hadamard matrix, not a two-block array) | Proposed to the author with the abstract revision |
| M2: "determine the best possible exponent for its two-block branch" | Fixed: "determine the exponent of its two-block branch" |
| M5: the $7/12$ window condition worded three ways | Fixed in Section 1 to Young's form $H/\varphi(q)\ge x^{7/12+\varepsilon}$; README wording goes to the author |
| O1: the $n-7$ completion theorem is Theorem 9.1 of Verheiden's Caltech thesis, as cited by Diakin; the JCTA paper may not contain it | Fixed: thesis added to the bibliography; paper and README cite it as cited by Diakin |
| O2: the $n-8$ deduction | Fixed (see proof audit item 3); approved *What is new* sentence goes to the author |
| C1: what Beder asked could not be checked (full texts not openly accessible) | Paper body and README *Earlier work* hedged; abstract sentence goes to the author; the author is asked for access to Beder (1998) and Bulutoglu–Kaziska (2009) |
| de Launey–Levin journal version; Thorner–Zaman DOI | Fixed in the bibliography and README |
| P1: "deficit" undefined in the README and abstract | Proposed to the author with the abstract revision |
| P2: "process-separated AI reviews" | No change: standard release text |
| M3, M4, M6, O3, O4 | No change, or covered by the abstract proposal |

## Cold proof audit of Theorem 3 and the sharper Corollary 2 (commit 0fc908f)

Verdict: VERIFIED for both. The auditor checked the block types against Young's array $S=I_{2q}\otimes Z+\sum_U U\otimes H_U\otimes V_U$: every $t\times t$ block is $\pm C$ or $\pm RC$ with $C$ among $D_0$, $Q_0$, $Q_1$ and the $L_\nu$, with no permutation inside the Paley index; $R$ times a Paley block is a Paley block; $RD_0$ is covered by the energy count. The Paley-run lemma was checked numerically at $P=65537$ ($s=3,4$). No reliance on $D\le L^{\varepsilon/2}$ remains.

| Finding | Disposition |
| --- | --- |
| $N\le k^2$ fails at $k=1$ | Fixed: $N\le2k^2$ |
| The proof uses only $P\ge Y$; the second prime range also works | Fixed: sentence added at the end of the proof |
| The constant can be stated as $1/4$ | Fixed in Theorem 3 |
| The dimension step allows $k=o(\sqrt P)$; only independence limits $k$ to $P^{1/4}$ | Remark added |
| Section 1 wording "wherever those rows meet Paley blocks" | Fixed |
| Abstract and README still give the old count | To the author with the Theorem 3 prose |
