# Release record

Current verdict: NOT YET ADMITTED

December 14, 2026. This is the release candidate for version 1.0.0 of *Partial Hadamard matrices with deficit near $n^{2/3}$*. The author approved the abstract, README introduction and *What is new* on 14 December 2026 and plans to revise them later. Jeffery Kline's [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) governs the release decision. Independent human expert review remains outstanding.

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL | Targeted searches and the pre-publication rescan of 2026-12-14 found no earlier statement of Theorem 1, the lower bound for Young's construction, or Corollary 2, and no second version of Young's paper. Semantic Scholar, OpenAlex relevance search, Google Scholar, zbMATH and MathSciNet were not searched or were rate-limited. The full texts of Beder (1998) and Bulutoglu–Kaziska (2009) were not openly accessible at the time of writing. [Prior work](audit/PRIOR-ART.md) |
| A1 · Claims and verification | PARTIAL | Two cold proof audits of the proof files verified the construction, maximality, the lower bound for Young's construction and the count. A cold end-to-end audit of the assembled paper found it verified, with six documentation items; a claims and citation audit found scope and citation issues. Fixes are applied in the paper body and bibliography; changes to the approved abstract and *What is new* await the author. [Audit ledger](audit/LEDGER.md) |
| R1 · Reproduction and archive | PARTIAL | `make verify` and `make paper` reproduce in the working tree. Clean-extraction replay, public tag, archive byte comparison and DOI are pending. [Verification](VERIFICATION.md) |

Obstacle: Young's prime step ([arXiv:2612.12372v1](https://arxiv.org/abs/2612.12372v1), Section 2, "Choice of primes") needs a prime in every window with $H/\varphi(q)\ge x^{7/12+\varepsilon}$, which with his greedy lists fixes $t\asymp n^{1/4}$ and the exponent $3/4$. Kolpakov's packets and averaging over the first prime remove both constraints. The paper's lower bound names the next obstacle, the compulsory term $dD_0^2$ in Young's Gram formula. Reach: Corollary 2 bears on the sizes of maximal sets of orthogonal sign rows (Beder 1998; Bulutoglu and Kaziska 2009); it holds at every sufficiently large multiple of four, including lengths with no known Hadamard matrix, because the comparison array comes from the construction itself.

The repository is local and private to the author. The planned archive route is Zenodo's GitHub integration. The author controls repository visibility, public push, tag, release and any result-site update, and enables the integration in Zenodo. Admission requires a public archive with verified version metadata and file identity.
