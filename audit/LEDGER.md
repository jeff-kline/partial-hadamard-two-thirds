# Audit ledger

All reviews below were run by process-separated AI agents. They are not independent expert peer review.

| Date | Review | Object | Result | Disposition |
| --- | --- | --- | --- | --- |
| 2026-12-14 | Cold proof audit, construction and maximality ([report](reports/construction-maximality-audit.md)) | `maximal-two-thirds.md` (SHA-256 `37664e97…`), existence note, seed check | VERIFIED; no correctness defect; one optional citation (the paragraph before Kolpakov's Lemma 8) | Citation added in Section 3 |
| 2026-12-14 | Cold proof audit, lower bound for Young's construction and count ([report](reports/exponent-counting-audit.md)) | `barrier.md`, `count.md` | VERIFIED as written; clarify that the extension to new block types concerns the bound only | Applied: the paper states the bound for Young's block types only |
| 2026-12-14 | Targeted priority review ([report](reports/priority-2026-12-14.md)) | Theorem 1, the lower bound, Corollary 2 | No exact predecessor found; flagged that the row-group substitution needs a Hadamard matrix of order $n/32$ | Section 6.1 takes $H$ of order $n/32$ from Kolpakov |
| pending | Cold end-to-end audit of the assembled paper | `paper/main.tex` | — | — |
| pending | Claims, citation and README consistency audit | README, abstract, Section 1, records | — | — |
| pending | Pre-publication prior-art rescan | as above | — | — |
