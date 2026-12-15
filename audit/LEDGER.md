# Audit ledger

All reviews below were run by process-separated AI agents. They are not independent expert peer review.

| Date | Review | Object | Result | Disposition |
| --- | --- | --- | --- | --- |
| 2026-12-14 | Cold proof audit, construction and maximality ([report](reports/construction-maximality-audit.md)) | `maximal-two-thirds.md` (SHA-256 `37664e97…`), existence note, seed check | VERIFIED; no correctness defect; one optional citation (the paragraph before Kolpakov's Lemma 8) | Citation added in Section 3 |
| 2026-12-14 | Cold proof audit, lower bound for Young's construction and count ([report](reports/exponent-counting-audit.md)) | `barrier.md`, `count.md` | VERIFIED as written; clarify that the extension to new block types concerns the bound only | Applied: the paper states the bound for Young's block types only |
| 2026-12-14 | Targeted priority review ([report](reports/priority-2026-12-14.md)) | Theorem 1, the lower bound, Corollary 2 | No exact predecessor found; flagged that the row-group substitution needs a Hadamard matrix of order $n/32$ | Section 6.1 takes $H$ of order $n/32$ from Kolpakov |
| 2026-12-14 | Cold end-to-end proof audit ([dispositions](reports/dispositions-2026-12-14.md)) | `paper/main.tex` at 3218899 | VERIFIED; six documentation items | Five fixed, one no change |
| 2026-12-14 | Claims and citation audit ([dispositions](reports/dispositions-2026-12-14.md)) | README, abstract, Section 1, records | Scope and citation findings; Beder and Verheiden texts not openly accessible | Body, bibliography and Earlier work fixed; abstract and What is new changes proposed to the author |
| 2026-12-14 | Pre-publication prior-art rescan ([log](P1-SEARCH-LOG.md)) | Theorem 1, the lower bound, Corollary 2 | CLEAR in the searched corpus; Young v1 only (arXiv, Hexagon, aiXiv); Semantic Scholar and OpenAlex relevance search rate-limited (NOT PERFORMED); the Hexagon feed covers only the newest 50 items | Recorded; P1 stays PARTIAL. The agent fetched five Hexagon search pages before reading that robots.txt disallows them, then stopped; those hits are marked supplementary |
