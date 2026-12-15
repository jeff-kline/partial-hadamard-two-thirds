# Prior work and credit

Status: P1 PARTIAL. The targeted searches of 14 December 2026 found no earlier statement of Theorem 1 (the bound $n-R(n)\le n^{2/3}(\log n)^\varepsilon$ and the lower bound for Young's construction) or of Corollary 2. They were run by a process-separated AI agent and are recorded in [the priority review](reports/priority-2026-12-14.md) and the raw query results in [`search/`](search/). The pre-publication rescan of 14 December 2026 ([log](P1-SEARCH-LOG.md), 88 entries) found no overlapping work and no second version of Young's paper on arXiv, Hexagon or aiXiv; Young had no citations in OpenAlex. Semantic Scholar and OpenAlex relevance searches were rate-limited and are logged as NOT PERFORMED; papers citing Kolpakov could not be listed; the Hexagon feed covered only its newest 50 items; Google Scholar, zbMATH, MathSciNet and journal sites were not searched.

## Starting point

- Young, *An asymptotic form of the Hadamard conjecture*, [arXiv:2612.12372v1](https://arxiv.org/abs/2612.12372v1), also [hexagon:2612.00752v1](https://hexagonmath.org/abs/2612.00752): $R(n)\ge n-Cn^{3/4}$. The arXiv record still returned version 1 on 14 December 2026 ([lookup](search/young-current.xml)). The paper keeps Young's construction and changes three inputs; see the README *What is new*.

## Results used and credited

- Kolpakov, *Hadamard orders in short intervals*, [hexagon:2612.00445v2](https://hexagonmath.org/abs/2612.00445): exact packets (equation (2), Lemma 5, the paragraph before Lemma 8) and Hadamard orders of large 2-adic valuation. Version 3 appeared later; the paper cites version 2.
- Koukoulopoulos, *Primes in short arithmetic progressions*, Int. J. Number Theory 11 (2015), [doi:10.1142/S1793042115400035](https://doi.org/10.1142/S1793042115400035), Theorem 1.3.
- Thorner and Zaman (2024) and Paley (1933), as used by Young.
- Verheiden (1978), [doi:10.1016/0097-3165(78)90019-5](https://doi.org/10.1016/0097-3165(78)90019-5): completion of $n-7$ orthogonal rows.
- Diakin, [hexagon:2612.00559v1](https://hexagonmath.org/abs/2612.00559), Theorem 1: a maximal $28\times36$ array.

## Nearby work screened

- Beder (1998) and Bulutoglu and Kaziska (2009) on maximal sets of orthogonal sign rows. Their exact statements are to be checked against the paper's sentence in the citation audit.
- [Completion and repair of Hadamard frames](https://github.com/L-iet/HadamardCompletionTheory): a $16\times24$ array needing three exchanges.
- [Padding obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/HEAD/results/hadamard-sparse-cut-certificates/PADDING-OBSTRUCTION.md): an obstruction to compressing residual classes for Young's construction; a different completion test.
- Earlier small examples of maximal arrays (five rows at length twelve, four rows at lengths four times an odd number) in a Waikato thesis, linked from the priority review.

## Coverage and limits

arXiv API (Young identifier and a date-sorted query for "partial Hadamard", "row-Hadamard", "Hadamard conjecture"), local arXiv, aiXiv and Hexagon texts from the 14 December sweep, web queries, GitHub repository and code searches (some repository-restricted code controls failed), and Zenodo single-phrase queries (combined queries returned HTTP 400). Journal coverage was through indexed pages, without a subscription database. These negative searches cannot certify priority.
