# P1 prior-art search log: repair / exchange / deletion cost (2026-12-14)

Generic User-Agent "Mozilla/5.0 (compatible; research-check/1.0)". No personal data sent.

## Query log (date 2026-12-14)
| # | Tool | Exact query | Results |
|---|------|-------------|---------|
| 1-7 | gh search repos | "augmenting exchange"; "partial Hadamard" exchange; "partial Hadamard" repair; "partial Hadamard" deletion; "Hadamard frame"; noncompletable Hadamard; unextendible Hadamard | 0 each |
| 8 | gh search code | "augmenting exchange" | 1 (unrelated: mtuann/competitive-programming-cpp) |
| 9-10 | gh search code | "partial Hadamard" exchange; "partial Hadamard" repair | 0 each |
| 11 | gh search code | "partial Hadamard" deletion | 0 |
| 12 | gh search code | "Hadamard frame" | 1 (unrelated: andrey-kokoev/marici) |
| 13-14 | gh search code | noncompletable Hadamard; unextendible Hadamard | 0 each |
| 15 | arXiv API | all:"partial Hadamard" AND (completion OR extension OR extendable OR maximal) | 8 (none relevant; newest: 2603.30013 counting) |
| 16 | arXiv API | all:"partial Hadamard matrices" | 14 (none relevant to repair/extension) |
| 17 | arXiv API | all:Hadamard AND (unextendable OR "non-extendable" OR noncompletable OR "cannot be completed") | 4 (MUB/UEB quantum; 2610.12180 MUB completion, different object) |
| 18 | arXiv API | all:"Hadamard frame" | 0 |
| 19 | arXiv API | abs:"partial Hadamard" AND abs:Weil | 0 |
| 20 | arXiv API | all:Hadamard AND all:augmenting | 24 (all unrelated) |
| 21 | arXiv API | maximal AND orthogonal AND sign AND Paley AND extend | 0 |
| 22 | arXiv API | all:"Hadamard matrices" AND all:repair | 2 (unrelated coding) |
| 23 | Hexagon RSS | https://hexagonmath.org/rss/all | 50 items (14 Dec 2026), none on partial Hadamard repair; one unrelated Hadamard max-determinant item |
| 24 | Hexagon API | /api/v1/works/2612.00559 | OK (Diakin, read abstract) |
| 25-29 | OpenAlex | title_and_abstract.search "partial Hadamard" completion / "partial Hadamard" extension / "partial Hadamard" / Hadamard maximal orthogonal "sign" rows extend / Hadamard (noncompletable OR unextendable OR non-extendable OR not completable); all from 2020-01-01 | 2 / 2 / 57 / 0 / 2 |
| 30 | GitHub API | L-iet/HadamardCompletionTheory (README, RESULTS.md, TECHNICAL.md, paper/sections/*.tex, tarball) | read in full for repair sections |

## NOT PERFORMED
- aiXiv API /api/v1/papers?q= : host aixiv.org unreachable (connection refused on 443), 3 attempts. NOT PERFORMED.
- Zenodo single-phrase queries: robots.txt disallows /search and /api. NOT PERFORMED.
- Hexagon API for ids other than 2612.00559: no other relevant id found in RSS; Hexagon /search not used (robots). Young 2612.12372 and others not re-fetched.
- Google Scholar/MathSciNet/zbMATH: not in scope, not searched. OpenAlex hits for "Embedding into Hadamard matrices" (2025, doi 10.1007/s13226-025-00826-1) and "Hybrid character sums and near-optimal partial Hadamard codebooks" (2023, J. Algebra) had no abstract in OpenAlex; titles only, not read.

## What L-iet/HadamardCompletionTheory proves (read from source)
Repo created 2026-11-27, author Joshua Mark. Definitions: augmenting exchange deletes r rows, inserts r+1 sign rows orthogonal to all retained rows; cost r.
Repair-relevant results (paper/sections 04-07):
1. Prop "A three-row deletion barrier" (06): explicit 16x24 partial Hadamard matrix with no augmenting exchange deleting <=2 rows; 3 rows suffices (exhaustive check of 2^23 sign vectors, 137 deletion sets). Finite certificate only.
2. Prop "Tensoring cannot amplify the exchange cost upward" (07): rho(P(x)H) <= rho(P). Prop "general span-rigidity criterion": if candidate sets C_I lie in span of rows I for all |I|<=c, no tensor P(x)H has an augmenting exchange deleting <=c rows. Thm "half-overlap pair structure" gives exact cost 3 preserved; Corollary: shape 16s x 24s with minimum exchange cost exactly 3 at every order 24*2^a (s any Hadamard order). Cost stays bounded (3).
3. Prop "Eight missing rows can already be fatal" (04): K(x)(1,...,1) with odd s>1 (columns repeated) is unextendible, e.g. 4x12.
4. Thm "Odd-block exchange budget" (05): P = K(x)1_s, K Hadamard order m, s odd >1, keep m-k original rows, insert L rows: L <= k s^2; hence FULL COMPLETION to order ms requires deleting k >= ceil(m/(s+1)) original rows. This is a growing lower bound, but (a) it is for full completion, not for the minimal augmenting exchange; the paper itself states a single augmenting exchange can stay cheap while this completion cost grows; (b) the matrices are repeated-column (duplication) matrices with a deficiency of order n(1-1/s) rows, not near-full n - Theta(n^{2/3}) Paley/Walsh blocks; (c) proof is Bessel/block-sum, no Weil, no character independence, no parity argument on sign rows.
No statement in the repo gives a growing lower bound on augmenting-exchange cost for near-full-size maximal partial matrices, no Weil bound, no independence of shifted quadratic characters. RESULTS.md and the paper's own text list augmentation barriers as bounded-cost (3) only ("any universal row-exchange augmentation theorem must permit at least three deletions"). The repo's round10/PRIOR_ART.txt cites Craigen-Faucher-Low-Wares (Circulant partial Hadamard matrices, LAA 2013) for maximal partial frames; it makes no priority claim.
Status change vs. credited: none. The credited summary (16x24, cost three, tensor-preserved) is accurate; add as a nearby result the odd-block completion-deletion bound ceil(m/(s+1)) (item 4), which is a growing deletion lower bound for a different cost notion and different matrices.

## Other hits examined
- Diakin, Hexagon 2612.00559 (Three Signed Hadamard Blocks): exact extension maxima for [H|DH|EH], H order 12, width 36; max total 28; uses noncompletability and Verheiden's seven-row theorem; class 57 fractional gap; no deletion/exchange cost, no growth in n. Already credited.
- Young, arXiv 2612.12372 (8 Dec 2026), n - O(n^{3/4}) rows. Already credited; construction, not repair.
- arXiv 2603.30013 (counting partial Hadamard, cubic regime), Zenodo 24853174 / Lin-Hyra near-quadratic counting: counting, not exchange/repair.
- OpenAlex "A practical algorithm for completing half-Hadamard matrices using LLL" (2021): algorithmic completion, not deletion cost lower bounds (abstract not read).
- Nothing found using Weil-bound independence of shifted quadratic characters for completion/extension of partial Hadamard matrices (arXiv Weil query 0 hits; OpenAlex 0).

## Verdict
CLEAR in searched corpus, with caveats: aiXiv and Zenodo not searched; two OpenAlex titles unread. Closest overlap is the L-iet odd-block bound (growing deletion cost for full completion of K(x)1_s), which differs in cost notion, matrix family, and method.
