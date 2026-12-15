# P1 prior-art rescan log

Date of all queries: 2026-12-14 (arXiv server clock showed 2026-12-14T23:19Z; Hexagon feed ran to 2026-12-15 00:00 GMT). Client: curl with generic User-Agent "prior-art-scan/1.0", `gh`, one core, sleeps between calls. No personal data sent.

Verdict: **CLEAR in searched corpus**, with the caveats in "Gaps". No source states (a), (b) or (c) or anything overlapping them. Young remains at v1 everywhere checked.

## Query log

Format: tool | exact query | result count / outcome.

### 1. arXiv API (https://export.arxiv.org/api/query)
| # | Query | Result |
|---|---|---|
| 1 | `id_list=2612.12372` | 1 entry, "An Asymptotic Form of the Hadamard Conjecture", id ...v1, published = updated = 2026-12-08T03:02:05Z. Abstract: "n-O(n^{3/4}) rows". No v2. |
| 2 | HEAD `https://arxiv.org/abs/2612.12372v2` | HTTP 404 (no v2). |
| 3 | `all:"partial Hadamard"`, sort submittedDate desc | 20 total. Newest: Young (2026-12-08); next "Counting partial Hadamard matrices in the cubic regime" (2026-03-31, counting, not overlapping); then 2023 and older. |
| 4 | `all:"Hadamard conjecture"` desc | 53 total. Newest Young (2026-12-08); rest Cartan-Hadamard geometry. |
| 5 | `all:"orthogonal sign vectors"` | 0 |
| 6 | `all:"row-Hadamard"` | 1 (2016, unrelated: Row Cones, Perron Similarities) |
| 7 | `all:"maximal partial Hadamard"` | 0 |
| 8 | `all:"Hadamard" AND all:"maximal" AND all:"orthogonal"` desc | 18 total. Newest "Existence of continuous families of complex Hadamard matrices in dimension 17" (2026-12-09), not relevant. |
| 9 | `all:"Hadamard" AND (unextendible OR nonextendable OR "non-extendable")` | 3. Quantum UMEB / MUB papers (2016, 2019, 2026-10-08 "Mutually unbiased bases: common states, completion, and extension obstructions"). Not about maximal sign sets. |
| 10 | `all:"Hadamard" AND all:"Plotkin bound"` | 2 (2020 Butson-Plotkin codes; 2026-11-24 ECOC decoding). Not overlapping. |
| 11 | `all:"rectangular Hadamard"` | 0 |
| 12 | `all:"Young" AND all:"asymptotic form"` | 4; only Young's paper relevant. |
(An earlier loop over the first four phrases using http:// returned empty output with no error text. It was rerun over https as #3-#7; the empty run is not counted as a result.)

### 2. Hexagon
| # | Query | Result |
|---|---|---|
| 13 | GET `https://hexagonmath.org/rss/all` | 200. 50 items, only 2026-12-14 14:39 to 2026-12-15 00:00 GMT. The feed holds just the 50 newest, so it does NOT cover all of December. Titles read: one Hadamard item, "New Lower Bounds for the Hadamard Maximal Determinant Problem at Orders n = 1 (mod 4) with End-to-End Formal Verification in Lean 4" (2612.02051), unrelated (determinants). |
| 14 | GET `https://hexagonmath.org/2612.00752` and `.../2612.00752v2` | v1 page 200 (JSON-LD: version "1", published 2026-12-08 02:16, contributor Caden Young, mentions "OpenAI ChatGPT", math.CO); v2 = HTTP 404. Young has no v2 on Hexagon. |
| 15 | GET `https://hexagonmath.org/2612.00445` | Kolpakov, "Hadamard orders in short intervals", latest v3. Page has no cited-by list. |
| 16 | GET `https://hexagonmath.org/2612.00559` | Diakin, "Three Signed Hadamard Blocks: Exact Extension Maxima and Structural Rigidity of Equivalence Classes", v1 only. Known and credited; status unchanged (not re-read in depth). |
| 17 | GET `https://hexagonmath.org/2612.00499` | Banica, "Partial Hadamards and the Lin-Hyra near-quadratic regime": counts partial Hadamard matrices at width N >= C M^2 log log log N. Not about R(n). No overlap. |
| 18-22 | GET `https://hexagonmath.org/search?q=` with `partial+Hadamard` (3 works), `Hadamard+conjecture` (6 works), `orthogonal+sign+vectors` (HTTP 500), `maximal+partial+Hadamard` (0 works), `Young+Hadamard+n^{3/4}` (empty body) | **Disclosure:** `https://hexagonmath.org/robots.txt` has `Disallow: /search`. I fetched these 5 pages before reading robots.txt, then stopped. Treat Hexagon search as an unsanctioned, supplementary source. Hits, for what they are worth: partial Hadamard = Young 2612.00752, Banica 2612.00499, Banica "Quantum partial permutations in action"; Hadamard conjecture = Young, 2612.00493 (Circulant Hadamard matrices, old and new), 2612.00705 (Kline, Ryser), Banica "A thermodynamic promenade", Banica "Numerical evidence for the almost Hadamard conjecture", Niedbala "Hadamard difference sets in groups with a cyclic odd quotient". None states (a), (b) or (c). |
| 23 | GET `https://hexagonmath.org/sitemap.xml` | 200; index of per-month ID sitemaps (2609 to 2612), IDs only, no titles. Not used further. |

### 3. aiXiv (https://aixiv.online). /search is disallowed in robots.txt and was NOT used. The documented read API (https://aixiv.online/llms.txt, "Reading needs no auth") was used instead.
| # | Query | Result |
|---|---|---|
| 24 | `/api/v1/papers?q=partial+Hadamard&limit=15` | 15 returned. Relevant: 2609.00254 (cubic-regime counting, 2026-03-31); **two** copies of Young: 2612.02970 and 2612.02595 (both 2026-12-08, latest_version 1, not withdrawn); 2612.02983 (exp(O(n^2/log n)) bound on number of Hadamard matrices); 2612.01949 (Banica); 2611.02622; 2611.03395. |
| 25 | `q=Hadamard+conjecture` | 15 returned; newest Hadamard items: 2612.03694, 2612.03301, 2612.02590, 2612.02970/02595. No n^{2/3} or maximal-array item. |
| 26 | `q=Hadamard` | 15 returned, incl. 2612.03367 "Hadamard sections of Paley matrices" (abstract read: real Hadamard submatrices of Paley character matrix, order 12/16; unrelated), 2611.03103 (Phase geometry / exact rounding; abstract read, unrelated), 2612.02114, 2611.02032. |
| 27 | `q=maximal+partial+Hadamard` | 12 returned; none about maximal partial Hadamard (noise). |
| 28 | `q=orthogonal+sign+vectors` | 15 returned; only Young relevant. |
| 29 | `q=maximal+Hadamard` | 8 returned; none relevant. |
| 30 | `q=unextendible` | 5 returned; quantum/UPB items; 2612.04430 (2026-12-14, "Tight-Budget Permutations...", abstract read, number-theory/permutations, unrelated). |
| 31 | `q=non-extendable+Hadamard` | 0 |
| 32 | `q=Plotkin+bound+Hadamard` | 1 (Young 2612.02595) |
| 33 | `q=Young+asymptotic+Hadamard` | 4; only Young's two entries relevant. |
| 34 | `q=2612.12372` | 0 |
| 35 | `q=Kolpakov+Hadamard+orders+short+intervals` and `q=2612.00445` | 1 (Kolpakov = aiXiv 2612.01890) and 0 |
| 36 | `/api/v1/frontier?q=Hadamard+conjecture+partial` | Problem "asymptotic existence of Hadamard matrices": 20 results on record. Newest: 2612.03930 (2026-12-11, "Hadamard matrix of order 2^s q^2 ... improving Kolpakov"); 2612.02970 (Young, "R(4m)/(4m) -> 1", status "partial"); 2612.02441 (tau(q) <= C 2^{log* q} under GRH); 2612.01890. Output truncated to first 1500 characters, so entries 5 to 20 were not read. |
| 37 | Hexagon `Hadamard n^{2/3}` on aiXiv (`q=Hadamard+n%5E%7B2/3%7D`) | Script error reading a non-created output file; query not confirmed. Counted as NOT PERFORMED. |

### 4. Zenodo API (https://zenodo.org/api/records, sort=mostrecent, size=8)
| # | Query | Result |
|---|---|---|
| 38 | `q="partial Hadamard"` | 13 total. Newest 8 read (2026-12-07 back to 2026-11-16): Gaussian conditioning for orthogonal group integrals; Banica Lin-Hyra (10.5281/zenodo.24853175); Analytic aspects of rectangular Butson matrices; Report on regular Hadamard matrices of order 11; Quantum partial permutations in action; Banica-Ozteke-Pittau correction; exp(O(n^2/log n)) bound (10.5281/zenodo.24952985); one unrelated. None overlaps. Remaining 5 unread. |
| 39 | `q="Hadamard conjecture"` | 24 total. Newest 8 read: cube-cross-polytope constants from a finite Hadamard band (2026-12-10); Circulant Hadamard matrices old and new; H(668) radius-16 exclusion; almost Hadamard conjecture; Hadamard matrices for nine open orders (2026-12-12); others. None about R(n). Remaining 16 unread. |
| 40 | `q=2612.12372` | 0 |
| 41 | `q="maximal partial Hadamard"` | 0 |
| 42 | `q="Hadamard orders in short intervals"` | 0 |
| 43 | `q="Asymptotic Form of the Hadamard Conjecture"` | 0 |
| 44 | `q=Kolpakov Hadamard` (unquoted) | 1633 total (noise); newest 8 irrelevant. |

### 5. GitHub (`gh search`)
Repos (sorted by updated):
| # | Query | Result |
|---|---|---|
| 45 | repos `partial Hadamard` | 4: lluiseriksson/partial-hadamard-quadratic-c23c (Lean, quadratic-regime counting, 2026-12-10), teobanica/041 (Lin-Hyra), chinmayhegde/lea-hadamard, damek/counting_hadamard (counting formalizations). No overlap. |
| 46 | repos `2612.12372` | 0 |
| 47 | repos `maximal partial Hadamard` | 0 |
| 48 | repos `unextendible Hadamard` | 0 |
| 49 | repos `Hadamard conjecture asymptotic Young` | 0 |
| 50 | repos `partial Hadamard 3/4` | 0 |
| 51 | repos `Hadamard Young` | 0 |
| 52 | repos `Hadamard conjecture` | 8; lean4human/L4H-...-HadamardConjecture (generic Lean template, README only restates Hadamard's conjecture), teobanica/011, themichaelmort/Hadamard_Conjecture_Work, munimtechnologies/hadamard-orders, others. Read README/PROJECT of the lean4human one: no content on R(n). Others not opened (titles unrelated). |
| 53 | repos `Hadamard n^{2/3}` | 0 |
Code:
| # | Query | Result |
|---|---|---|
| 54 | code `"partial Hadamard"` | 0 |
| 55 | code `2612.12372` | 10. Relevant: 1337isnot1337/solved-conjectures (PADDING-OBSTRUCTION.md, PROOF.md, docs/prior-art-screen-20261214.tsv), anghel4d/broadside-observer (radar/runs/2026-12-11-curiosity.md: one-line triage "strong but abstract-only"), ehijano/rss_fetch (RSS dump). Rest is noise. |
| 56 | code `"maximal partial Hadamard"` | 0 |
| 57 | code `"unextendible Hadamard"` | 0 |
| 58 | code `Young Hadamard n-O(n^{3/4})` | 0 |
| 59 | code `"n^{2/3}" Hadamard` | 0 |
| 60 | code `"2612.00752"` | 9 (arXiv/Hexagon digest dumps; no analysis). |
| 61 | code `2612.00445` | 10 (noise: ID collides with an arXiv audio paper). |
| 62 | code `Kolpakov Hadamard orders short intervals` | 0 |
| 63 | code `"Asymptotic Form of the Hadamard Conjecture"` | 0 |
Read hits (via `gh api`):
- 1337isnot1337/solved-conjectures, `results/hadamard-sparse-cut-certificates/PADDING-OBSTRUCTION.md` (known, credited). Its status line: "An obstruction to one completion route, not a proof or disproof of ordinary Hadamard existence or of completability of these partial matrices ... No conclusion of noncompletability follows." It analyses Young's padded near-square construction and bounds the number of residual classes, with m-d-1 >= (1/3-o(1))(d-1). It does not claim maximality of Young's arrays, any exponent below 3/4, or a limit on Young's method. **Status of the known item is unchanged** (README: "Partial result on an open problem", Lean status none, no priority claim). Latest repo commit data not obtained (commit-listing call failed with a shell glob error; not retried).
- L-iet/HadamardCompletionTheory: last push 2026-11-27 (Lean build commits); predates Young; unchanged.
- docs/prior-art-screen-20261214.tsv: only Young-related line is the sparse-cut-certificates row ("No statement-level conclusion from this search").

### 6. Citation indexes
| # | Query | Result |
|---|---|---|
| 64 | OpenAlex `filter=doi:10.48550/arxiv.2612.12372` | 1 work (W7248879622), cited_by_count 0. |
| 65 | OpenAlex `filter=title_and_abstract.search:"partial Hadamard matrices",from_publication_date:2026-12-01` | 2 (SoS lower bounds for RIP certification, unrelated). |
| 66 | OpenAlex `title_and_abstract.search:"Hadamard", from 2026-12-08, sort date desc` | 182 total; first 15 read (to 2026-12-13): none about R(n) or maximal arrays. Unread: 167. |
| 67 | OpenAlex `title_and_abstract.search:"partial Hadamard", years 2024-2026` | 28 total; first 12 read; only Young is on R(n). |
| 68 | OpenAlex `title_and_abstract.search:"maximal partial Hadamard"` | 0 |
| 69 | OpenAlex `title_and_abstract.search:"partial Hadamard" maximal, from 2000` | 2 (2017 UMEB-partial Hadamard; 2026 order-11 regular report); neither is about sizes of maximal partial Hadamard matrices. |
| 70 | OpenAlex title `Kolpakov Hadamard orders short intervals` | 0 (not indexed). Kolpakov citing papers: NOT PERFORMED in any index (no indexed record). |
| 71-76 | OpenAlex search queries with `search=` parameter (first 4 plus a repeat) | HTTP 429 anonymous rate limit; a few were re-run in `filter=` form above. The original `search=` forms are NOT PERFORMED. |
| 77-80 | Semantic Scholar `paper/arXiv:2612.12372` and `paper/search?query=partial+Hadamard+matrix` (5 attempts, with 45-65 s waits) | HTTP 429 every time. **NOT PERFORMED.** |

### 7. Literature on maximal partial Hadamard matrices
| # | Query | Result |
|---|---|---|
| 81 | OpenAlex `title.search:"Conjectures about Hadamard matrices"` | 3: Beder 1998 (W1985502170, 15 cites), Erratum 2000 (W2015536517), and "A counterexample to Beder's conjectures about Hadamard matrices" (2009, W2073935483, 8 cites; this is the Bulutoglu-Kaziska paper, authors not displayed by my query). |
| 82 | OpenAlex `cites:W1985502170`, date desc | 15 citing works. Newest: 2026-11-13 "Maximally Entangled Mutually Unbiased Bases in Bipartite Systems of Unequal Prime Dimensions"; 2021 "A practical algorithm for completing half-Hadamard matrices using LLL"; plus design-theory papers 1999-2011. None addresses sizes of maximal partial Hadamard matrices. |
| 83 | OpenAlex `cites:W2073935483` | 8 citing works, newest 2025-07-06 "Embedding into Hadamard matrices", 2023 "On Circulant Partial Hadamard Matrices", 2021 LLL completion paper, design-theory papers. **Not opened**; titles suggest completion/embedding, not near-full maximal arrays. A paper reading of "Embedding into Hadamard matrices" (2025) and "On Circulant Partial Hadamard Matrices" (2023) would close this item. |
| 84 | OpenAlex `title.search:Bulutoglu Kaziska` | 0 (title field only; paper found via #81). |
| 85 | OpenAlex `title.search:Verheiden Hadamard completion` | 0. Verheiden 1978: NOT located in OpenAlex; no new citing work checked. |
| 86 | OpenAlex `title.search:Hadamard matrices maximal partial` | 1 (2017 UMEB / partial Hadamard connection, 14 cites). Quantum-information; not about R(n). |
| 87 | OpenAlex `title.search:"Hadamard matrices" Waikato` | HTTP 429, NOT PERFORMED (Waikato thesis is already known). |
| 88 | OpenAlex `search=completing partial Hadamard matrix ... extension` | HTTP 429, NOT PERFORMED. |

## Findings

- **No work found that states (a), (b) or (c), or anything stronger or overlapping**: nothing with an exponent below 3/4 for R(n), no follow-up to Young, no limit on Young's two-block method, no results on sizes of maximal near-full partial Hadamard matrices.
- **Young v2:** none. arXiv 2612.12372 v1 only (abs/...v2 returns 404; id_list shows v1; updated = published = 2026-12-08). Hexagon 2612.00752 v1 only (v2 404). aiXiv holds two entries (2612.02970, 2612.02595), both latest_version 1, not withdrawn, comments empty. OpenAlex lists Young with 0 citations.
- **Status of known items:** unchanged. The 1337isnot1337 padding obstruction explicitly says it gives no noncompletability conclusion; the L-iet repo has had no activity since 2026-11-27; Diakin 2612.00559 still v1.
- Noticed but not overlapping: Banica 2612.00499 and aiXiv 2609.00254 (counting partial Hadamard matrices); aiXiv 2612.03930 (order 2^s q^2) and 2612.02441 (tau(q) under GRH), both on full Hadamard orders.

## Gaps and NOT PERFORMED (read before treating CLEAR as complete)

- Semantic Scholar: NOT PERFORMED (HTTP 429, 5 attempts).
- OpenAlex `search=` relevance queries (4 plus 2 later ones): NOT PERFORMED (HTTP 429); partly replaced by `filter=` queries, which match titles/abstracts only, not full text.
- Papers citing Kolpakov 2612.00445: NOT PERFORMED (not indexed in OpenAlex, no cited-by data on Hexagon, S2 unavailable).
- Hexagon: the all-submissions RSS covers only the newest 50 items (about 9 hours on 14-15 Dec), so December items before 14 Dec were NOT read through the feed. Hexagon search was used but robots.txt disallows /search; those results are supplementary, not a sanctioned crawl. Hexagon search for "orthogonal sign vectors" returned HTTP 500 (NOT PERFORMED).
- aiXiv: no "recent math listing" browse was done; coverage rests on the read API's `q=` full-text queries (documented as including extracted PDF body). aiXiv frontier output was truncated to the first 1500 chars.
- Zenodo: only the newest 8 hits per query were read (8 of 13 for "partial Hadamard", 8 of 24 for "Hadamard conjecture").
- OpenAlex: first 15 of 182 December Hadamard works and 12 of 28 partial-Hadamard works read.
- Not opened: the 2023 and 2025 papers citing the Bulutoglu-Kaziska counterexample; Verheiden 1978 and its citers were not found in the index.
- Corpora not searched at all: Google Scholar, MathSciNet/zbMATH, Crossref, SSRN, OSF, ResearchGate, journal sites, X/Twitter, mailing lists, Codex/ChatGPT shared transcripts.
