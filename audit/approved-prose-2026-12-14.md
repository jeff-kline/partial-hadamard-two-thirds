# Approved prose, 14 December 2026

Approved by the author on 14 December 2026 ("approved, we'll revise it later"): the abstract, README introduction and What is new below. Title, version 1.0.0 and the no-base-two-citation choice taken as proposed. The Beder sentence remains subject to the citation audit. Drafted from the frozen working note `audit/inputs/partial.tex` (SHA-256 `fc49d9dc…`).

## Title

Partial Hadamard matrices with deficit near $n^{2/3}$

## Abstract (paper) = README introduction (with links)

A partial Hadamard matrix of length $n$ is a set of mutually orthogonal $\pm1$ rows of length $n$; let $R(n)$ be the largest possible number of rows. The Hadamard conjecture asserts that $R(n)=n$ whenever $4\mid n$, and Young recently proved that $n-R(n)=O(n^{3/4})$. We modify Young's construction to show that $n-R(n)\le n^{2/3}(\log n)^{\varepsilon}$ for every fixed $\varepsilon>0$ and every sufficiently large multiple of four $n$. Two changes make this possible: short lists of sign polynomials from Kolpakov's work replace Young's greedy lists, and averaging over the first of the construction's two primes, with Koukoulopoulos's theorem on primes in almost all short arithmetic progressions, supplies the second prime in windows too short for an estimate valid in every window. We also show that $2/3$ is the limit of Young's two-block construction: a term forced by its Gram identity gives every array it produces a deficit of at least $(2n)^{2/3}-O(n^{1/3})$, whatever prime estimates are used. Finally, the arrays are maximal: no further $\pm1$ row is orthogonal to all their rows. At every sufficiently large multiple of four $n$, at least $c_\varepsilon n^{1/3}(\log n)^{\varepsilon-1}$ different numbers of rows in $[n-n^{2/3}(\log n)^{\varepsilon},n)$ are sizes of maximal arrays that are smaller than other orthogonal arrays of the same length, including at lengths where no Hadamard matrix is known. This bears on a question, going back at least to Beder, about how many rows a maximal array can have.

(About 230 words.)

## README: What is new

Young proved that $R(n)\ge n-Cn^{3/4}$ for every positive multiple of four $n$. His array is a square core $S$ of order $th$ whose row Gram is $I_h\otimes(nI_t-s_0Q_0-s_1Q_1)$, followed by two blocks $P_j\otimes v_j$ cut from Hadamard matrices of orders $s_0,s_1$; he builds the core from Walsh and Paley blocks, a residue construction (his Lemma 2), anticommuting binary families and greedy lists, takes $t\asymp n^{1/4}$, and finds one prime in every required window with the theorem of Thorner and Zaman. Before Young, de Launey and Levin had deduced from work of de Launey and Gordon and of Graham and Shparlinski that $R(n)\ge n/2-O(n^{113/132+\varepsilon})$. Verheiden proved that every set of $n-7$ orthogonal rows extends to a Hadamard matrix, and Diakin's maximal $28\times36$ array shows that $7$ cannot be raised to $8$. The paper contributes the following.

- **Deficit near $n^{2/3}$ (principal result, Theorem 1).** For every fixed $\varepsilon>0$ and every sufficiently large multiple of four $n$, $R(n)\ge n-n^{2/3}(\log n)^{\varepsilon}$, and in fact $n-R(n)\le n^{2/3}\,2^{2^{O(3^{\log^* n})}}$. The construction is Young's. We change three of its inputs and recheck every step that depends on them:
  - **Lists.** Kolpakov's exact packets replace Young's greedy lists. Each list then has $o(k)$ words, so the auxiliary power of two $K=4^k$ can be $(\log n)^{o(1)}$; Young takes $K\asymp n^{1/32}$.
  - **Core size.** The first prime $P$, and with it $t=4P$, is of order $n^{1/3}(\log n)^{-\varepsilon}$ instead of $n^{1/4}$.
  - **Primes.** The second prime must now lie in a window of length $x^{1/2+o(1)}$ near $x\asymp n^{2/3}$, shorter than the $x^{7/12+\varepsilon}$ that Young's use of Thorner and Zaman requires. We fix only the residue class and average over the first prime: by Koukoulopoulos's Theorem 1.3, all but $o(Y/\log n)$ of the candidates $P$ near $Y=n^{1/3}(\log n)^{-\varepsilon}$ have a suitable second prime.
- **Two thirds is the limit of Young's construction (Theorem 1, second part).** In Young's two-block branch, with the Gram formula and residue condition of his Lemma 2, every array has deficit at least $(2n)^{2/3}-O(n^{1/3})$. The residue condition forces at least one copy of $D^2$, with $D=v_0v_0^{\mathsf T}-2I_t$, which costs $(t-2)^2$ on the direction $v_0$; the deficit is also at least $2n/(t+2)$; balancing gives the bound. At lengths $n\equiv4\pmod 8$ the bound holds for any multiplicities of Young's block types. It limits the construction, not $R(n)$, and shows that better prime estimates alone cannot lower the exponent.
- **The arrays are maximal.** When $n/4$ is odd, no $\pm1$ row is orthogonal to every row of the arrays of Theorem 1: an argument modulo two forces a candidate row to use one direction in every block, and Bessel's inequality then rules it out. Tensoring with a Walsh matrix covers small powers of two in $n$; for large powers of two, a maximal $18\times32$ array, checked by computer, replaces groups of rows in $W_{32}\otimes H$.
- **Many maximal sizes (Corollary 2).** At every sufficiently large multiple of four $n$, at least $c_\varepsilon n^{1/3}(\log n)^{\varepsilon-1}$ different integers $r$ in $[n-B,n)$, $B=n^{2/3}(\log n)^\varepsilon$, are sizes of maximal arrays for which an orthogonal array with at least $r+B/10$ rows exists at the same length; the larger array comes from the construction itself, so no Hadamard matrix of order $n$ is assumed. At $n\equiv4\pmod 8$ the number of sizes this construction can reach in $[n-B,n)$ is $n^{1/3}(\log n)^{2\varepsilon-1+o(1)}$, so the count is right up to a factor $(\log n)^{o(1)}$.
- **Two remarks.** Adding the negatives of the rows gives maximal binary codes of length $n$ and minimum distance $n/2$. Diakin's $28\times36$ array, substituted into one row group of a Paley matrix of order 36 tensored with a Sylvester matrix, gives maximal arrays of deficit eight at every length $36\cdot2^a$.

The following are not new. The two-block construction, its block algebra, the residue construction and the anticommuting families are Young's; the packets and the Hadamard orders of large $2$-adic valuation are Kolpakov's; the short-interval prime estimate is Koukoulopoulos's; the completion theorem is Verheiden's, and the maximal $28\times36$ array is Diakin's. We make no claim that the $18\times32$ array is new. We did not find Theorem 1, its lower bound for Young's construction, or Corollary 2 in the sources we searched; novelty is qualified by that search. [Prior-work comparison](audit/PRIOR-ART.md)

## Obstacle and reach (for the release plan)

- **Obstacle.** Young's prime step (arXiv 2612.12372v1, §2, "Choice of primes") requires windows with $H/\varphi(q)\ge x^{7/12+\varepsilon}$, which is what fixes $t\asymp n^{1/4}$ and the exponent $3/4$; his greedy lists force $K$ polynomial in $n$. Averaging over the first prime and Kolpakov's packets remove both constraints. The new term-forced lower bound names the next obstacle: the compulsory $dD^2$ term.
- **Reach.** Corollary 2 bears on the question of which sizes maximal sets of orthogonal rows can have, treated by Beder (1998) and by the 2009 counterexamples to his conjectures; what exactly Beder asked is to be checked against his paper in the citation audit. Hypotheses checked: Corollary 2 is proved for every sufficiently large multiple of four; it covers lengths with no known Hadamard matrix because the comparison array comes from Theorem 1's construction.

## Points for the author

1. Title: outcome-framed. Alternative: "Nearly square partial Hadamard matrices that cannot be extended".
2. Version: mirror the two most recent releases and start at 1.0.0.
3. The working note cites neither Verheiden nor de Launey–Levin; the paper will add both (Young cites de Launey–Levin).
4. Your own releases: Young's paper cites Kolpakov, not your base-two paper. Your base-two bound is conditional on GRH and concerns Hadamard orders, not exact packets, so I don't plan to cite it unless you want a remark.

## Revision approved 14 December 2026 (after the claims and proof audits)

The author approved: "deficit" defined in the abstract's first sentence; the forced term attributed to "the residue condition of his lemma"; "however the primes are chosen"; the Beder sentence dropped from the abstract; in *What is new*, the Verheiden sentence cited to his thesis as cited by Diakin with "$n-8$ rows need not", "two of its inputs, which lets the core grow", the Core size bullet moved after Primes as a consequence, and Young's window condition quoted as $H/\varphi(q)\ge x^{7/12+\varepsilon}$.
