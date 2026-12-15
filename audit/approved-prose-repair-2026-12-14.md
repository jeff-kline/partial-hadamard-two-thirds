# Approved prose for Theorem 3 and the sharper Corollary 2, 14 December 2026

Approved by the author on 14 December 2026 ("approved."), after the cold audit and the prior-art check of Theorem 3.

## Abstract: last two sentences, replacing "Finally, ... is known."

Finally, the arrays are maximal: no further $\pm1$ row is orthogonal to all their rows. At every sufficiently large multiple of four $n$, at least $n^{1/3}(\log n)^{2\varepsilon-1-o(1)}$ different numbers of rows in $[n-n^{2/3}(\log n)^{\varepsilon},n)$ are sizes of maximal arrays that are smaller than other orthogonal arrays of the same length, including at lengths where no Hadamard matrix is known. When $n\equiv4\pmod 8$, at least $n^{1/12}(\log n)^{-\varepsilon/4}/4$ rows must be deleted from these arrays before the number of rows can increase; the proof uses Weil's bound for character sums.

## README What is new: replaced and added bullets

- **Many maximal sizes (Corollary 2).** At every sufficiently large multiple of four $n$, at least $n^{1/3}(\log n)^{2\varepsilon-1-o(1)}$ different integers $r$ in $[n-B,n)$, $B=n^{2/3}(\log n)^\varepsilon$, are sizes of maximal arrays for which an orthogonal array with at least $r+B/10$ rows exists at the same length; the larger array comes from the construction itself, so no Hadamard matrix of order $n$ is assumed. At $n\equiv4\pmod 8$ the construction reaches at most $n^{1/3}(\log n)^{2\varepsilon-1+o(1)}$ such sizes, so the count is right up to a factor $(\log n)^{o(1)}$.
- **Deleting a few rows does not help (Theorem 3).** For $n\equiv4\pmod 8$ and first prime $P$ near $n^{1/3}(\log n)^{-\varepsilon}$, deleting any $k\le P^{1/4}/4$ rows of the arrays leaves no room for $k+1$ new orthogonal sign rows. So at least $n^{1/12}(\log n)^{-\varepsilon/4}/4$ rows must be deleted before the number of rows can increase, although arrays with at least $B/10$ more rows exist at the same length. Most blocks met by the deleted rows are Paley blocks; Weil's bound makes shifted quadratic characters and their pairwise products linearly independent, which forces any replacement row to agree with a combination of the deleted rows on those blocks, and the argument modulo two rules out the alternative. Mark's repository on completing partial Hadamard matrices gives a $16\times24$ array, and its tensor products, from which three rows must be deleted before an exchange can add a row, and a growing number of deletions needed to complete arrays $K\otimes(1,\dots,1)$ of deficit of order $n(1-1/s)$; Theorem 3 bounds the cost of any increase for near-full arrays, and the number grows with $n$.

## Credit revision approved 14 December 2026 (late)

After reading Verheiden (1978) in full and the Beder and Bulutoglu–Kaziska previews, the author approved ("approved"): the abstract sentence "This bears on Beder's question of which numbers of rows a maximal array can have."; in *What is new*, "Verheiden proved that every set of $n-7$ orthogonal rows extends to a Hadamard matrix, and Diakin's maximal $28\times36$ array shows explicitly that $n-8$ rows need not. Beder asked which numbers of rows a maximal array of length $n$ can have; Bulutoglu and Kaziska tabulated the sizes they found for $n\le64$."; the maximality bullet's "which keeps an array maximal by a lemma of Bulutoglu and Kaziska"; and "the tensoring lemma is Bulutoglu and Kaziska's" in the not-new list.

## GitHub About and topics, approved 14 December 2026

About: "Partial Hadamard matrices with deficit near n^{2/3}: improves Young's n − O(n^{3/4}) to n − n^{2/3}(log n)^ε, shows that 2/3 is the limit of his construction, and proves the arrays maximal, with many maximal sizes and a growing cost to repair them."

Topics: analytic-number-theory, character-sums, combinatorics, experimental-mathematics, hadamard-matrices, mathematics, partial-hadamard-matrices. Repository made public the same day at commit 54e2853.

## Approved 14 December 2026 (after the reviewer's note on the repair result)

- About: "Partial Hadamard matrices with deficit near n^{2/3}: improves Young's n − O(n^{3/4}), shows that 2/3 is the limit of his construction, and builds maximal arrays that cannot gain a row until about n^{1/12} rows are deleted, although larger arrays exist at the same length." (applied on GitHub the same day)
- Abstract and README, last sentence: "When $n\equiv4\pmod 8$, these arrays cannot gain a row until at least $n^{1/12}(\log n)^{-\varepsilon/4}/4$ of their rows are deleted, although larger orthogonal arrays exist at the same length; the proof uses Weil's bound for character sums."
- Section 7.1: the one-row certificate of maximality for $E$ replaces the description of the search; README bullet "whose maximality has a short certificate".
- The author asked not to tag yet: the abstract is to be reviewed again.

## Lean wording (approved 14 December 2026)

The author approved the paper's "Formal verification" paragraph (Section 9) and the README Lean paragraph as committed in 904018e, and the push of the Lean merge to `main`. The optional abstract sentence on Lean was not adopted; the abstract is unchanged. The tag and release remain on hold.

Correction (14 December 2026, later): the author then adopted an abstract sentence on Lean, the second offered form: "Lean 4 checks the abstract maximality criterion, the certificate for the $18\times32$ array and an abstract form of the deletion argument; the link to Young's arrays is proved on paper." It ends the abstract and the README abstract mirror.

## Final abstract and P1 acceptance (14 December 2026)

The author declared the abstract final (as committed in e7fc256) and explicitly accepted P1 as PARTIAL: the credit to Beder (1998) and Bulutoglu–Kaziska (2009) rests on their publisher's article previews.
