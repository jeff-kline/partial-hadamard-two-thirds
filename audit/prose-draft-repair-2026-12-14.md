# Prose draft for Theorem 3 and the sharper Corollary 2, 14 December 2026

Not approved. To be shown to the author after the cold audit and the prior-art check of Theorem 3.

## Abstract: last two sentences, replacing "Finally, ... is known."

Finally, the arrays are maximal: no further $\pm1$ row is orthogonal to all their rows. At every sufficiently large multiple of four $n$, at least $n^{1/3}(\log n)^{2\varepsilon-1-o(1)}$ different numbers of rows in $[n-n^{2/3}(\log n)^{\varepsilon},n)$ are sizes of maximal arrays that are smaller than other orthogonal arrays of the same length, including at lengths where no Hadamard matrix is known. When $n\equiv4\pmod 8$, at least $n^{1/12}(\log n)^{-\varepsilon/4}$ rows, up to a constant, must be deleted from these arrays before the number of rows can increase; the proof uses Weil's bound for character sums.

## README What is new: replaced and added bullets

- **Many maximal sizes (Corollary 2).** At every sufficiently large multiple of four $n$, at least $n^{1/3}(\log n)^{2\varepsilon-1-o(1)}$ different integers $r$ in $[n-B,n)$, $B=n^{2/3}(\log n)^\varepsilon$, are sizes of maximal arrays for which an orthogonal array with at least $r+B/10$ rows exists at the same length; the larger array comes from the construction itself, so no Hadamard matrix of order $n$ is assumed. At $n\equiv4\pmod 8$ the construction reaches at most $n^{1/3}(\log n)^{2\varepsilon-1+o(1)}$ such sizes, so the count is right up to a factor $(\log n)^{o(1)}$.
- **Deleting a few rows does not help (Theorem 3).** For $n\equiv4\pmod 8$ and first prime $P$ near $n^{1/3}(\log n)^{-\varepsilon}$, deleting any $k\le P^{1/4}/4$ rows of the arrays leaves no room for $k+1$ new orthogonal sign rows. So at least a constant times $n^{1/12}(\log n)^{-\varepsilon/4}$ rows must be deleted before the number of rows can increase, although arrays with at least $B/10$ more rows exist at the same length. Most blocks met by the deleted rows are Paley blocks; Weil's bound makes shifted quadratic characters and their pairwise products linearly independent, which forces any replacement row to agree with a combination of the deleted rows on those blocks, and the argument modulo two rules out the alternative. A public repository on completing partial Hadamard matrices gives a $16\times24$ array that needs three exchanges; here the number grows with $n$.
