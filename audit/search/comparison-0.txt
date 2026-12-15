# Hadamard conjecture: a padding obstruction to residual-type compression

**Status:** An obstruction to one completion route, not a proof or disproof of ordinary Hadamard existence or of completability of these partial matrices. Direct self-audit. No independent mathematical review, formal verification, or priority claim.

Let $`H`$ be an $`(n-d)\times n`$ sign matrix with orthogonal rows, where $`1\le d<n`$. Normalize one row to all ones using column sign changes. Write $`Q=nI-H^{\mathsf T}H`$. Group coordinates by equality of the corresponding columns of $`Q`$; call them residual classes. Denote the total number of classes by $`m`$ and their surplus beyond the minimum by $`k=m-d-1`$.

## Modular trace bound

**Theorem.** Suppose that $`b`$ specified columns have pairwise inner products divisible by a prime $`p`$ with $`p\nmid d`$. Let $`c=\lfloor n/(d+1)\rfloor`$ and let $`u`$ be the largest positive integer at most $`c`$ with $`u\equiv nd^{-1}\pmod p`$, or zero if none exists. Put $`\theta=1-(d+1)u/n`$. Then $`k\ge\theta(b-1)/(1+\theta)`$. If $`u=0`$ then $`k\ge b-1`$.

**Proof.** The specified columns belong to distinct residual classes: their off-diagonal residual entries are zero modulo $`p`$, and the diagonal entries equal $`d`$, nonzero modulo $`p`$. Equality of two residual columns would identify one such off-diagonal entry with a diagonal entry.

Let $`D`$ be diagonal with the class sizes $`m_i`$, and let $`\widehat Q`$ be the matrix of entries at class representatives. Write $`J_j`$ for the order-$`j`$ all-ones matrix. The matrix $`(Q+J_n)/n`$ is the orthogonal projection onto $`\ker H\oplus\mathbb R\mathbf 1`$. Its image is class-constant by symmetry and the definition of the classes. In the orthonormal basis of normalized class indicators, the complementary projection within the class-constant space is

```math
F=I_m-\frac1n D^{1/2}(\widehat Q+J_m)D^{1/2}.
```

The rank and trace of $`F`$ equal $`k`$. Its diagonal entries equal $`1-(d+1)m_i/n`$ and are nonnegative, so all sizes are at most $`c`$. The integer matrix $`M=nI_m-D(\widehat Q+J_m)`$ is similar to $`nF`$, by conjugation with $`D^{1/2}`$. It therefore has real rank $`k`$. Modulo $`p`$ its principal submatrix on the specified classes is

```math
\mathop{\mathrm{diag}}(n-dm_i)-D_{\mathrm{spec}}J_b.
```

The diagonal factor has one nonzero entry for each specified class of size not congruent to $`nd^{-1}`$. The other factor has rank at most one. The restriction of $`M`$ has rank at most $`k`$ over the prime field, since its integer minors of size $`k+1`$ vanish over the reals and hence modulo $`p`$. Thus at most $`k+1`$ specified classes have size not congruent to $`nd^{-1}`$.

Every remaining specified class contributes at least $`\theta`$ to the trace of $`F`$. Nonnegativity of the other diagonal entries gives $`k\ge\theta(b-k-1)`$. This proves the claim, including when the right side of that inequality is negative. If no compatible size exists, the number of exceptional classes is $`b`$, giving the sharper conclusion. No step assumes equal multiplicities.

## Young's padded near-square construction

In [Young, arXiv:2612.12372v1, §§1–2](https://arxiv.org/html/2612.12372v1), the nontrivial case takes $`t=4P`$ for a prime $`P\equiv1\pmod4`$ in $`((n/4)^{1/4},2(n/4)^{1/4}]`$. It constructs $`A=[S\mid P_0\otimes v_0\mid P_1\otimes v_1]`$, with $`th`$ rows and width $`n`$, and orthogonal sign columns $`v_0,v_1`$ of length $`t`$. If $`s_0,s_1`$ are the padding widths, the deficit is $`d=s_0+s_1=n-th`$. Set $`N=n/(t+2)`$ and $`\Delta=n/t^2`$. The parameter choice in §2 gives $`N\le s_j\le N+\Delta/4`$. This argument concerns that padded branch, not Young's separate case invoking an existing Hadamard order.

For all sufficiently large $`n`$, choose the permitted prime $`P`$ to avoid dividing $`n`$. The prime number theorem in progressions used by Young gives arbitrarily many choices in this interval, whereas at most four of its primes divide $`n`$. Then $`d\equiv n\not\equiv0\pmod P`$. The theorem applies with $`p=P`$ and with all $`b=d`$ padding columns specified: within either block inner products are multiples of $`t`$ by the tensor factorization, and across blocks they are zero. Column normalization preserves both facts.

The compatible class sizes satisfy $`m_i\equiv1\pmod P`$. As $`d\ge2n/(t+2)`$, every size is at most $`n/(d+1)\lt(t+2)/2=2P+1`$; hence each compatible size is at most $`P+1`$. Since $`d=2n/(t+2)+O(n/t^2)`$, the lower bound $`1-(d+1)(P+1)/n`$ on $`\theta`$ is $`1/2+O(1/t)`$. Therefore

```math
m-d-1\ \ge\ (1/3-o(1))(d-1).
```

The surplus is at least a positive constant times $`n^{3/4}`$ along this padded branch with $`P\nmid n`$. Even allowing unequal class sizes, the residual type count is not near the minimum. This rules out closing these instances by minimum-type or bounded-surplus compression. It does not rule out a rank-size cut certificate, a different class construction, a different completion method, or an order-$`n`$ Hadamard matrix.

## Attribution and audit

- [Young, arXiv:2612.12372v1](https://arxiv.org/abs/2612.12372v1) establishes $`n-O(n^{3/4})`$ partial rows for all widths divisible by four; the padding, prime choice, and intervals for $`s_0,s_1`$ are Young's. [Egan, Kotsireas, London and Ó Catháin, arXiv:2610.27175v2](https://arxiv.org/abs/2610.27175v2) construct and verify particular orders. Neither source gives an unrestricted resolution.
- [Verheiden's thesis](https://thesis.caltech.edu/2899/) is prior on arithmetic completions, and [On codes induced from Hadamard matrices](https://www.aimspress.com/aimspress-data/math/2025/12/PDF/math-10-12-1243.pdf) is prior on reductions of sign Gram identities over prime fields. Neither arithmetic completion nor finite-field rank is claimed as a new tool. Exact priority for this joint rank-and-trace obstruction is uncertain.
- Checked the similarity orientation, the integral reduction without inverting class multiplicities, distinctness of the specified classes, the trace count, and the two-sided padding interval. The source search was checked 14 December 2026. No conclusion of noncompletability follows.
