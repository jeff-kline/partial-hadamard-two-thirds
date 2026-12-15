# Hadamard conjecture: sparse cut certificates and compression

**Status:** Structural partial progress on the unrestricted real Hadamard conjecture. Direct written self-audit; no independent mathematical review, formal verification, or priority claim.

Let $`n`$ be a positive multiple of four and let $`H`$ be an $`(n-d)\times n`$ sign matrix with orthogonal rows, where $`0\le d<n`$. Normalize one row to the all-ones vector by column sign changes. Write $`\mathbf 1`$ for the column of $`n`$ ones, $`J=\mathbf 1\mathbf 1^{\mathsf T}`$ and $`P=I-J/n`$. Define the residual matrix and the residual distance by

```math
Q=nI-H^{\mathsf T}H,\qquad K_{ij}=(d-Q_{ij})/2 .
```

The matrix $`Q`$ is $`n`$ times the orthogonal projection onto $`\ker H`$, has diagonal $`d`$, and annihilates $`\mathbf 1`$. A cut from a sign vector $`s`$ is $`\delta_s(i,j)=(1-s_i s_j)/2`$. A nontrivial cut has a nonconstant sign vector. The weights in a cut certificate may be arbitrary positive reals.

## 1. Exact completion from a rank-size cut certificate

**Theorem.** A representation of $`K`$ by at most $`d`$ positive nontrivial cuts exists if and only if $`H`$ has a sign completion. Every such representation has exactly $`d`$ cuts, all balanced and of weight one.

Suppose $`K=\sum_{\ell=1}^r\lambda_\ell\delta_{s_\ell}`$ and set $`L=\sum_\ell\lambda_\ell`$. Equating distances gives

```math
\sum_\ell\lambda_\ell s_\ell s_\ell^{\mathsf T}=Q+(L-d)J .
```

Double centering gives $`Q=\sum_\ell\lambda_\ell(Ps_\ell)(Ps_\ell)^{\mathsf T}`$, so $`r\ge d`$. If $`r=d`$, the centered sign vectors are independent. Apply the displayed identity to $`\mathbf 1`$, then apply $`P`$. The result is $`\sum_\ell\lambda_\ell(\mathbf 1^{\mathsf T}s_\ell) Ps_\ell=0`$, so every cut is balanced. Form the matrix $`V`$ with rows $`\sqrt{\lambda_\ell}s_\ell^{\mathsf T}`$. Now $`V^{\mathsf T}V=Q`$. The nonzero eigenvalues of $`Q`$ are all $`n`$. It follows that the square matrix $`VV^{\mathsf T}`$ of size $`d`$ equals $`nI`$, and its diagonal gives $`\lambda_\ell=1`$. The sign rows are mutually orthogonal and lie in $`\ker H`$. Conversely the $`d`$ rows of any completion give the asserted cut certificate by comparing column Gram matrices. For $`d=0`$ the empty list gives the statement directly.

## 2. One extra cut: one-row replacement and a four-row repair

**Theorem.** If a positive nontrivial cut certificate uses at most $`d+1`$ cuts and its total weight is $`d+1`$, a Hadamard matrix of order $`n`$ contains every row of $`H`$ except possibly the normalized row. All the cut weights equal one. If the normalized row has nonzero coefficients on at most four of the replacement rows in its unique expansion, there is also a completion that retains it.

Write $`A`$ for $`H`$ with the all-ones row removed. The same Gram identity becomes $`V^{\mathsf T}V=Q+J=nI-A^{\mathsf T}A`$, a matrix of rank $`d+1`$. Thus there are exactly $`d+1`$ cuts. Stacking $`A`$ and $`V`$ makes a square matrix with column Gram $`nI`$. Its row Gram is also $`nI`$, so all weights are one and the stacked matrix is a Hadamard matrix. This proves existence without assuming that the old normalized row occurred among the new rows.

For the repair, write $`\mathbf 1=\sum_{i=1}^k a_i s_i`$ on the active replacement rows, with $`1\le k\le4`$ and all $`a_i\ne0`$. The expansion exists since the old normalized row is perpendicular to $`A`$. Orthogonality gives $`\sum a_i^2=1`$. Take the average over the $`n`$ coordinates of the fourth power of the expansion. Terms of types $`3+1`$ and $`2+1+1`$ average to zero, by orthogonality and $`s_i^2=1`$ pointwise. Terms with four distinct indices are absent when $`k<4`$, giving $`1=1+4\sum_{i\lt j}a_i^2a_j^2`$; hence $`k=1`$, and a row sign change suffices. For $`k=4`$ the identity instead gives

```math
\sum_{i\lt j}a_i^2a_j^2=-6a_1a_2a_3a_4\,\mathbb E(s_1s_2s_3s_4)
\le 6|a_1a_2a_3a_4| .
```

Here the expectation is over the uniform coordinate. The arithmetic-geometric mean inequality on the six pair terms gives the reverse inequality, with equality only if the four magnitudes are equal. Thus all magnitudes equal $`1/2`$. Absorb the signs of the coefficients into the four rows. The pointwise sum of the four signed rows is 2, so their pointwise product is −1. Now apply to these rows the orthogonal matrix

```math
\frac12\begin{pmatrix}
1&1&1&1
\\ 1&1&-1&-1
\\ 1&-1&1&-1
\\ 1&-1&-1&1
\end{pmatrix}.
```

Each transformed row is a sign row: multiplication by an even-minus pattern leaves the product of the four signs negative, and their sum is 2 or −2. This transformation leaves all other rows unchanged and restores the all-ones row. It is a closed-quadruple operation; this note does not claim novelty for that operation. It derives the quadruple condition from the short expansion.

In contrast, a positive cut representation with unrestricted support or weight is not claimed to give a completion. The one-extra-cut case without the mass condition is also not decided here.

## 3. The minimum number of residual column types

**Theorem.** Partition the columns by equality of columns of $`Q`$. There are at least $`d+1`$ classes. If there are exactly $`d+1`$, the classes all have the same size and $`H`$ has a completion if and only if there is a Hadamard matrix of order $`d+1`$. Thus the target order can be replaced by a divisor if there is a repeated class.

Let $`E=\ker H\oplus\mathbb R\mathbf 1`$ and let $`W`$ be the subspace of vectors constant on each class. Every vector in the image of the symmetric matrix $`Q`$ is constant on each class. The all-ones vector is also constant, so $`E\subset W`$ and the number of classes is at least $`d+1`$. When equality holds, $`E=W`$. The orthogonal projection onto $`W`$ averages within each class; at a position in a class of size $`m_i`$ its diagonal is $`1/m_i`$. The projection onto $`E`$ is $`(Q+J)/n`$ with constant diagonal $`(d+1)/n`$. Thus $`m_i=n/(d+1)`$ for every class.

A completion supplies $`d`$ mutually orthogonal signs in $`\ker H`$; adjoining the normalized row and taking one coordinate per class gives a Hadamard matrix of order $`d+1`$, because the inner products before compression are exactly $`n/(d+1)`$ times the compressed inner products. Conversely, normalize a Hadamard matrix of order $`d+1`$ to put the all-ones row first. Repeat its columns by the common class size. The remaining rows lie in $`W\cap\mathbf 1^\perp=\ker H`$ and supply the completion. At equality, $`Q_{ij}=d`$ within a class and $`Q_{ij}=-1`$ across classes. If there are at least three classes, the sum of the three mutual Hamming distances among three corresponding original columns is even, and every distance equals $`(n-d-1)/2`$. Thus $`d+1\equiv0\pmod 4`$, as required for the smaller Hadamard order. With one class the smaller order is one; with two it is two.

An unlimited family with repeated classes is obtained from two normalized Hadamard matrices of orders $`m`$ and $`t`$. In their tensor product, delete all the rows whose second factor is all-ones except for the original all-ones row. The residual column types are exactly the $`m`$ first-factor coordinates: the deleted sign rows are constant on the second-factor index and have Gram $`mI-J_m`$ on first-factor coordinates. This example checks the statement but does not construct any previously unknown Hadamard order.

## 4. Uniform types with up to two extra classes

Suppose the $`m`$ classes have equal size and $`4\mid m`$. If $`m-d-1\in\{0,1,2\}`$, completion is equivalent to a Hadamard matrix of order $`m`$. The zero case was proved above.

Write $`\widehat Q`$ for the $`m\times m`$ matrix of representative residual entries and use $`J_m`$ for the all-ones matrix on classes. Lifting by repeating each coordinate scales squared norms by $`n/m`$, so $`(\widehat Q+J_m)/m`$ is the orthogonal projection onto the compressed space corresponding to $`E`$. Therefore $`S=mI-\widehat Q-J_m`$ is $`m`$ times a projection of rank $`k=m-d-1`$ with diagonal $`k`$, and $`S\mathbf 1=0`$. Its off-diagonal entries have parity $`d+1`$, since the off-diagonal entries of $`Q`$ have the parity of $`n-d`$. As $`m`$ is even, this is also the parity of $`k`$.

If $`k=1`$, positive semidefiniteness, rank one and diagonal one write $`S`$ as the Gram of one sign row. If $`k=2`$, factor $`S`$ as the Gram of $`m`$ vectors in the plane. They have length $`\sqrt2`$ and each inner product is $`-2,0,2`$ by parity and Cauchy–Schwarz. Thus any two are parallel or orthogonal, and rank two forces exactly two lines. Rotate or reflect those axes to send their four possible vectors to $`(1,1),(-1,-1),(1,-1),(-1,1)`$, preserving inner products. This gives a $`k`$-row sign factor of $`S`$. The rows are mutually orthogonal and balanced by the projection spectrum and $`S\mathbf 1=0`$.

Take these sign rows together with the all-ones row as the prescribed initial rows of an order-$`m`$ Hadamard. Any order-$`m`$ Hadamard can be normalized and column-permuted to fit these rows: for one balanced extra row the two sign classes have equal size; for two extra rows, balance and zero inner product force all four sign-pair counts to equal $`m/4`$. Its other rows then lie in the compressed version of $`\ker H`$, and lifting them completes $`H`$. Conversely a width-$`n`$ completion must compress to sign rows in that space. Together with the prescribed $`k+1`$ rows this yields a Hadamard matrix of order $`m`$. This argument does not presume the existence of an order-$`m`$ Hadamard or extend the quotient factorization to arbitrary $`k`$.

## Scope, sources, and audit

- Paley’s [1933 construction paper](https://onlinelibrary.wiley.com/doi/10.1002/sapm1933121311) formulates the order question and gives infinite families. [Egan, Kotsireas, London and Ó Catháin, arXiv:2610.27175v2](https://arxiv.org/abs/2610.27175v2) verify recent constructions and record orders still open in that version. [Young, arXiv:2612.12372v1, Theorem 1](https://arxiv.org/html/2612.12372v1) obtains $`n-O(n^{3/4})`$ orthogonal rows for every admissible width, without proving full completion. Checked 14 December 2026; no verified resolution of the ordinary conjecture was found. A result for the circulant variant does not settle the ordinary conjecture.
- [Verheiden, 1980](https://doi.org/10.1016/0097-3165(80)90028-X) and [Banica–Skalski, §3](https://doi.org/10.1016/j.laa.2014.11.033) study completion using different hypotheses, including near-square completion. The certificates here do not bound the deficit by a fixed number.
- The general geometry of cut and correlation representations is classical; see [Deza–Laurent, Geometry of Cuts and Metrics](https://doi.org/10.1007/978-3-642-04295-9), Chapters 4–5. The directly relevant preprint [Diakin, Hexagon 2612.00559v1](https://hexagonmath.org/2612.00559v1) reports fractional sign-direction decompositions that do not imply completion. Its fractional obstruction concerns unrestricted certificate support. Here the rank-size or one-extra support and weight restrictions are essential to the proofs; the note does not contest that obstruction. The four-row step is related to [Orrick's closed-quadruple switching](https://doi.org/10.1137/050641727).
- The algebra was audited in both directions for exact completion, including the zero deficit, the difference between row replacement and completion, the four-row moment and transformation, and the projection diagonal with unequal initial class sizes. Exact integer checks covered 124 truncated Walsh matrices, 2547 four-row Walsh trades with an extra-cut certificate, and 12 tensor-product compression examples. These are illustration and regression checks, not the proof. The precise overlap of the restricted criteria with other prior formulations remains uncertain.

The remaining obstacle is to produce one of these certificates for enough orders, for instance from a construction with the structure of Young's near-square matrices. Neither sparse support nor the minimum class count follows merely from the deficit bound. No change to the count of resolved conjectures.

[Follow-up: an obstruction to low-surplus compression in Young’s padding](PADDING-OBSTRUCTION.md).
