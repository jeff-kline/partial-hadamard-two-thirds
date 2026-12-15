# What forces the exponent in Young's construction?

B1, private proof. For a partial Hadamard array on $n$ columns built from a square core of order $th$ with two appended blocks of widths $s_0,s_1\ge h$, write $\delta=n-th=s_0+s_1$. Suppose the row Gram of the core is
$$
 SS^T=I_h\otimes(nI_t-s_0v_0v_0^T-s_1v_1v_1^T),
$$
with orthogonal sign columns $v_0,v_1$ of length $t$. Write $S=(C_{ab})$ in blocks of order $t$. Then
$$
 \delta\ge 2n/(t+2),\qquad
 \delta\ge n-ts_j=\sum_b\|C_{ab}^Tv_j\|^2/t
 \quad(j=0,1;\ 1\le a\le h).
$$
Indeed $\delta\ge2h$, and $ts_j\ge th=n-\delta$. The last identity tests one diagonal Gram block against $v_j/\sqrt t$.

**Consequence for the original block lemma.** If its Gram contains even one positive unit of $(v_0v_0^T-2I_t)^2$ in the sense that subtracting this summand leaves a positive semidefinite matrix in the diagonal Gram block, then $\delta\ge(t-2)^2$. Hence
$$
 2n\le\delta(\sqrt\delta+4),\qquad
 \delta\ge(2n)^{2/3}-O(n^{1/3}).
$$
The asymptotic inequality follows on writing $x=\sqrt\delta$, since $x^3+4x^2\le(x+4/3)^3$. [Young v1, Lemma 2 and its construction](https://arxiv.org/abs/2612.12372v1) gives $d\equiv m\bmod 32K$, with $m=n/4$ and $K=2^{2k}$. In the branch $\nu_2(m)<k/2$, $d$ is therefore positive. All other summands are positive semidefinite. In fact the particular formula for $B_0$ gives $B_0\ge K$, so in this realization $\delta\ge Kt^2$. None of these lower bounds depends on prime estimates.

**A broader version without the prescribed multiplicities.** Take $n\equiv4\bmod8$, $t=4P$, $P$ an odd prime congruent to one modulo four, $s_j\ge h$ even, $v_j=f_j\otimes{\bf1}_P$ for the order-four Walsh vectors, and $F_j=f_j f_j^T$. Let $U$ be Young's Paley matrix with $U{\bf1}=0$ and $J$ the all-ones matrix of order $P$. Allow every core block to be any one of
$$
 F_i\otimes U\ \pm F_j\otimes I_P,\quad
 F_j\otimes(J-2I_P),\quad F_j\otimes J,\quad
 v_0v_0^T-2I_t .
$$
Allow independent overall signs and multiplication on the left by any orthogonal signed permutation that preserves the line of $v_0$, and on the right by any signed permutation. This covers the signed row permutations in Young's construction. No prescribed counts, ordering or cancellation rules are assumed.

For the first three types the contribution $\|C^Tv_0\|^2/t$ is the square of a multiple of four. This follows from $F_i f_0=4[ i=0 ] f_0$ and $U{\bf1}=0$. The last type contributes $(t-2)^2$. But $n-ts_0\equiv4\bmod8$. Consequently every block row has an odd number of the last type, and the bound above applies. The same proof covers any new block types whose tested contributions are multiples of eight or at least $(t-2)^2$.

**Scope.** This is a necessary condition within a specified construction. It leaves open different cores, new choices of blocks with small nonzero energy modulo eight and different ways to append columns. The argument does not imply a lower bound for arbitrary partial Hadamard matrices. A direct test of its boundary is $J_4\otimes U+(J_4-2I_4)\otimes I_P$, a symmetric sign matrix with contribution $4$ on $v_0$ and $v_1$. Here $J_4$ has order four. This example escapes the parity argument alone. It supplies no full array. Tensoring an obstructed array with a square Hadamard matrix of order $D$ multiplies its deficit by $D$, retaining the exponent lower bound.
