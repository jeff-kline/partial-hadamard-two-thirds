# Number of attainable sizes within the method

C1. Fix $\epsilon>0$, put $L=\log n$, $B=n^{2/3}L^\epsilon$ and restrict to $n\equiv4\bmod 8$. Consider Young's two appended blocks with both widths at least $n/(t+2)$, $t=4P$ with $P\equiv1\bmod4$ prime, and Gram of Lemma 2 in the small-valuation branch (allow varying $k$, multiplicities and prime choices). Let $T(n)$ count distinct attainable row counts with deficit at most $B$. Then
$$ T(n)=n^{1/3}L^{2\epsilon-1+o(1)}. $$
This counts sizes, without requiring maximality. The lower bound already holds for maximal families with larger competitors.

Indeed take $D=1$ in M1. The count before the final rounding down is $\gg n^{1/3}L^{2\epsilon-1}/K$, and $K=L^{o(1)}$. For the converse let $Y=n/B$. The appended widths satisfy $n/(t+2)\le s_j\le n/t$ by the target Gram. Hence $t\ge2Y-2$, and B1 gives $t\le\sqrt B+2$. The deficit lies in an interval of length $4n/(t(t+2))$ and is $n$ modulo $t$, so there are at most $1+4n/t^3$ possibilities per $t$. The prime number theorem and a dyadic sum give
$$ T(n)\ll \frac{\sqrt B}{L}+\frac{n}{Y^2L}\ll n^{1/3}L^{2\epsilon-1}. $$
In particular this architecture cannot attain all row counts in the given window. This is no obstruction for arbitrary partial matrices.
