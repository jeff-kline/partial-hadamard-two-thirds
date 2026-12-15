"""Check the maximal 18 x 32 sign array E of Section 7.1.

Each row is a 32-bit mask; a set bit is a minus sign.  The program checks
that the 18 rows are pairwise orthogonal (Hamming distance 16), verifies the
certificate of maximality printed in the paper, and checks by search that no
sign row of length 32 is orthogonal to all of them.  A row x with low half a
and high half b is orthogonal to row r exactly when
dist(a, low(r)) + dist(b, high(r)) = 16, so it suffices to compare the
distance vectors of all 2^16 low halves with 16 minus those of all 2^16
high halves.  Standard library only.
"""
import sys

SEED = [0, 65535, 1846784684, 1038104290, 1390773965, 458462550,
        484214974, 1658460883, 230085209, 66740716, 1370200874, 191707701,
        2064434160, 648980246, 913392443, 506194115, 2017210703, 1806748711]


def wt(x):
    return bin(x).count("1")


def main():
    assert len(SEED) == 18
    pairs = 0
    for i, x in enumerate(SEED):
        assert 0 <= x < 2**31
        for y in SEED[:i]:
            assert wt(x ^ y) == 16, (x, y)
            pairs += 1
    assert pairs == 153
    # Certificate of maximality printed in the paper: u = c^T E / 16 is an
    # integer vector whose nonzero entries admit no signed sum equal to zero.
    C = [-79, -370, 102, -644, -738, -587, 53, 567, 159, 126, 746, 108,
         322, -39, -213, 582, 135, -230]
    rows = [[-1 if (r >> j) & 1 else 1 for j in range(32)] for r in SEED]
    comb = [sum(C[i] * rows[i][j] for i in range(18)) for j in range(32)]
    assert all(v % 16 == 0 for v in comb)
    u = [v // 16 for v in comb]
    absval = sorted(abs(v) for v in u if v)
    assert absval == sorted([180, 56, 15, 326, 182, 27, 47, 207, 325, 14, 1,
                             166, 43, 113])
    reach = {0}
    for a in absval:
        reach |= {s + a for s in reach}
    assert sum(absval) == 1702 and 851 not in reach
    lows = [r & 0xFFFF for r in SEED]
    highs = [r >> 16 for r in SEED]
    low_keys = {tuple(wt(a ^ l) for l in lows) for a in range(1 << 16)}
    hits = sum(1 for b in range(1 << 16)
               if tuple(16 - wt(b ^ h) for h in highs) in low_keys)
    assert hits == 0
    # Positive control: an array whose high halves repeat its low halves
    # (rows r_low + 2^16 r_low) admits extensions; the same test must find them.
    ctrl_highs = lows
    ctrl = sum(1 for b in range(1 << 16)
               if tuple(16 - wt(b ^ h) for h in ctrl_highs) in low_keys)
    assert ctrl > 0
    print("18 x 32 array: all 153 row pairs orthogonal.")
    print("Certificate: c^T E/16 has 14 nonzero entries, absolute values sum 1702, no subset sums to 851.")
    print("Compared 65536 low halves with 65536 high halves: no orthogonal sign row exists.")
    print("Positive control (high halves copied from low halves): %d high halves complete a row." % ctrl)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("run without -O: the checks are assertions")
    main()
