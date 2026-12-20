"""Rank-adjacent structures.
(a) Stanton strings: Mrank_n(z) = (1+z+...+z^4) P(z); P >= 0 means partitions split into
    strings of 5 consecutive modified ranks.
(b) Involution d with rank(l)+rank(dl) = 4 mod 5 and |rank difference| minimal:
    classes 0/4 pair along a path with steps 1,4; classes 1/3 with steps 2,3.
    Feasible iff alternating partial sums along the path are >= 0."""
from collections import Counter
from functools import lru_cache
import sys

def rank_counts(n):
    # N(m, n) via the Durfee-square formula is fiddly; enumerate directly (n <= 60 fine with DP)
    # DP over partitions: count by (largest part, number of parts) -> use generating recursion
    # c[k][j]: partitions of size s with largest part exactly k and j parts -- O(n^3) table
    from collections import defaultdict
    # dp[s][k] = Counter{parts: count} for partitions of s with all parts <= k
    dp = [[None] * (n + 1) for _ in range(n + 1)]
    for k in range(n + 1): dp[0][k] = Counter({0: 1})
    for s in range(1, n + 1):
        dp[s][0] = Counter()
        for k in range(1, n + 1):
            c = Counter(dp[s][k - 1])
            if k <= s:
                for parts, v in dp[s - k][k].items(): c[parts + 1] += v
            dp[s][k] = c
    N = Counter()
    for k in range(1, n + 1):  # largest part exactly k: first part k, rest partition of n-k with parts <= k
        for parts, v in dp[n - k][k].items():
            N[k - (parts + 1)] += v
    return N

def stanton_P(n, m=5):
    N = rank_counts(n)
    M = Counter(N)
    if n >= 2:
        M[n - 1] -= 1; M[n - 2] += 1; M[1 - n] -= 1; M[2 - n] += 1
    lo = min(M); hi = max(M)
    P = {}
    # M_r = sum_{i=0}^{m-1} P_{r-i}  => P_r = M_r - sum_{i=1}^{m-1} P_{r-i}
    for r in range(lo, hi + 1):
        P[r] = M.get(r, 0) - sum(P.get(r - i, 0) for i in range(1, m))
    return P

def involution_flows(n, m=5):
    N = rank_counts(n)
    out = {}
    # classes (0,4): path ... 5j (0) -1- 5j-1 (4) -4- 5j-5 (0) ...
    for (a, s1, s2) in [(0, 1, m - 1), (1, -2, m - 2)] if m == 5 else []:
        pass
    return N

if __name__ == '__main__':
    for n in [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54, 59]:
        P = stanton_P(n)
        neg = {r: v for r, v in P.items() if v < 0}
        tail = [P[r] for r in sorted(P)[-6:]]
        print(f'n={n}: Stanton cofactor P has {len(P)} coeffs, negatives: {neg if neg else "none"}; total strings {sum(P.values())} = p(n)/5')
