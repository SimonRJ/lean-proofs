"""chi(n) = sum_r N(r,n) z^r. For n with rank equidistributed mod m, divide by D = z^{-(m-1)/2} Phi_m(z)
(= [ (m-1)/2 ] + [ (m+1)/2 ] in the sl2 character ring) and test whether the quotient psi is effective."""
import sys
from functools import lru_cache
def rank_counts(n):
    # N(r,n) via DP over partitions by (largest part, number of parts) -- use generating partitions
    from collections import Counter
    c = Counter()
    def gen(n, maxp, parts):
        if n == 0:
            c[parts[0] - len(parts) if parts else 0] += 1; return
        for p in range(min(n, maxp), 0, -1):
            parts.append(p); gen(n - p, p, parts); parts.pop()
    gen(n, n, [])
    return c
def rank_counts_fast(n):
    # N(r,n) = #partitions with largest part a and k parts, r = a - k: count partitions with largest part exactly a, exactly k parts
    # P(n, a, k): partitions of n with largest part exactly a and exactly k parts
    from functools import lru_cache
    import sys
    sys.setrecursionlimit(10000)
    # f[n][a][k] partitions of n fitting in k x a box... use q-binomial-style DP: number of partitions of n into exactly k parts each <= a
    # g(n,k,a) = partitions of n into exactly k parts, largest exactly a = h(n-a, k-1, a) where h(N,K,A) = parts count <= K... 
    @lru_cache(None)
    def h(N, K, A):  # partitions of N into at most K parts each at most A
        if N == 0: return 1
        if K == 0 or A == 0: return 0
        if N > K * A: return 0
        # largest part j from 1..A
        return h(N, K, A - 1) + (h(N - A, K - 1, A) if N >= A else 0)
    from collections import Counter
    c = Counter()
    for a in range(1, n + 1):
        for k in range(1, n - a + 2):
            # largest part exactly a, exactly k parts: remove one part a -> partition of n-a into exactly k-1 parts each <= a
            # exactly k-1 parts each<=a = at most (k-1) parts <=a minus at most k-2 parts <= a
            N = n - a
            if N < 0: continue
            v = h(N, k - 1, a) - (h(N, k - 2, a) if k >= 2 else 0)
            if v: c[a - k] += v
    return c
m = int(sys.argv[1]); res = int(sys.argv[2]); top = int(sys.argv[3])
half = (m - 1) // 2
for n in range(res, top + 1, m):
    N = rank_counts_fast(n)
    R = max(abs(r) for r in N)
    # solve N(r) = sum_{j=-half}^{half} psi_{r+j} from the top
    psi = {}
    for k in range(R + half, -R - half - 1, -1):
        # N(k+half) = sum_{j=-half}^{half} psi_{k+half+j}; unknown lowest index is k
        s = N.get(k + half, 0) - sum(psi.get(k + half + j, 0) for j in range(-half + 1, half + 1))
        psi[k] = s
    ok = all(psi.get(k, 0) == 0 for k in range(-R - half, -R + half))  # consistency at the bottom
    deg = max([k for k, v in psi.items() if v] or [0])
    mult = {L: psi.get(L - 1, 0) - psi.get(L + 1, 0) for L in range(1, deg + 3)}
    neg = {L: v for L, v in mult.items() if v < 0}
    print('n=%d p=%d consistent=%s deg(psi)=%d  psi(1)=%d  negative multiplicities: %s' % (n, sum(N.values()), ok, deg, sum(psi.values()), neg if neg else 'none'))
    if n <= 24: print('   multiplicities of [L] in psi:', {L: v for L, v in mult.items() if v})
