"""Is the finite Bailey-type sum  R_N(z;q) = sum_{d<=N} q^{d^2} / ((zq)_d (q/z)_d (q)_{N-d})
equidistributed mod m at n = 5k+4 (or 7k+5) for every N?  Combinatorially: pairs
(lambda with Durfee size d <= N, mu with parts <= N - d), statistic rank(lambda)."""
import sys
from collections import defaultdict
m = int(sys.argv[1]); NMAX = int(sys.argv[2]); n_max = int(sys.argv[3])
res = 4 if m == 5 else 5

def series_family(d, nm):
    """dict (n, r mod m) -> count for partitions with Durfee exactly d: q^{d^2}/((zq)_d (q/z)_d)"""
    S = defaultdict(int); S[(d * d, 0)] = 1
    for i in range(1, d + 1):
        for z in (1, -1):              # arm (z) and leg (1/z) parts of size i
            T = defaultdict(int)
            for (nn, r), c in S.items():
                k = 0
                while nn + i * k <= nm:
                    T[(nn + i * k, (r + z * k) % m)] += c; k += 1
            S = T
    return S

def parts_le(L, nm):
    p = [1] + [0] * nm
    for i in range(1, L + 1):
        for k in range(i, nm + 1): p[k] += p[k - i]
    return p

fam = {d: series_family(d, n_max) for d in range(0, NMAX + 1) if d * d <= n_max}
for N in range(1, NMAX + 1):
    bad = []
    for n in range(res, n_max + 1, m):
        cnt = [0] * m
        for d, S in fam.items():
            if d > N: continue
            pl = parts_le(N - d, n_max)
            for (nn, r), c in S.items():
                if nn <= n: cnt[r] += c * pl[n - nn]
        if len(set(cnt)) > 1: bad.append((n, cnt))
    print(f'N={N}: ' + ('equidistributed for all n<=%d' % n_max if not bad else f'fails, e.g. n={bad[0][0]} counts {bad[0][1]}'), flush=True)
