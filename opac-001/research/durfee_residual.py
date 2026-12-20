"""Irreducible cross-Durfee residual.
N_d(r) = #partitions of n with Durfee size d and rank = r (mod m).
Any rank cycle that keeps the Durfee size fixed can only use, inside Durfee size d, at most
m*min_r N_d(r) partitions; the remaining  res_d = sum_r (N_d(r) - min_r N_d(r))  partitions
MUST lie in cycles that change the Durfee size. Computed exactly from
  sum_n N_d(r,n) z^r q^n = q^{d^2} / ((zq;q)_d (q/z;q)_d)  with z^m = 1."""
import sys

def durfee_rank_counts(d, N, m):
    # poly[n][r] for parts<=d chains: prod_{i<=d} 1/((1 - z q^i)(1 - q^i/z))
    poly = [[0] * m for _ in range(N + 1)]
    if d * d > N: return poly
    poly[d * d][0] = 1
    for i in range(1, d + 1):
        for sign in (1, -1):              # multiply by 1/(1 - z^sign q^i)
            for n in range(i, N + 1):
                src = poly[n - i]; dst = poly[n]
                for r in range(m):
                    dst[(r + sign) % m] += src[r]
    return poly

if __name__ == '__main__':
    m = int(sys.argv[1]); N = int(sys.argv[2])
    res = 4 if m == 5 else 5
    tables = {}
    d = 1
    while d * d <= N:
        tables[d] = durfee_rank_counts(d, N, m); d += 1
    p = [0] * (N + 1)
    for d, t in tables.items():
        for n in range(N + 1): p[n] += sum(t[n])
    for n in range(res, N + 1, m):
        prof = {}
        total_res = 0
        for d, t in tables.items():
            v = t[n]
            if sum(v) == 0: continue
            mn = min(v); exc = [x - mn for x in v]
            if any(exc): prof[d] = exc
            total_res += sum(exc)
        line = f'mod {m} n={n}: p(n)={p[n]}  cross-Durfee residual {total_res} ({100*total_res/p[n]:.3f}%)'
        if n <= 64 or n % 50 == res % 50:
            line += '  profiles ' + str(prof)
        print(line, flush=True)
