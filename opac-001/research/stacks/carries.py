"""Per-Durfee stack-length imbalances (pure crystal on Durfee data).
n_l^{(d)}(n) = #highest-weight partitions of n with Durfee size d and rank+1 = l (mod m)
            = sum_{r>=0, r+1 = l mod m} [N_d(r,n) - N_d(r+2,n)].
D_d^{(l)} = n_l - n_{m-l}; partial sums S_d^{(l)} over Durfee size <= d. Series in x = q^m on n = delta mod m."""
import sys, numpy as np, sympy as sp
m = int(sys.argv[1]); NMAX = int(sys.argv[2]); DMAX = int(sys.argv[3]); SHOW = int(sys.argv[4]) if len(sys.argv) > 4 else 12
delta = {5: 4, 7: 5}[m]
R = NMAX + 2   # rank offset
def Nd(d):
    # arr[n][r+R] = # partitions of n, Durfee d, rank r
    A = np.zeros((NMAX + 1, 2 * R + 1), dtype=object)
    if d * d > NMAX: return A
    A[d * d][R] = 1
    for i in range(1, d + 1):
        for sgn in (1, -1):   # arm columns of height i (z), leg rows of length i (z^-1)
            # multiply by 1/(1 - z^sgn q^i)
            for n in range(i, NMAX + 1):
                if sgn == 1: A[n, 1:] += A[n - i, :-1]
                else: A[n, :-1] += A[n - i, 1:]
    return A
x = sp.symbols('x')
L = (m - 1) // 2
S = {l: [0] * (NMAX // m + 1) for l in range(1, L + 1)}
for d in range(1, DMAX + 1):
    A = Nd(d)
    D = {l: [] for l in range(1, L + 1)}
    for n in range(delta, NMAX + 1, m):
        cnt = [0] * m
        for r in range(0, NMAX + 1):
            h = A[n][r + R] - A[n][r + 2 + R]
            if h: cnt[(r + 1) % m] += h
        for l in range(1, L + 1): D[l].append(cnt[l] - cnt[m - l])
    for l in range(1, L + 1):
        for k, v in enumerate(D[l]): S[l][k] += v
    out = []
    lo, hi = d // 2 + 1, d
    den = sp.prod([1 - x**s for s in range(lo, hi + 1)])
    for l in range(1, L + 1):
        ser = sum(c * x**k for k, c in enumerate(S[l]))
        poly = sp.expand(ser * den)
        K = len(S[l])
        trunc = sp.Poly(poly, x).all_coeffs()[::-1][:K]
        # find last nonzero within first K - (hi*(hi+1)//2) coefficients
        safe = K - sum(range(lo, hi + 1)) - 1
        tr = [c for c in trunc[:safe]]
        while tr and tr[-1] == 0: tr.pop()
        Dser = D[l][:SHOW]
        out.append('l=%d: D_d=%s  S_d*(x^%d..x^%d)=%s' % (l, Dser, lo, hi, sum(c * x**k for k, c in enumerate(tr))))
    print('d=%d' % d); print('\n'.join('   ' + o for o in out))
