"""Stage 3a (t-independent): inside Durfee size d, cancel leftover boxes nu (r-vectors) with the
same |nu|.  What is left per t-vector is the minimal representation of the coefficient c_e of
w_d(x) (mod 5).  Leftover at n = 5k+4:  sum_d sum_e p_{<=d}(k-e) * cost(c_e),
cost(a + b alpha) = a + 2b + 5 max(0,-a,-b).  Compare with the per-Durfee optimum
sum_d sum_r (N_d(r) - min N_d(r)) computed from the rank residues directly."""
import sys
sys.path.insert(0, '.')
from core_identity import w_poly, series_inv_poch

def cost(a, b):
    n2 = max(0, -a, -b); return a + 2 * b + 5 * n2

K = int(sys.argv[1])
W = {}
d = 1
while d * d <= 5 * K + 4:
    W[d] = w_poly(d, Nmax=5 * K + 30); d += 1
inv = {d: series_inv_poch(d, K) for d in W}
for k in range(0, K + 1, 4):
    tot = 0; per = []
    for d, w in W.items():
        s = sum(inv[d][k - e] * cost(*c) for e, c in w.items() if e <= k)
        tot += s; per.append(s)
    print(f'n={5*k+4}: stage-3a leftover {tot}   by d: {per[:10]}', flush=True)
