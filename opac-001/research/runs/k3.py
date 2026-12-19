"""Compute F_k(z;q) = (1+z+...+z^{k-1}) (z^k q)_inf (z^-k q)_inf (q)_inf R(z;q) for k=1,2,3 as Laurent polys in z,
and report coefficient sparsity (an HR-type series has coefficients that are short sums of +-z^a)."""
import sys
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
from functools import lru_cache
sys.setrecursionlimit(100000)
@lru_cache(None)
def h(n, k, a):
    if n == 0: return 1
    if k == 0 or a == 0 or n > k * a: return 0
    return h(n, k, a - 1) + (h(n - a, k - 1, a) if n >= a else 0)
def ranks(n):
    c = defaultdict(int)
    if n == 0: c[0] = 1; return c
    for a in range(1, n + 1):
        for k in range(1, n - a + 2):
            v = h(n - a, k - 1, a) - (h(n - a, k - 2, a) if k >= 2 else 0)
            if v: c[a - k] += v
    return c
def pmul(A, B):
    C = [defaultdict(int) for _ in range(N + 1)]
    for i in range(N + 1):
        for j in range(N + 1 - i):
            for a, x in A[i].items():
                for b, y in B[j].items(): C[i + j][a + b] += x * y
    return C
def unit(): S = [defaultdict(int) for _ in range(N + 1)]; S[0][0] = 1; return S
def times_factor(S, zexp, e):   # multiply by (1 - z^zexp q^e)
    T = [defaultdict(int, s) for s in S]
    for i in range(N + 1 - e):
        for a, x in S[i].items(): T[i + e][a + zexp] -= x
    return T
R = [ranks(n) for n in range(N + 1)]
for k in (1, 2, 3, 4):
    P = unit()
    for e in range(1, N + 1):
        P = times_factor(P, k, e); P = times_factor(P, -k, e); P = times_factor(P, 0, e)
    F = pmul(P, R)
    pre = defaultdict(int); [pre.__setitem__(i, 1) for i in range(k)]
    F = pmul(F, [pre] + [defaultdict(int) for _ in range(N)])
    mx = max(abs(v) for c in F for v in c.values())
    terms = [sum(1 for v in c.values() if v) for c in F]
    print('k=%d: max |coefficient| = %d; number of z-monomials per q-power (first 30):' % (k, mx), terms[:30])
    if k == 3:
        for i in range(12): print('   q^%d:' % i, dict(sorted((a, v) for a, v in F[i].items() if v)))
