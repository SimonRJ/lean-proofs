"""Check: with zeta a primitive 5th root, (1+z)H18 - H20 = (1+z)(c1-c2) q J_{25,5} R(z;q), and its exponent-0-mod-5 part.
Elements of Z[zeta] as length-5 integer vectors modulo (1+x+x^2+x^3+x^4) (we keep 5 coords, reduce at compare)."""
import sys
from fractions import Fraction
N = int(sys.argv[1]) if len(sys.argv) > 1 else 120
def zadd(a, b): return [x + y for x, y in zip(a, b)]
def zmul(a, b):
    c = [0] * 5
    for i in range(5):
        if a[i]:
            for j in range(5):
                if b[j]: c[(i + j) % 5] += a[i] * b[j]
    return c
def zpow(k): v = [0] * 5; v[k % 5] = 1; return v
def znorm(a): return tuple(x - a[4] for x in a)   # reduce modulo 1+z+..+z^4 (make coeff of z^4 zero)
def zscale(a, s): return [s * x for x in a]
Z0 = [0] * 5
# rank counts N(m,n) for n <= N
from functools import lru_cache
import sys as _s; _s.setrecursionlimit(100000)
@lru_cache(None)
def h(n, k, a):
    if n == 0: return 1
    if k == 0 or a == 0 or n > k * a: return 0
    return h(n, k, a - 1) + (h(n - a, k - 1, a) if n >= a else 0)
def ranks(n):
    c = {}
    if n == 0: return {0: 1}
    for a in range(1, n + 1):
        for k in range(1, n - a + 2):
            v = h(n - a, k - 1, a) - (h(n - a, k - 2, a) if k >= 2 else 0)
            if v: c[a - k] = c.get(a - k, 0) + v
    return c
R = [Z0[:] for _ in range(N + 1)]
for n in range(N + 1):
    for m, v in ranks(n).items(): R[n] = zadd(R[n], zscale(zpow(m), v))
# H18: (1/2) sum_{n>=0} [ sum_{j=0}^{n//2} (-1)^{n+j}(z^{n-3j}+z^{3j-n}) q^{(n^2-3j^2)/2+(n-j)/2}
#                        + sum_{j=1}^{n//2} (-1)^{n+j}(z^{n-3j+1}+z^{3j-n-1}) q^{(n^2-3j^2)/2+(n+j)/2} ]
def H18():
    H = [Z0[:] for _ in range(N + 1)]
    n = 0
    while True:
        emin = None
        for j in range(0, n // 2 + 1):
            e = (n * n - 3 * j * j + n - j) // 2
            emin = e if emin is None else min(emin, e)
            if e <= N: H[e] = zadd(H[e], zscale(zadd(zpow(n - 3 * j), zpow(3 * j - n)), (-1) ** (n + j)))
        for j in range(1, n // 2 + 1):
            e = (n * n - 3 * j * j + n + j) // 2
            if e <= N: H[e] = zadd(H[e], zscale(zadd(zpow(n - 3 * j + 1), zpow(3 * j - n - 1)), (-1) ** (n + j)))
        if emin is not None and emin > N and n > 4: break
        n += 1
    return H   # this is 2*H18 (the 1/2 not applied)
def H20():
    H = [Z0[:] for _ in range(N + 1)]
    n = 0
    while True:
        emin = None
        for j in range(-(n // 2), n // 2 + 1):
            e = (n * n - 3 * j * j + n - j) // 2
            emin = e if emin is None else min(emin, e)
            if e <= N: H[e] = zadd(H[e], zscale(zadd(zpow(n + 1), zpow(-n)), (-1) ** (n + j)))
        if emin is not None and emin > N and n > 4: break
        n += 1
    return H
def series_mul(A, B):
    C = [Z0[:] for _ in range(N + 1)]
    for i in range(N + 1):
        if any(A[i]):
            for j in range(N + 1 - i):
                if any(B[j]): C[i + j] = zadd(C[i + j], zmul(A[i], B[j]))
    return C
def prod_series(factors):
    # factors: list of (coef in Z[z], exponent e) meaning (1 - coef q^e); product up to q^N
    S = [Z0[:] for _ in range(N + 1)]; S[0] = zpow(0)
    for c, e in factors:
        T = [x[:] for x in S]
        for i in range(N + 1 - e):
            if any(S[i]): T[i + e] = zadd(T[i + e], zscale(zmul(c, S[i]), -1))
        S = T
    return S
z = 1
P18 = prod_series([(zpow(1), k) for k in range(1, N + 1)] + [(zpow(-1), k) for k in range(1, N + 1)] + [(zpow(0), k) for k in range(1, N + 1)])
P20 = prod_series([(zpow(2), k) for k in range(1, N + 1)] + [(zpow(-2), k) for k in range(1, N + 1)] + [(zpow(0), k) for k in range(1, N + 1)])
L18 = series_mul(P18, R); L20 = series_mul(P20, R)
h18 = H18(); h20 = H20()
ok18 = all(znorm(zscale(L18[i], 2)) == znorm(h18[i]) for i in range(N + 1))
ok20 = all(znorm(zmul(zadd(zpow(0), zpow(1)), L20[i])) == znorm(h20[i]) for i in range(N + 1))
print('identity (2.18) at zeta verified to q^%d:' % N, ok18)
print('identity (2.20) at zeta verified to q^%d:' % N, ok20)
# combination C = (1+z)*2*H18 - 2*H20  (both doubled)
C = [znorm(zadd(zmul(zadd(zpow(0), zpow(1)), h18[i]), zscale(h20[i], -2))) for i in range(N + 1)]
nz0 = [i for i in range(0, N + 1, 5) if any(C[i])]
print('exponents = 0 mod 5 with nonzero coefficient in (1+z)H18 - H20:', nz0[:20])
for r in range(5):
    print(' residue', r, ': nonzero count', sum(1 for i in range(r, N + 1, 5) if any(C[i])))
print('first coefficients (normalized):')
for i in range(8):
    print(i, 'LHS18*2', znorm(zscale(L18[i], 2)), ' H18*2', znorm(h18[i]), ' | LHS20*(1+z)', znorm(zmul(zadd(zpow(0), zpow(1)), L20[i])), ' H20', znorm(h20[i]))
bad18 = [i for i in range(N + 1) if znorm(zscale(L18[i], 2)) != znorm(h18[i])]
bad20 = [i for i in range(N + 1) if znorm(zmul(zadd(zpow(0), zpow(1)), L20[i])) != znorm(h20[i])]
print('first mismatches 18:', bad18[:5], ' 20:', bad20[:5])
