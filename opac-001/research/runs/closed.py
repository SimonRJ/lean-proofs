"""Closed form: [z^i] F_k = -sum_{m: km>i} (-1)^m q^{m(m-1)/2} J(2+i-km)  (i>=0)
                       = +sum_{m: km<=i} (-1)^m q^{m(m-1)/2} J(2+i-km)  (i<0)
with J(a) = j(q^a;q^3)/(q)_inf = (-1)^l q^{-r l - 3 l (l-1)/2} for a = 3l + r, r in {1,2}; 0 if 3|a."""
import sys
from collections import defaultdict
exec(open('k3.py').read().split("for k in (1, 2, 3, 4):")[0])
def J(a):
    l, r = divmod(a, 3)
    if r == 0: return None
    return ((-1) ** (l % 2), -r * l - 3 * l * (l - 1) // 2)
def closed(k, N):
    F = [defaultdict(int) for _ in range(N + 1)]
    for i in range(-3 * N - 5, 3 * N + 6):
        for m in range(-3 * N - 10, 3 * N + 10):
            if (i >= 0 and k * m > i) or (i < 0 and k * m <= i):
                jj = J(2 + i - k * m)
                if jj is None: continue
                s, e = jj
                ex = m * (m - 1) // 2 + e
                if 0 <= ex <= N:
                    sign = (-1) ** (m % 2) * s * (-1 if i >= 0 else 1)
                    F[ex][i] += sign
    return F
for k in (1, 2, 3, 4):
    P = unit()
    for e in range(1, N + 1):
        P = times_factor(P, k, e); P = times_factor(P, -k, e); P = times_factor(P, 0, e)
    Fk = pmul(P, R)
    pre = defaultdict(int); [pre.__setitem__(i, 1) for i in range(k)]
    Fk = pmul(Fk, [pre] + [defaultdict(int) for _ in range(N)])
    C = closed(k, N)
    ok = all({a: v for a, v in Fk[e].items() if v} == {a: v for a, v in C[e].items() if v} for e in range(N + 1))
    print('k=%d closed form matches computed F_k up to q^%d: %s' % (k, N, ok))
