"""Exact zeta_5 weights of reduced partitions, in Z[alpha], alpha = zeta + zeta^-1, alpha^2 = 1 - alpha.
W_d(q) = q^{d^2} prod_{i<=d} (1 + alpha q^i - alpha q^{2i} - q^{3i}).
Leftover identity: sum_d W_d(q) / (q^5;q^5)_d has zero q^{5k+4} coefficients."""
import sys
from functools import lru_cache

def mul(x, y):  # (a + b alpha)(c + d alpha) with alpha^2 = 1 - alpha
    a, b = x; c, d = y
    return (a * c + b * d, a * d + b * c - b * d)
def add(x, y): return (x[0] + y[0], x[1] + y[1])

def W(d, Nmax):
    poly = {d * d: (1, 0)}
    for i in range(1, d + 1):
        f = {0: (1, 0), i: (0, 1), 2 * i: (0, -1), 3 * i: (-1, 0)}
        new = {}
        for e1, c1 in poly.items():
            for e2, c2 in f.items():
                e = e1 + e2
                if e <= Nmax: new[e] = add(new.get(e, (0, 0)), mul(c1, c2))
        poly = {e: c for e, c in new.items() if c != (0, 0)}
    return poly

@lru_cache(None)
def p_le(m, d):
    if m == 0: return 1
    if d == 0 or m < 0: return 0
    return p_le(m, d - 1) + p_le(m - d, d)

if __name__ == '__main__':
    Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    Ws = {d: W(d, Nmax) for d in range(1, 12) if d * d <= Nmax}
    print('w(N, d) for N = 4 mod 5 (as a + b*alpha):')
    for N in range(4, Nmax + 1, 5):
        row = {d: Ws[d].get(N, (0, 0)) for d in Ws}
        row = {d: v for d, v in row.items() if v != (0, 0)}
        total = (0, 0)
        for m in range(0, N // 5 + 1):
            for d, Wd in Ws.items():
                c = Wd.get(N - 5 * m)
                if c: total = add(total, mul(c, (p_le(m, d), 0)))
        print(f'  N={N}: {row}   leftover identity total = {total}')
