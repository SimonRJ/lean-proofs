"""Exact check of the orbit cancellation for all residue classes of (n, j) mod 10 (sign needs n+j mod 2,
zeta-exponents need mod 5): for every lattice point P in the A- or B-region with exponent = 0 mod 5,
the orbit {P, psi P} (resp. phi) contributes zero to (1+z)H18 - H20 in Z[z]/(z^5-1)."""
from collections import Counter
def EA(n, j): return (n*n - 3*j*j + n - j) // 2
def EB(n, j): return (n*n - 3*j*j + n + j) // 2
def psi(n, j): return (2*n - 3*j, n - 2*j)
def phi(n, j): return (2*n - 3*j + 1, n - 2*j + 1)
def contribA(n, j):   # (1+z)/2*(A-term) - (C-term) at point (n,j), times 2: as Counter of exponents mod 5 with signs
    s = (-1) ** (n + j); c = Counter()
    for e in ((n - 3*j) % 5, (3*j - n) % 5):
        c[e] += s; c[(e + 1) % 5] += s          # (1+z) * z^e
    for e in ((n + 1) % 5, (-n) % 5): c[e] -= 2 * s
    return c
def contribB(n, j):
    s = (-1) ** (n + j); c = Counter()
    for e in ((n - 3*j + 1) % 5, (3*j - n - 1) % 5):
        c[e] += s; c[(e + 1) % 5] += s
    for e in ((n + 1) % 5, (-n) % 5): c[e] -= 2 * s   # C(n,-j): sign (-1)^{n-j} = (-1)^{n+j}
    return c
bad = 0; checked = 0
for n in range(0, 400):
    for j in range(0, n // 2 + 1):
        if EA(n, j) % 5 == 0:
            q = psi(n, j); assert 0 <= q[1] <= q[0] // 2 and EA(*q) == EA(n, j) and psi(*q) == (n, j)
            tot = contribA(n, j) + Counter() ; tot.update(contribA(*q)) if q != (n, j) else None
            if q == (n, j): tot = contribA(n, j)
            else:
                tot = Counter(); 
                for k, v in contribA(n, j).items(): tot[k] += v
                for k, v in contribA(*q).items(): tot[k] += v
            checked += 1
            if any(v for v in tot.values()): bad += 1
    for j in range(1, n // 2 + 1):
        if EB(n, j) % 5 == 0:
            q = phi(n, j); assert 1 <= q[1] <= q[0] // 2 and EB(*q) == EB(n, j) and phi(*q) == (n, j)
            tot = Counter()
            for k, v in contribB(n, j).items(): tot[k] += v
            if q != (n, j):
                for k, v in contribB(*q).items(): tot[k] += v
            checked += 1
            if any(v for v in tot.values()): bad += 1
print('orbits checked (n < 400):', checked, ' non-cancelling:', bad)
# and the A/C, B/C orbits at exponents NOT divisible by 5 do NOT cancel in general:
nc = sum(1 for n in range(60) for j in range(n//2+1) if EA(n,j) % 5 and any(v for v in (contribA(n,j)+contribA(*psi(n,j))).values()))
print('for comparison, non-cancelling A-orbits at exponents not divisible by 5 (n<60):', nc)
