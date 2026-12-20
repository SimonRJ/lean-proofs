"""Mod 7 elimination with F1=H18, F2=H20, F3=H3 (closed forms).  Q(zeta7) as rational vectors of length 7 mod Phi7."""
import sys
from fractions import Fraction as Fr
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 90
P = 7
def norm(a): return tuple(Fr(x) - Fr(a[P-1]) for x in a)
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sc(a, s): return tuple(s * x for x in a)
def mul(a, b):
    c = [Fr(0)] * P
    for i in range(P):
        if a[i]:
            for j in range(P):
                if b[j]: c[(i + j) % P] += a[i] * b[j]
    return norm(c)
def zp(k): v = [Fr(0)] * P; v[k % P] = Fr(1); return norm(v)
ZERO = norm([0] * P); ONE = zp(0)
def inv(a):
    # solve a*x = 1 in the 6-dim basis 1..z^5 (coefficient of z^6 is 0 after norm)
    import itertools
    M = [[Fr(0)] * 6 for _ in range(6)]
    for j in range(6):
        col = mul(a, zp(j))
        for i in range(6): M[i][j] = col[i]
    b = [Fr(1)] + [Fr(0)] * 5
    # gaussian elimination
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(6):
        p = next(r for r in range(c, 6) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(6):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    x = [A[i][6] for i in range(6)] + [Fr(0)]
    return norm(x)
# coefficients of S0, S2, S3 in j(zeta^k;q)
u = {k: add(ONE, sc(zp(k), -1)) for k in (1, 2, 3)}
v = {k: add(zp(2 * k), sc(zp(-k), -1)) for k in (1, 2, 3)}
w = {k: add(zp(3 * k), sc(zp(-2 * k), -1)) for k in (1, 2, 3)}
def solve_keep(keep):
    # alpha3 = 1; kill the two other components
    comps = {'S0': u, 'S2': v, 'S3': w}
    kill = [c for c in comps if c != keep]
    X, Y = comps[kill[0]], comps[kill[1]]
    # a1 X1 + a2 X2 = -X3 ; a1 Y1 + a2 Y2 = -Y3
    det = add(mul(X[1], Y[2]), sc(mul(X[2], Y[1]), -1)); di = inv(det)
    a1 = mul(add(mul(sc(X[3], -1), Y[2]), sc(mul(X[2], sc(Y[3], -1)), -1)), di)
    a2 = mul(add(mul(X[1], sc(Y[3], -1)), sc(mul(sc(X[3], -1), Y[1]), -1)), di)
    return {1: a1, 2: a2, 3: ONE}
# closed-form series: dict e -> Q(zeta) value, as functions of zeta-exponent lists
def series_H18():
    S = defaultdict(lambda: ZERO)
    for n in range(0, 200):
        for j in range(0, n // 2 + 1):
            e = (n * n - 3 * j * j + n - j) // 2
            if e <= N: S[e] = add(S[e], sc(add(zp(n - 3 * j), zp(3 * j - n)), Fr((-1) ** (n + j), 2)))
        for j in range(1, n // 2 + 1):
            e = (n * n - 3 * j * j + n + j) // 2
            if e <= N: S[e] = add(S[e], sc(add(zp(n - 3 * j + 1), zp(3 * j - n - 1)), Fr((-1) ** (n + j), 2)))
    return S
def series_H20():
    S = defaultdict(lambda: ZERO)
    for n in range(0, 200):
        for j in range(-(n // 2), n // 2 + 1):
            e = (n * n - 3 * j * j + n - j) // 2
            if e <= N: S[e] = add(S[e], sc(add(zp(n + 1), zp(-n)), (-1) ** (n + j)))
    return S
def series_H3():
    S = defaultdict(lambda: ZERO)
    for t in range(0, 6 * N + 6):
        s, r = divmod(t, 3); sg = (-1) ** s; B = Fr(t * t - 1, 12)
        mono = zp(1) if t == 0 else add(zp(1 + t), zp(1 - t))
        terms = []
        if r == 0:
            sh = Fr(1, 6) + Fr(s, 2)
            for j in range(-2 * N, 2 * N): vv = j + sh; terms.append((B + 3 * vv * vv, sg))
        elif r == 1:
            sh = Fr(s, 2) % 1; ww = sh if sh > 0 else Fr(1)
            while ww <= Fr(s, 2): terms.append((B - ww * ww, sg)); ww += 1
            y = sh
            for _ in range(2 * N): terms.append((B + 3 * y * y, sg)); y += 1
        else:
            sh = Fr(s - 1, 2) % 1; ww = sh if sh > 0 else Fr(1)
            while ww <= Fr(s - 1, 2): terms.append((B - ww * ww, sg)); ww += 1
            x = sh if sh > 0 else Fr(1)
            for _ in range(2 * N): terms.append((B + 3 * x * x, -sg)); x += 1
        for e, c in terms:
            if 0 <= e <= N: S[int(e)] = add(S[int(e)], sc(mono, c))
    return S
H = {1: series_H18(), 2: series_H20(), 3: series_H3()}
one_minus_z = add(ONE, sc(zp(1), -1))
for keep, res in (('S0', 5), ('S2', 6), ('S3', 1)):
    al = solve_keep(keep)
    G = defaultdict(lambda: ZERO)
    for k in (1, 2, 3):
        f = mul(al[k], one_minus_z)
        for e, val in H[k].items(): G[e] = add(G[e], mul(f, val))
    nz = [e for e in range(res, N + 1, 7) if any(G[e])]
    allres = {r: sum(1 for e in range(r, N + 1, 7) if any(G[e])) for r in range(7)}
    print('keep %s: residue %d nonzero at %s ; nonzero counts by residue %s' % (keep, res, nz[:8], allres))
def show(a): return '[' + ', '.join(str(x) for x in a[:6]) + ']'
for keep, res in (('S0', 5), ('S2', 6), ('S3', 1)):
    al = solve_keep(keep)
    print('keep', keep, ' alpha1 =', show(al[1]), ' alpha2 =', show(al[2]), ' (alpha3 = 1; basis 1,z,..,z^5)')
keep, res = 'S3', 1
al = solve_keep(keep)
for e in range(res, 40, 7):
    parts = {k: mul(mul(al[k], one_minus_z), H[k][e]) for k in (1, 2, 3)}
    print('e=%d' % e, {k: show(p) for k, p in parts.items()})
print('--- proportionality of the residue-1 parts ---')
U = {k: [H[k][e] for e in range(1, N + 1, 7)] for k in (1, 2, 3)}
def ratio_series(A, B):
    # find c with A = c*B termwise, if it exists
    c = None
    for a, b in zip(A, B):
        if any(b):
            cc = mul(a, inv(b))
            if c is None: c = cc
            elif cc != c: return None
        elif any(a): return None
    return c
for (a, b) in ((2, 1), (3, 1), (3, 2)):
    r = ratio_series(U[a], U[b])
    print('U71(H%d) / U71(H%d) constant?' % (a, b), 'yes: ' + show(r) if r else 'no')
for k in (1, 2, 3):
    print('U71(H%d) first terms:' % k, [show(x) for x in U[k][:5]])
print('--- is U71(H3) = a U71(H1) + b U71(H2) with constants a, b? ---')
idx = [i for i in range(len(U[1])) if any(U[1][i]) or any(U[2][i])]
# solve with two independent exponents
import itertools
found = None
for i1, i2 in itertools.combinations(idx, 2):
    d = add(mul(U[1][i1], U[2][i2]), sc(mul(U[1][i2], U[2][i1]), -1))
    if any(d):
        di = inv(d)
        a = mul(add(mul(U[3][i1], U[2][i2]), sc(mul(U[3][i2], U[2][i1]), -1)), di)
        b = mul(add(mul(U[1][i1], U[3][i2]), sc(mul(U[1][i2], U[3][i1]), -1)), di)
        found = (a, b); break
a, b = found
ok = all(add(add(mul(a, U[1][i]), mul(b, U[2][i])), sc(U[3][i], -1)) == ZERO for i in range(len(U[1])))
print('a =', show(a), ' b =', show(b), ' holds for all exponents up to q^%d:' % N, ok)
