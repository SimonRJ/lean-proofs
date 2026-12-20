"""Functional equations F_k(zq) = (-1)^{k+1} z^{3-k^2} q^{1-k(k-1)/2} F_k(z) + (-1)^k z^{-k^2} q^{-k(k-1)/2} j(z^k;q)(1-q z^2),
checked for the closed forms H18 (k=1) and H20 (k=2) coefficientwise, plus zeros of H20 at z=-1, z=+-q^{1/2}."""
from collections import defaultdict
N = 70
def H18():
    h = defaultdict(lambda: defaultdict(lambda: 0))
    for n in range(0, 200):
        for j in range(0, n // 2 + 1):
            e = (n*n - 3*j*j + n - j) // 2
            if e <= N + 60:
                for a in (n - 3*j, 3*j - n): h[a][e] += (-1) ** (n + j)
        for j in range(1, n // 2 + 1):
            e = (n*n - 3*j*j + n + j) // 2
            if e <= N + 60:
                for a in (n - 3*j + 1, 3*j - n - 1): h[a][e] += (-1) ** (n + j)
    return h   # this is 2*H18
def H20():
    h = defaultdict(lambda: defaultdict(lambda: 0))
    for n in range(0, 200):
        for j in range(-(n // 2), n // 2 + 1):
            e = (n*n - 3*j*j + n - j) // 2
            if e <= N + 60:
                for a in (n + 1, -n): h[a][e] += (-1) ** (n + j)
    return h
def jcoef(k, a):   # [z^a] j(z^k;q)(1 - q z^2) as dict e->coef
    out = defaultdict(int)
    if a % k == 0:
        m = a // k; out[m*(m-1)//2] += (-1) ** (m % 2)
    if (a - 2) % k == 0:
        m = (a - 2) // k; out[m*(m-1)//2 + 1] -= (-1) ** (m % 2)
    return out
def check(h, k, scale):
    # coefficient of z^i:  h_i q^i = s1 * q^{c1} h_{i-(3-k^2)} + s2 * q^{c2} [z^{i+k^2}] j(z^k)(1-qz^2) * scale
    s1 = (-1) ** (k + 1); d1 = 3 - k*k; c1 = 1 - k*(k-1)//2
    s2 = (-1) ** k; d2 = -k*k; c2 = -k*(k-1)//2
    bad = 0
    for i in range(-25, 26):
        lhs = defaultdict(int)
        for e, v in h[i].items(): lhs[e + i] += v
        rhs = defaultdict(int)
        for e, v in h[i - d1].items(): rhs[e + c1] += s1 * v
        for e, v in jcoef(k, i - d2).items(): rhs[e + c2] += s2 * v * scale
        for e in range(-50, N):
            if lhs.get(e, 0) != rhs.get(e, 0): bad += 1; break
    return bad
print('H18 (doubled) satisfies the k=1 functional equation:', check(H18(), 1, 2) == 0)
print('H20 satisfies the k=2 functional equation:', check(H20(), 2, 1) == 0)
h20 = H20()
for zval, desc in ((-1, 'z=-1'),):
    tot = defaultdict(int)
    for a, ser in h20.items():
        for e, v in ser.items(): tot[e] += v * (zval ** (a % 2))
    print('H20(%s) = 0:' % desc, all(tot[e] == 0 for e in range(N)))
for eps in (1, -1):
    tot = defaultdict(int)   # z = eps q^{1/2}: use Q = q^{1/2}
    for a, ser in h20.items():
        for e, v in ser.items(): tot[2 * e + a] += v * (eps ** (a % 2))
    print('H20(%d q^(1/2)) = 0:' % eps, all(tot[E] == 0 for E in range(0, 2 * N)))
