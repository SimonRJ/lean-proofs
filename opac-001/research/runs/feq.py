"""Check for the closed form H3: (a) functional equation h_i = q^{i-4} h_{i-6} + q^{-1} c_i,
(b) zeros at z = omega (cube root of 1) and z = omega^a q^{1/3}."""
import sys, json
from fractions import Fraction as Fr
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
def H3coef(N):
    """h[i][e]: coefficient of z^i q^e (e may be up to N), as dict"""
    h = defaultdict(lambda: defaultdict(int))
    for t in range(0, 6 * N + 12):
        s, r = divmod(t, 3); sg = (-1) ** s; B = Fr(t * t - 1, 12)
        terms = []
        if r == 0:
            sh = Fr(1, 6) + Fr(s, 2)
            for j in range(-3 * N, 3 * N): v = j + sh; terms.append((B + 3 * v * v, sg))
        elif r == 1:
            sh = Fr(s, 2) % 1; w = sh if sh > 0 else Fr(1)
            while w <= Fr(s, 2): terms.append((B - w * w, sg)); w += 1
            y = sh
            for _ in range(3 * N): terms.append((B + 3 * y * y, sg)); y += 1
        else:
            sh = Fr(s - 1, 2) % 1; w = sh if sh > 0 else Fr(1)
            while w <= Fr(s - 1, 2): terms.append((B - w * w, sg)); w += 1
            x = sh if sh > 0 else Fr(1)
            for _ in range(3 * N): terms.append((B + 3 * x * x, -sg)); x += 1
        for e, c in terms:
            if e <= N + 40:
                for i in ({1 + t, 1 - t} if t else {1}):
                    h[i][int(e)] += c
    return h
h = H3coef(N)
# (a) functional equation:  h_i(q) = q^{i-4} h_{i-6}(q) + q^{-1} c_i, with
#   c_i = (-1)^m q^{m(m-1)/2} if i = 3m-3 ; -(-1)^m q^{m(m-1)/2+1} if i = 3m-1 ; 0 else
def c(i):
    out = defaultdict(int)
    if (i + 3) % 3 == 0:
        m = (i + 3) // 3; out[m * (m - 1) // 2 - 1] += (-1) ** (m % 2)
    elif (i + 1) % 3 == 0:
        m = (i + 1) // 3; out[m * (m - 1) // 2] -= (-1) ** (m % 2)
    return out
bad = 0
for i in range(-30, 31):
    lhs = h[i]; rhs = defaultdict(int)
    for e, v in h[i - 6].items(): rhs[e + i - 4] += v
    for e, v in c(i).items(): rhs[e] += v
    for e in range(-10, N + 1):
        if lhs.get(e, 0) != rhs.get(e, 0): bad += 1; break
print('(a) functional equation, i in [-30,30], up to q^%d: %s' % (N, 'OK' if bad == 0 else '%d failures' % bad))
# (b) zeros. Work with Q = q^(1/3): q^e -> Q^(3e). omega exponents mod 3 as vectors of length 3 mod (1+w+w^2).
def check_zero(a, shift):  # z = omega^a * Q^shift
    S = defaultdict(lambda: [0, 0, 0])
    for i, ser in h.items():
        for e, v in ser.items():
            E = 3 * e + shift * i
            if 0 <= E <= 3 * N:
                S[E][(a * i) % 3] += v
    nz = [E for E, vec in S.items() if (vec[0] - vec[2], vec[1] - vec[2]) != (0, 0)]
    return sorted(nz)[:5]
print('(b) H3(omega) = 0 up to q^%d? nonzero at Q-exponents:' % N, check_zero(1, 0))
for a in range(3):
    print('    H3(omega^%d q^(1/3)) = 0? nonzero at Q-exponents:' % a, check_zero(a, 1))
