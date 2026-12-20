"""Conjectured closed form of F_3 = (1+z+z^2)(z^3q)(z^-3q)(q) R(z;q), checked against computed data (k3_75.json)."""
import json
from fractions import Fraction as Fr
from collections import defaultdict
data = json.load(open('/tmp/hr/k3_75.json')); N = 75
def H3(N):
    out = defaultdict(lambda: defaultdict(int))   # out[t][e] = coefficient of z^{1+t} q^e
    for t in range(0, 6 * N):
        s, r = divmod(t, 3); sg = (-1) ** s; B = Fr(t * t - 1, 12)
        terms = []
        if r == 0:
            sh = Fr(1, 6) + Fr(s, 2)
            for j in range(-2 * N, 2 * N):
                v = j + sh; terms.append((B + 3 * v * v, sg))
        elif r == 1:
            sh = Fr(s, 2) % 1
            w = sh if sh > 0 else Fr(1)
            while w <= Fr(s, 2): terms.append((B - w * w, sg)); w += 1
            y = sh
            for _ in range(2 * N): terms.append((B + 3 * y * y, sg)); y += 1
        else:
            sh = Fr(s - 1, 2) % 1
            w = sh if sh > 0 else Fr(1)
            while w <= Fr(s - 1, 2): terms.append((B - w * w, sg)); w += 1
            x = sh if sh > 0 else Fr(1)
            for _ in range(2 * N): terms.append((B + 3 * x * x, -sg)); x += 1
        for e, c in terms:
            assert e.denominator == 1, (t, e)
            if 0 <= e <= N: out[t][int(e)] += c
    return out
H = H3(N)
bad = []
for t in range(0, 6 * N):
    got = {e: c for e, c in data.get(str(t), [])}
    want = {e: c for e, c in H[t].items() if c}
    if got != want: bad.append((t, sorted(set(got.items()) ^ set(want.items()))[:4]))
print('z-offsets t checked: 0..%d ; mismatching t: %d' % (6 * N - 1, len(bad)), bad[:5])
