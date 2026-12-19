"""Split H3 into definite part and cone part; test the zero conditions on each."""
import sys
from fractions import Fraction as Fr
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
def parts(N):
    D = defaultdict(lambda: defaultdict(int)); C = defaultdict(lambda: defaultdict(int))
    for t in range(0, 6 * N + 12):
        s, r = divmod(t, 3); sg = (-1) ** s; B = Fr(t * t - 1, 12)
        dd, cc = [], []
        if r == 0:
            sh = Fr(1, 6) + Fr(s, 2)
            for j in range(-3 * N, 3 * N): v = j + sh; dd.append((B + 3 * v * v, sg))
        elif r == 1:
            sh = Fr(s, 2) % 1; w = sh if sh > 0 else Fr(1)
            while w <= Fr(s, 2): cc.append((B - w * w, sg)); w += 1
            y = sh
            for _ in range(3 * N): dd.append((B + 3 * y * y, sg)); y += 1
        else:
            sh = Fr(s - 1, 2) % 1; w = sh if sh > 0 else Fr(1)
            while w <= Fr(s - 1, 2): cc.append((B - w * w, sg)); w += 1
            x = sh if sh > 0 else Fr(1)
            for _ in range(3 * N): dd.append((B + 3 * x * x, -sg)); x += 1
        for tgt, lst in ((D, dd), (C, cc)):
            for e, c in lst:
                if e <= N + 40:
                    for i in ({1 + t, 1 - t} if t else {1}): tgt[i][int(e)] += c
    return D, C
D, C = parts(N)
def evalz(h, a, shift):
    S = defaultdict(lambda: [0, 0, 0])
    for i, ser in h.items():
        for e, v in ser.items():
            E = 3 * e + shift * i
            if 0 <= E <= 3 * N: S[E][(a * i) % 3] += v
    return {E: (vec[0] - vec[2], vec[1] - vec[2]) for E, vec in S.items() if (vec[0] - vec[2], vec[1] - vec[2]) != (0, 0)}
for name, h in (('definite', D), ('cone', C)):
    r1 = evalz(h, 1, 0)
    print(name, 'part at z=omega: nonzero coefficients (first):', sorted(r1.items())[:4])
    for a in range(3):
        r2 = evalz(h, a, 1)
        print('   ', name, 'part at z=omega^%d q^(1/3):' % a, sorted(r2.items())[:3])
