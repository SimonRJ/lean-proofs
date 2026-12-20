"""Find linear forms L(n_0..n_4) mod 5 on the 5-core vector that are equidistributed on
partitions of 5k+4 (Garvan-Kim-Stanton type cranks), then test the joint distribution
with Dyson's rank mod 5."""
import sys, itertools
from collections import Counter
sys.path.insert(0, '.')
from refine import partitions, rank, core_vec

ns = [9, 14, 19, 24]
data = {n: [(rank(l) % 5, core_vec(l, 5)) for l in partitions(n)] for n in ns}
good = []
for c in itertools.product(range(5), repeat=4):      # L = c1 n1 + c2 n2 + c3 n3 + c4 n4 (n0 free by sum 0)
    if c == (0, 0, 0, 0): continue
    ok = True
    for n in ns:
        cnt = Counter((sum(ci * v[i + 1] for i, ci in enumerate(c))) % 5 for _, v in data[n])
        if len(cnt) != 5 or len(set(cnt.values())) != 1: ok = False; break
    if ok: good.append(c)
print('equidistributed linear core cranks (coefficients of n1..n4):', good[:12], '... total', len(good))
for c in good[:4]:
    for n in ns:
        joint = Counter((r, sum(ci * v[i + 1] for i, ci in enumerate(c)) % 5) for r, v in data[n])
        vals = sorted(set(joint.values()))
        print(f'  L={c} n={n}: joint (rank, crank) counts take values {vals[:6]}{"..." if len(vals)>6 else ""}  uniform={len(joint)==25 and len(vals)==1}')
