"""How canonical is the complementary pairing of stage 2b?  Per leftover box, count strings by
L mod m; pairs between classes rho and m-rho are forced when both classes have exactly one
string. Report how many paired partitions sit in forced vs ambiguous situations."""
import sys
from collections import Counter
sys.path.insert(0, '.')
from family_residual import families
from crystal_strings import cg_lengths
m = int(sys.argv[1])
for n in map(int, sys.argv[2:]):
    forced = amb = 0; shapes = Counter()
    d = 1
    while d * d <= n:
        for s in families(n - d * d, d):
            lens = [(s.get(i, 0) % m) + 1 for i in range(1, d + 1)]
            if m in lens: continue
            S = cg_lengths([L for L in lens if L > 1]) if any(L > 1 for L in lens) else Counter({1: 1})
            cnt = Counter()
            for L, c in S.items():
                if L % m: cnt[L % m] += c
            for rho in range(1, (m + 1) // 2):
                A, B = cnt[rho], cnt[m - rho]
                p = min(A, B)
                if p == 0: continue
                if A == 1 and B == 1: forced += m       # one pair = m partitions
                else: amb += m * p; shapes[(A, B)] += 1
        d += 1
    print(f'mod {m} n={n}: paired partitions forced {forced}, ambiguous {amb}; ambiguous (A,B) shapes {dict(shapes.most_common(6))}', flush=True)
