"""After G* (+P*), bucket the fixed partitions by (d, complete blocks T, weight w), where
T = (t of every partner and every other coordinate) and w = sum_p i_p M_p + sum_k (k+1) r_k.
Super-groups in one bucket differ only by moves that keep the complete blocks (e.g. one part 3
<-> parts 1 + 2).  Report the excess left if each bucket were matched internally (stage 3c),
versus the per-Durfee floor."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
from handover_rules import encode
m = int(sys.argv[1]); usep = sys.argv[2] == 'P'; GS.LAYERS[:] = [2, 3]
for n in map(int, sys.argv[3:]):
    B = defaultdict(Counter); D = defaultdict(Counter); fixed = 0
    for l in partitions(n):
        l = tuple(sorted(l, reverse=True))
        kind = (GS.full2 if usep else GS.full)(l, m)[1]
        if kind != 'fixed': continue
        fixed += 1
        d, r, c, t = encode(l, m)
        s = [m * a + b for a, b in zip(t, r)]
        prs = GS.pairs_for(d, GS.LAYERS) if d >= 2 else []
        paired = {x for cm, i in prs for x in (i - 1, cm * i - 1)}
        others = [k for k in range(d) if k not in paired]
        T = tuple((cm, i, t[cm * i - 1]) for cm, i in prs) + tuple((k, t[k]) for k in others)
        w = sum(i * (s[i - 1] + cm * r[cm * i - 1]) for cm, i in prs) + sum((k + 1) * r[k] for k in others)
        B[(d, T, w)][rank(l) % m] += 1; D[d][rank(l) % m] += 1
    ex = lambda C: sum(C[x] - min(C[y] for y in range(m)) for x in range(m))
    bex = sum(ex(C) for C in B.values()); dex = sum(ex(C) for C in D.values())
    print(f'mod {m} n={n} ({"with" if usep else "without"} P*): fixed {fixed}; left after bucket matching {bex}; floor {dex}; buckets {len(B)}', flush=True)
