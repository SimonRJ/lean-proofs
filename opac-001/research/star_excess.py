"""Fixed set of block + G* (+ crystal): total vs the per-Durfee excess (the floor for any
Durfee-size-preserving rule)."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
from golden_groups import svec
m = int(sys.argv[1]); GS.LAYERS[:] = [int(x) for x in sys.argv[2].split(',')]
for n in map(int, sys.argv[3:]):
    N = defaultdict(Counter); tot = 0
    for l in partitions(n):
        l = tuple(sorted(l, reverse=True))
        if GS.full(l, m)[1] == 'fixed':
            d, s = svec(l); N[d][rank(l) % m] += 1; tot += 1
    ex = 0; parts = []
    for d in sorted(N):
        mn = min(N[d][r] for r in range(m)); e = [N[d][r] - mn for r in range(m)]; ex += sum(e)
        parts.append(f'd{d}:{sum(N[d].values())}/{sum(e)}')
    print(f'mod {m} n={n}: fixed {tot}, floor {ex}   (per d: fixed/excess) ' + ' '.join(parts), flush=True)
