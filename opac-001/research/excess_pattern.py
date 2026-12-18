"""Per-Durfee excess residue vectors (N_d(r) - min_r N_d(r)) of the partitions left by
block + Glaisher + crystal; these are what any cross-Durfee stage must match."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from glaisher_rule import full
from golden_groups import svec
m = int(sys.argv[1])
for n in map(int, sys.argv[2:]):
    cache = {}; N = defaultdict(Counter)
    for l in partitions(n):
        l = tuple(l)
        if full(l, m, cache)[1] == 'fixed':
            d, s = svec(l); N[d][rank(l) % m] += 1
    parts = []
    for d in sorted(N):
        mn = min(N[d][r] for r in range(m)); ex = [N[d][r] - mn for r in range(m)]
        if any(ex): parts.append(f'd{d}:{"".join(map(str, ex))}')
    print(f'mod {m} n={n}: ' + ' '.join(parts), flush=True)
