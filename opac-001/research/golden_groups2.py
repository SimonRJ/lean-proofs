"""Layered Glaisher groups.  Layer 1: doubling pairs (i, 2i), i in (j/2, j], threshold M >= 5.
Layer 2 (only if no layer-1 group): tripling pairs (i, 3i), i in (j/3, j/2], 3i <= d, 3i not a
layer-1 coordinate 2i', threshold N = s_i + 3 r_{3i} >= 8  (F(y) P(y^3) has degree 7).
Check every group is equidistributed; count what is absorbed."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from crystal_rule import full_rule
from golden_groups import svec, group_key

def group_key2(d, s, m):
    g = group_key(d, s, m)
    if g is not None: return ('L1',) + g
    j = d // 2
    layer1_coords = {2 * i for i in range(j // 2 + 1, j + 1) if 2 * i <= d}
    for i in range(j // 3 + 1, j // 2 + 1):
        if 3 * i > d or 3 * i in layer1_coords: continue
        r3 = s[3 * i - 1] % m; t3 = s[3 * i - 1] // m
        N = s[i - 1] + 3 * r3
        if N >= 8:
            rest = tuple(x for k, x in enumerate(s) if k not in (i - 1, 3 * i - 1))
            return ('L2', d, i, N, t3, rest)
    return None

if __name__ == '__main__':
    m = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        P = list(partitions(n)); cache = {}
        fixed = [l for l in P if full_rule(l, m, cache)[1] == 'fixed']
        groups = defaultdict(Counter); lay = Counter()
        for l in fixed:
            d, s = svec(l)
            g = group_key2(d, s, m)
            if g is not None: groups[g][rank(l) % m] += 1; lay[g[0]] += 1
        bad = [g for g, c in groups.items() if len(set(c[r] for r in range(m))) > 1]
        absorbed = sum(lay.values())
        print(f'mod {m} n={n}: stage-2 fixed {len(fixed)}; layer1 {lay["L1"]}, layer2 {lay["L2"]} '
              f'({len(bad)} groups not equidistributed); remaining {len(fixed) - absorbed}', flush=True)
