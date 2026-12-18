"""Glaisher golden groups (stage 3, first layer).
For Durfee size d put j = floor(d/2). For i in (j/2, j] the coordinates {i, 2i} are disjoint
for different i, and (identity) F(y) P(y^2) = 1 + a y - a y^3 - y^4, where F(y) = sum_s [s+1] y^s
and P(y) = sum_{r<=3} [r+1] y^r.  So with M = s_i + 2 r_{2i} >= 5 the families
(s_i, r_{2i}) = (M - 2r, r), r = 0..3 (all else fixed, t_{2i} fixed) have total value 0:
their stage-2 leftovers together are equidistributed.  Two parts i <-> one part 2i is the
move between them (Glaisher).  Group key: least such i.  We check equidistribution of every
group and count how many stage-2-fixed partitions the groups absorb."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import decompose, mults
from crystal_rule import full_rule

def svec(l):
    d, A, B = decompose(l)
    a = mults(A, d); b = mults(B, d)
    return d, [x + y for x, y in zip(a, b)]

def group_key(d, s, m):
    j = d // 2
    for i in range(j // 2 + 1, j + 1):
        if 2 * i > d: break
        r2 = s[2 * i - 1] % m; t2 = s[2 * i - 1] // m
        M = s[i - 1] + 2 * r2
        if M >= m or M == 2:
            rest = tuple(x for k, x in enumerate(s) if k not in (i - 1, 2 * i - 1))
            return (d, i, M, t2, rest)
    return None

if __name__ == '__main__':
    m = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        P = list(partitions(n)); cache = {}
        fixed = [l for l in P if full_rule(l, m, cache)[1] == 'fixed']
        groups = defaultdict(Counter)
        for l in fixed:
            d, s = svec(l)
            g = group_key(d, s, m)
            if g is not None: groups[g][rank(l) % m] += 1
        bad = [g for g, c in groups.items() if len(set(c[r] for r in range(m))) > 1]
        absorbed = sum(sum(c.values()) for c in groups.values())
        print(f'mod {m} n={n}: stage-2 fixed {len(fixed)}; in golden groups {absorbed} '
              f'({len(groups)} groups, {len(bad)} not equidistributed); remaining {len(fixed) - absorbed}', flush=True)
