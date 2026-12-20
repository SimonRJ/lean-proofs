"""What does the block + Glaisher + crystal pipeline leave?  Per Durfee size: fixed count,
residue counts, and the per-d excess sum_r (N_d(r) - min N_d(r)) of the fixed set, which no
within-d rule can beat; plus the families involved and their doubling M-values."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from glaisher_rule import full
from golden_groups import svec
m = int(sys.argv[1]); n = int(sys.argv[2])
cache = {}
fixed = [tuple(l) for l in partitions(n) if full(tuple(l), m, cache)[1] == 'fixed']
byd = defaultdict(list)
for l in fixed:
    d, s = svec(l); byd[d].append((l, s))
tot_ex = 0
for d in sorted(byd):
    N = Counter(rank(l) % m for l, s in byd[d])
    ex = sum(N[r] - min(N[x] for x in range(m)) for r in range(m))
    tot_ex += ex
    fams = Counter(tuple(s) for l, s in byd[d])
    print(f'd={d}: fixed {len(byd[d])}, residues {[N[r] for r in range(m)]}, within-d excess {ex}, families {len(fams)}')
    j = d // 2
    if len(fams) <= 12:
        for f, c in fams.most_common():
            Ms = [f[i - 1] + 2 * (f[2 * i - 1] % m) for i in range(j // 2 + 1, j + 1) if 2 * i <= d]
            print(f'     s={list(f)} count {c} doubling M {Ms}')
print(f'total fixed {len(fixed)}, sum of within-d excess {tot_ex}')
