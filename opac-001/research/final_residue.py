"""List the partitions left by block + G* + crystal + P** (all within Durfee size)."""
import sys
from collections import defaultdict
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
import bucket_pair as BP
from handover_rules import encode
m = int(sys.argv[1]); GS.LAYERS[:] = [2, 3]
for n in map(int, sys.argv[2:]):
    P = [tuple(sorted(x, reverse=True)) for x in partitions(n)]
    fixed = [l for l in P if GS.full(l, m)[1] == 'fixed']
    buckets = defaultdict(lambda: defaultdict(list)); plen = {}
    for l in fixed:
        bk, pc, ln = BP.bucket_and_piece(l, m); buckets[bk][pc].append(l); plen[(bk, pc)] = ln
    left = []
    for bk, pieces in buckets.items():
        by = defaultdict(list)
        for pc in sorted(pieces): by[plen[(bk, pc)]].append(pc)
        used = set()
        for rho in range(1, m):
            if rho < m - rho:
                for a, b in zip(by[rho], by[m - rho]): used |= {a, b}
        for pc in pieces:
            if pc not in used: left += [(bk[0], rank(e) % m, e, bk) for e in pieces[pc]]
    left.sort()
    print(f'n={n}: {len(left)} left')
    for d, r, e, bk in left:
        print(f'   d{d} res{r} {list(e) if len(e) <= 14 else str(list(e[:8]))+"..."}  T={bk[1]} w={bk[2]}')
