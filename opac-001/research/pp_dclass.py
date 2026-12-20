"""After bucket pairing (P**), pair the remaining pieces across the whole Durfee class
(canonical order: bucket, then piece): does 2-way complementary pairing reach the floor?"""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
import bucket_pair as BP
from golden_groups import svec
m = int(sys.argv[1]); GS.LAYERS[:] = [2, 3]
for n in map(int, sys.argv[2:]):
    P = [tuple(sorted(x, reverse=True)) for x in partitions(n)]
    fixed = [l for l in P if GS.full(l, m)[1] == 'fixed']
    buckets = defaultdict(lambda: defaultdict(list)); plen = {}
    for l in fixed:
        bk, pc, ln = BP.bucket_and_piece(l, m); buckets[bk][pc].append(l); plen[(bk, pc)] = ln
    rem = defaultdict(list)      # d -> list of (bucket, piece, len, elements) unpaired after P**
    for bk, pieces in buckets.items():
        by = defaultdict(list)
        for pc in sorted(pieces): by[plen[(bk, pc)]].append(pc)
        used = set()
        for rho in range(1, m):
            if rho < m - rho:
                for a, b in zip(by[rho], by[m - rho]): used |= {a, b}
        for pc in sorted(pieces):
            if pc not in used: rem[bk[0]].append((bk, pc, plen[(bk, pc)], pieces[pc]))
    left = 0
    for d, lst in rem.items():
        by = defaultdict(list)
        for it in sorted(lst, key=lambda z: (z[0], z[1])): by[it[2]].append(it)
        for rho in range(1, m):
            if rho < m - rho:
                k = min(len(by[rho]), len(by[m - rho]))
                by[rho] = by[rho][k:]; by[m - rho] = by[m - rho][k:]
        left += sum(len(it[3]) for v in by.values() for it in v)
    N = defaultdict(Counter)
    for l in P:
        d, s = svec(l); N[d][rank(l) % m] += 1
    floor = sum(sum(N[d][r] - min(N[d][x] for x in range(m)) for r in range(m)) for d in N)
    print(f'mod {m} n={n}: after class-wide pairing {left}, floor {floor}', flush=True)
