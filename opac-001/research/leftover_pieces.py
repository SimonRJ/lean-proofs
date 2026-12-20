"""Lengths and Durfee sizes of the pieces left after starPerm + P** (bucket pairing)."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
import bucket_pair as BP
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
            if pc not in used:
                res = sorted(rank(e) % m for e in pieces[pc])
                left.append((bk[0], len(pieces[pc]), tuple(res)))
    left.sort()
    cnt = Counter(ln for _, ln, _ in left)
    print(f'n={n}: pieces {len(left)}, by length {dict(sorted(cnt.items()))}')
    print('    ', [(d, ln, r) for d, ln, r in left])
