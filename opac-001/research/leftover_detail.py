"""Print the leftover pieces (after starPerm + P**) with their partitions and Durfee data."""
import sys
from collections import defaultdict
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
import bucket_pair as BP
m = int(sys.argv[1]); GS.LAYERS[:] = [2, 3]

def durfee_data(l):
    d = sum(1 for i, x in enumerate(l) if x >= i + 1)
    a = [0] * d; b = [0] * d
    for i in range(d):
        nxt = l[i + 1] if i + 1 < d else d
        # columns of height i+1 beyond the square: l[i] - l[i+1] for rows within square
    arm = [l[i] - d for i in range(d)]
    for i in range(d):
        a[i] = arm[i] - (arm[i + 1] if i + 1 < d else 0)
    for x in l[d:]:
        b[x - 1] += 1
    return d, a, b

for n in map(int, sys.argv[2:]):
    P = [tuple(sorted(x, reverse=True)) for x in partitions(n)]
    fixed = [l for l in P if GS.full(l, m)[1] == 'fixed']
    buckets = defaultdict(lambda: defaultdict(list)); plen = {}
    for l in fixed:
        bk, pc, ln = BP.bucket_and_piece(l, m); buckets[bk][pc].append(l); plen[(bk, pc)] = ln
    print(f'=== n={n}: starPerm fixed {len(fixed)}')
    for bk, pieces in sorted(buckets.items()):
        by = defaultdict(list)
        for pc in sorted(pieces): by[plen[(bk, pc)]].append(pc)
        used = set()
        for rho in range(1, m):
            if rho < m - rho:
                for a, b in zip(by[rho], by[m - rho]): used |= {a, b}
        for pc in pieces:
            if pc not in used:
                els = sorted(pieces[pc], key=lambda l: rank(l) % m)
                print(f' piece len {len(els)}:')
                for l in els:
                    d, a, b = durfee_data(l)
                    print(f'    res {rank(l) % m}  d={d} a={a} b={b}  {list(l)}')
