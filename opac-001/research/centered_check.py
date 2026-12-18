"""Check that every piece left after starPerm + P** is a centred step-2 string
(residues -(L-1), -(L-3), ..., L-1 mod m) and that lengths L and m-L occur equally often."""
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
    cnt = Counter(); centred = True
    for bk, pieces in buckets.items():
        by = defaultdict(list)
        for pc in sorted(pieces): by[plen[(bk, pc)]].append(pc)
        used = set()
        for rho in range(1, m):
            if rho < m - rho:
                for a, b in zip(by[rho], by[m - rho]): used |= {a, b}
        for pc in pieces:
            if pc not in used:
                L = len(pieces[pc])
                want = sorted(set((L - 1 - 2 * i) % m for i in range(L)))
                got = sorted(rank(e) % m for e in pieces[pc])
                centred &= (got == want)
                cnt[L] += 1
    bal = all(cnt[L] == cnt[m - L] for L in range(1, m))
    print(f'n={n}: pieces {sum(cnt.values())}, centred {centred}, balanced {bal}', flush=True)
