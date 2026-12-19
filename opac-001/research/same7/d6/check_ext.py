import os
import sys, json, pickle
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim7 import *
NMAX = int(sys.argv[1])
fampts = set()
for F in FAMS: fampts |= fam_points(F, NMAX)[0]
keys6 = {x for c in json.load(open('./cycles7_d6.json')) for x in c}
FS = json.load(open('./fibfams.json'))
newpts = Counter(); cycles = []
for mem in FS:
    for p in range(NMAX // 28 + 1):
        pts = []
        for d, x, t in mem:
            tt = list(t) + [0] * (d - len(t)); tt[3] += p
            pts.append((x, tuple(tt)))
        n = size(pts[0][0], pts[0][1])
        if n > NMAX: break
        assert all(size(x, t) == n for x, t in pts)
        assert [rank7(x) for x, t in pts] == list(range(7))
        for x, t in pts: newpts[point(x, t)] += 1
assert max(newpts.values()) == 1, 'overlap among new families'
left = defaultdict(list); bad = 0
for d, x, t, n in residual_points(NMAX, 7):
    l = point(x, t)
    old = x in KEYS5 or x in keys6 or l in fampts or l in set(top7(n))
    if l in newpts:
        if old: bad += 1
        continue
    if not old: left[n].append((d, x, t))
print('new family points', len(newpts), 'overlapping old', bad)
for n in sorted(left): print(n, len(left[n]), dict(sorted(Counter(d for d, *_ in left[n]).items())))
