import os
import sys, json
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim7 import *
NMAX = int(sys.argv[1]); USE6 = len(sys.argv) > 2
fampts = set()
for F in FAMS: fampts |= fam_points(F, NMAX)[0]
keys6 = set()
if USE6:
    cyc6 = json.load(open('./cycles7_d6.json')); keys6 = {x for c in cyc6 for x in c}
pts = residual_points(NMAX, 6)
left = defaultdict(list)
for d, x, t, n in pts:
    if x in KEYS5 or x in keys6: continue
    l = point(x, t)
    if l in fampts or l in set(top7(n)): continue
    left[n].append((d, x, t, rank7(x)))
for n in sorted(left):
    print(n, len(left[n]), dict(sorted(Counter(d for d, *_ in left[n]).items())))
import pickle; pickle.dump(dict(left), open('./left_%d_%d.pkl' % (NMAX, USE6), 'wb'))
