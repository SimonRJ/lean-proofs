import os
"""Fibration families along the size-4 direction (t_3) covering the base slices S(40), S(47)."""
import sys, pickle, json
from collections import defaultdict, Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim7 import dec, rank7
L = pickle.load(open('./left_75_1.pkl', 'rb'))
def S(n):
    """base-slice points at size n: leftover points with t_3 = 0, or the T4 trio at t_3 = 1"""
    out = []
    for d, x, t, r in L.get(n, []):
        out.append((d, x, t, r))
    return out
fams = []
for n0 in (40, 47):
    pts = S(n0)
    # remove points that are e_3-shifts of an earlier base point (none for n0 <= 47)
    by = defaultdict(list)
    for d, x, t, r in pts: by[r].append((d, x, t))
    for r in by: by[r].sort()
    k = len(by[0]); assert all(len(by[r]) == k for r in range(7)), {r: len(v) for r, v in by.items()}
    for i in range(k):
        fams.append([by[r][i] for r in range(7)])
for F in fams: print(F)
json.dump(fams, open('./fibfams.json', 'w'))
