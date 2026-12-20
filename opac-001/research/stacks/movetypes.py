"""Classify the moves in minimum-cost matchings, in Durfee-symbol terms."""
import sys
import numpy as np
from scipy.optimize import linear_sum_assignment
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tsym import tsyms
from mincost import dist
from collections import Counter
def ms_diff(X, Y):
    cx, cy = Counter(X), Counter(Y)
    rem = sorted((cx - cy).elements()); add = sorted((cy - cx).elements())
    return tuple(rem), tuple(add)
m = int(sys.argv[1]); c1, c2 = int(sys.argv[2]), int(sys.argv[3]); n = int(sys.argv[4])
T = tsyms(n)
A = [t for t in T if t[0] % m == c1]; B = [t for t in T if t[0] % m == c2]
M = np.array([[dist(a[4], b[4]) for b in B] for a in A])
ri, ci = linear_sum_assignment(M)
kinds = Counter()
for i, j in zip(ri, ci):
    (r1, d1, t1, b1, l1), (r2, d2, t2, b2, l2) = A[i], B[j]
    if d1 == d2:
        tr, ta = ms_diff(t1, t2); br, ba = ms_diff(b1, b2)
        key = ('same d', 'top -%s +%s' % (list(tr), list(ta)), 'bot -%s +%s' % (list(br), list(ba)))
    else:
        key = ('d %d->%d' % (d1, d2),)
    kinds[key] += 1
for k, v in kinds.most_common(25): print(v, k)
