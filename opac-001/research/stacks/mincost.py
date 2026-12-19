"""Minimum-cost perfect matchings between complementary ballot (tableau) partitions, cost =
number of cells that must move (|lambda symmetric-difference mu| / 2). Look for a rule."""
import sys
import numpy as np
from scipy.optimize import linear_sum_assignment
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tsym import tsyms
from collections import Counter
def cells(l): return {(i, j) for i, x in enumerate(l) for j in range(x)}
def dist(l1, l2):
    return len(cells(l1) ^ cells(l2)) // 2
m = int(sys.argv[1]); c1, c2 = int(sys.argv[2]), int(sys.argv[3]); ns = list(map(int, sys.argv[4:]))
for n in ns:
    T = tsyms(n)
    A = [t for t in T if t[0] % m == c1]; B = [t for t in T if t[0] % m == c2]
    M = np.array([[dist(a[4], b[4]) for b in B] for a in A])
    ri, ci = linear_sum_assignment(M)
    tot = M[ri, ci].sum()
    print('n=%d  %d pairs, total moved cells %d, cost histogram %s' % (n, len(A), tot, dict(sorted(Counter(M[ri, ci]).items()))))
    if n <= 19:
        for i, j in zip(ri, ci):
            a, b = A[i], B[j]
            print('   %-22s r=%2d d=%d  ->  %-22s r=%2d d=%d   cost %d' % (a[4], a[0], a[1], b[4], b[0], b[1], M[i, j]))
