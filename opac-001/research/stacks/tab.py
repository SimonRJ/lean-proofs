"""Check: highest-weight Durfee data of Durfee size d and rank r  <->  two-row semistandard
tableaux with entries in 1..d, shape (b + r, b), entry sum n - d^2  (RSK / Howe duality)."""
from functools import lru_cache
import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'boundary_splitting'))
from star import durfee_data, partitions
from collections import Counter

def ssyt2(d, a, b):
    """generating dict sum -> count of SSYT of shape (a, b), entries 1..d"""
    # columns: first b columns have two cells (x<y), remaining a-b single cells; rows weakly increase.
    res = Counter()
    def rec(col, top_prev, bot_prev, s):
        if col == a:
            res[s] += 1; return
        if col < b:
            for x in range(top_prev, d + 1):
                for y in range(max(x + 1, bot_prev), d + 1):
                    rec(col + 1, x, y, s + x + y)
        else:
            for x in range(top_prev, d + 1):
                rec(col + 1, x, 0, s + x)
    rec(0, 1, 1, 0)
    return res

def hw_counts(n, d):
    N = Counter()
    for l in partitions(n):
        dd, a, b = durfee_data(l)
        if dd == d: N[sum(a) - sum(b)] += 1
    return {r: N[r] - N[r + 2] for r in range(0, n + 1) if N[r] - N[r + 2]}

ok = True
for n in range(1, 24):
    for d in range(1, 5):
        if d * d > n: continue
        S = n - d * d
        tab = Counter()
        for r in range(0, S + 1):
            for b in range(0, S + 1):
                if r + 2 * b > S: break
                c = ssyt2(d, r + b, b).get(S, 0)
                if c: tab[r] += c
        hw = hw_counts(n, d)
        if dict(tab) != hw:
            ok = False; print('mismatch', n, d, dict(tab), hw)
print('all match' if ok else 'mismatches')
