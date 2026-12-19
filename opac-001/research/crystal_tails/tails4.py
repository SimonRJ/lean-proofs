import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys
from collections import Counter
sys.path.insert(0, HERE)
from tails2 import run
def check(m, dmax):
    tgt = {5: 4, 7: 5}[m]
    for d in range(1, dmax+1):
        _, groups = run(m, d)
        totmax = totpair = 0; rows = []
        for C in sorted(groups):
            if C % m != tgt: continue
            n = Counter(L % m for rs, hw, L, ks in groups[C])
            cls = Counter()
            for rs, hw, L, ks in groups[C]:
                for i in range(L % m): cls[(L - 1 - 2*i) % m] += 1
            mx = min(cls[k] for k in range(m))
            pair = sum(min(n[l], n[m-l]) for l in range(1, (m+1)//2))
            totmax += mx; totpair += pair
            if pair < mx: rows.append((C, [n[l] for l in range(1, m)], mx, pair))
        print('m', m, 'd', d, 'max cycles', totmax, 'by complementary tail pairs', totpair, 'short groups', rows)
check(int(sys.argv[1]), int(sys.argv[2]))
