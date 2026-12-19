import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys, time
from collections import Counter
sys.path.insert(0, HERE)
from tails2 import run
m, d = int(sys.argv[1]), int(sys.argv[2])
tgt = {5: 4, 7: 5}[m]
t = time.time()
out, groups = run(m, d, tgt)
print('m', m, 'd', d, 'tail stats', dict(out), 'time', round(time.time()-t))
totmax = totpair = 0
for C in sorted(groups):
    n = Counter(L % m for rs, hw, L, ks in groups[C])
    cls = Counter()
    for rs, hw, L, ks in groups[C]:
        for i in range(L % m): cls[(L - 1 - 2*i) % m] += 1
    mx = min(cls[k] for k in range(m))
    pair = sum(min(n[l], n[m-l]) for l in range(1, (m+1)//2))
    totmax += mx; totpair += pair
    print('  C', C, 'n_ell', [n[l] for l in range(1, m)], 'max', mx, 'pairs', pair)
print('total max', totmax, 'pairs', totpair)
