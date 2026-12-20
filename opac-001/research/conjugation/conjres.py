import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys
sys.path.insert(0, os.path.join(HERE, '..', 'boundary_splitting'))
from star import star_fixed, partitions, rank
def conj(l):
    return [sum(1 for x in l if x > i) for i in range(l[0])] if l else []
for m, ns in ((5, [24, 29, 34, 39]), (7, [19, 26, 33])):
    for n in ns:
        res = [l for l in partitions(n) if star_fixed(m, l)]
        S = set(tuple(l) for l in res)
        bad = sum(1 for l in res if tuple(conj(l)) not in S)
        byc = [0]*m
        for l in res: byc[rank(l) % m] += 1
        print(m, n, 'residual', len(res), 'not conj-closed', bad, 'by class', byc)
