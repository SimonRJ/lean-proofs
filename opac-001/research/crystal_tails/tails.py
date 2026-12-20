# Step 3 experiment: structure of same-size residual regions as crystal-string tails.
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys, itertools
from collections import defaultdict, Counter
sys.path.insert(0, os.path.join(HERE, '..', 'boundary_splitting'))
from star import *

def low_info(d):
    return [p for p in range(d) if cand2(d, p)], [p for p in range(d) if cand3(d, p)]

def exc(m, c):
    return {(rp, rq, cp, cq) for rp in range(m-1) for rq in range(m-1)
            for cp in range(rp+1) for cq in range(rq+1)
            if not CMt(m, c, canon(m, c, rp + c*rq), (rq, cp, cq))}

def EF(m, d, cs, rs):
    o = starOrd(d)
    return scan([rs[j] for j in o], [cs[j] for j in o])

def analyse(m, d):
    L2, L3 = low_info(d)
    E = {2: exc(m, 2), 3: exc(m, 3)}
    pairs = [(2, p, pq(2, p)) for p in L2] + [(3, p, pq(3, p)) for p in L3]
    o = starOrd(d)
    groups = defaultdict(list)   # C -> list of tail records
    stats = Counter()
    for rs in itertools.product(range(m-1), repeat=d):
        C = d*d + sum((j+1)*rs[j] for j in range(d))
        # strings of B(rs): highest weight elements have E == 0
        elems = list(itertools.product(*[range(r+1) for r in rs]))
        info = {}
        for cs in elems:
            e, f = EF(m, d, cs, rs)
            glai_ok = all((rs[p], rs[q], cs[p], cs[q]) in E[c] for c, p, q in pairs)
            info[cs] = (e, f, glai_ok)
        # group into strings: apply e-operator implicitly by grouping on (string id) = hw element.
        # Without implementing e/f, identify strings by (L, weight) multiplicities only:
        # residual elements: crystal tail and glaisher-unmoved
        for cs, (e, f, g) in info.items():
            L = e + f + 1
            tail = f >= m * (L // m)
            w = sum(2*cs[j] - rs[j] for j in range(d))
            if tail and g:
                groups[C].append((rs, cs, L, f, w % m))
                stats['res'] += 1
            if tail and not g:
                stats['tail_but_glaisher_moved'] += 1
    return groups, stats

if __name__ == '__main__':
    m = int(sys.argv[1]); dmax = int(sys.argv[2])
    for d in range(1, dmax+1):
        groups, stats = analyse(m, d)
        print('m', m, 'd', d, dict(stats), 'groups', len(groups))
