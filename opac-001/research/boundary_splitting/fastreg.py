import sys, itertools
sys.path.insert(0, '/home/claude/work')
from star import *
from collections import defaultdict, Counter

def low_info(d):
    L2 = [p for p in range(d) if cand2(d, p)]
    L3 = [p for p in range(d) if cand3(d, p)]
    return L2, L3

def exc(m, c):
    return {(rp, rq, cp, cq) for rp in range(m-1) for rq in range(m-1)
            for cp in range(rp+1) for cq in range(rq+1)
            if not CMt(m, c, canon(m, c, rp + c*rq), (rq, cp, cq))}

def free_sizes(d):
    L2, L3 = low_info(d)
    low = set(L2) | set(L3)
    return [j+1 for j in range(d) if j not in low]

def regions_fast(m, d, Cmax=None):
    """All residual regions at Durfee size d: list of (rs, cs, C, rho).
    Lower coordinates have t = 0; all other t_j free (theorem)."""
    L2, L3 = low_info(d)
    E = {2: exc(m, 2), 3: exc(m, 3)}
    pairs = [(2, p, pq(2, p)) for p in L2] + [(3, p, pq(3, p)) for p in L3]
    out = []
    for rs in itertools.product(range(m-1), repeat=d):
        C = d*d + sum((j+1)*rs[j] for j in range(d))
        if Cmax is not None and C > Cmax: continue
        for cs in itertools.product(*[range(r+1) for r in rs]):
            if any((rs[p], rs[q], cs[p], cs[q]) not in E[c] for c, p, q in pairs):
                continue
            a = list(cs); b = [r - c for r, c in zip(rs, cs)]
            if crystalAtO(m, d, a, b): continue
            rho = sum(2*cs[j] - rs[j] for j in range(d)) % m
            out.append((rs, cs, C, rho))
    return out
