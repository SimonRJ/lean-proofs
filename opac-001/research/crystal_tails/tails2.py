import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys, itertools
from collections import defaultdict, Counter
sys.path.insert(0, os.path.join(HERE, '..', 'boundary_splitting'))
sys.path.insert(0, HERE)
from star import *
from tails import low_info, exc

def e_op(o, rs, cs):
    """Raise: rightmost uncancelled '-' in the reduced signature (order o). None if E=0."""
    stack = []  # uncancelled '+' positions (factor ids)
    minus = []  # uncancelled '-' factor ids
    for j in o:
        x, y = rs[j] - cs[j], cs[j]
        for _ in range(x):
            if stack: stack.pop()
            else: minus.append(j)
        for _ in range(y):
            stack.append(j)
    if not minus: return None
    j = minus[-1]
    cs = list(cs); cs[j] += 1
    return tuple(cs)

def run(m, d, residue=None):
    L2, L3 = low_info(d)
    E = {2: exc(m, 2), 3: exc(m, 3)}
    pairs = [(2, p, pq(2, p)) for p in L2] + [(3, p, pq(3, p)) for p in L3]
    o = starOrd(d)
    out = Counter()
    groups = defaultdict(list)
    for rs in itertools.product(range(m-1), repeat=d):
        C = d*d + sum((j+1)*rs[j] for j in range(d))
        if residue is not None and C % m != residue: continue
        strings = defaultdict(list)
        for cs in itertools.product(*[range(r+1) for r in rs]):
            top = cs; k = 0
            while True:
                nx = e_op(o, rs, top)
                if nx is None: break
                top = nx; k += 1
            strings[top].append((k, cs))
        for hw, lst in strings.items():
            L = len(lst); l = L % m
            tail = [cs for k, cs in lst if k < l]
            res = [cs for cs in tail if all((rs[p], rs[q], cs[p], cs[q]) in E[c] for c, p, q in pairs)]
            if l == 0: continue
            if len(res) == l: out['whole'] += 1
            elif len(res) == 0: out['killed'] += 1
            else: out['partial'] += 1
            if res:
                ks = sorted(k for k, cs in lst if cs in res)
                groups[C].append((rs, hw, L, ks))
    return out, groups

if __name__ == '__main__':
    m = int(sys.argv[1]); dmax = int(sys.argv[2])
    for d in range(1, dmax+1):
        out, groups = run(m, d)
        print('m', m, 'd', d, dict(out))
