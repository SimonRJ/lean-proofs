"""Level-by-level construction of single-cell Stanton strings.
Go up the modified-rank levels. Open strings (length < 5) must be extended by a single-cell
rank+1 move; the remaining nodes start new strings. At each level solve an assignment
problem whose costs encode a fixed, canonical preference. Report the first failure."""
import sys, functools
import numpy as np
from scipy.optimize import linear_sum_assignment
sys.path.insert(0, '.')
from refine import partitions
from local_strings import mrank
from restricted_strings import moves

BIG = 10 ** 9

def build_graph(n):
    P = list(partitions(n)); idx = {l: i for i, l in enumerate(P)}
    R = [mrank(l, n) for l in P]
    up = {i: [] for i in range(len(P))}
    for i, l in enumerate(P):
        for lb, t in moves(l):
            j = idx[t]
            if R[j] == R[i] + 1: up[i].append((j, lb))
    # modified-rank extremes
    top = idx[(n,)]; bot = idx[(1,) * n]
    if n >= 2:
        for i, l in enumerate(P):
            if R[top] == R[i] + 1 and l == (n - 1, 1): up[i].append((top, ('X', 0)))
            if R[i] == R[bot] + 1 and l == (2,) + (1,) * (n - 2): up[bot].append((i, ('X', 0)))
    return P, R, up

def heights(P, up):
    @functools.lru_cache(None)
    def h(i):
        return 1 + max((h(j) for j, _ in up[i]), default=0)
    sys.setrecursionlimit(100000)
    return [h(i) - 1 for i in range(len(P))]   # number of further steps available

def edge_cost(lb, P_i, P_j, scheme):
    t, row = lb
    if scheme == 'flat': return 0
    if scheme == 'Ahigh_Bhigh':  # prefer A from the highest row, then B into the highest row
        return (0 if t == 'A' else 1) * 100 + row
    if scheme == 'Bfirst':
        return (0 if t == 'B' else 1) * 100 + row
    if scheme == 'lex':           # prefer lexicographically largest target
        return 0
    return 0

def run(n, scheme='Ahigh_Bhigh', m=5, verbose=False):
    P, R, up = build_graph(n)
    H = heights(P, up)
    levels = {}
    for i, r in enumerate(R): levels.setdefault(r, []).append(i)
    rs = sorted(levels)
    pos = {}; nxt = {}
    for i in levels[rs[0]]:
        if H[i] < m - 1: return f'fail at bottom level', None
        pos[i] = 0
    for r in rs[:-1]:
        ends = [i for i in levels[r] if pos[i] < m - 1]
        nodes = levels.get(r + 1, [])
        nstart = len(nodes) - len(ends)
        if nstart < 0: return f'fail: too many open strings at level {r}', None
        C = np.full((len(nodes), len(nodes)), float(BIG))
        colidx = {v: c for c, v in enumerate(nodes)}
        for a, i in enumerate(ends):
            need = m - 1 - (pos[i] + 1)
            for j, lb in up[i]:
                if j in colidx and H[j] >= need:
                    cst = edge_cost(lb, P[i], P[j], scheme)
                    if scheme == 'lex': cst = -nodes.index(j) * 0 + colidx[j]
                    C[a, colidx[j]] = cst
        for b in range(nstart):
            for c, v in enumerate(nodes):
                if H[v] >= m - 1: C[len(ends) + b, c] = 1000 + (0 if scheme != 'lex' else c)
        ri, ci = linear_sum_assignment(C)
        if C[ri, ci].max() >= BIG: return f'fail at level {r} -> {r+1}', None
        for a, c in zip(ri, ci):
            v = nodes[c]
            if a < len(ends):
                i = ends[a]; nxt[i] = v; pos[v] = pos[i] + 1
            else:
                pos[v] = 0
    if any(pos[i] < m - 1 and i not in nxt for i in range(len(P))): return 'fail: unfinished strings at the top', None
    # verify
    strings = [[i] for i in range(len(P)) if pos[i] == 0]
    for s in strings:
        while s[-1] in nxt: s.append(nxt[s[-1]])
        assert len(s) == m
    assert sum(map(len, strings)) == len(P)
    return 'ok (verified)', strings

if __name__ == '__main__':
    for scheme in ['Ahigh_Bhigh', 'Bfirst', 'flat', 'lex']:
        out = []
        for n in [4, 9, 14, 19, 24, 29, 34, 39]:
            st, _ = run(n, scheme)
            out.append(f'{n}:{st}')
            if not st.startswith('ok'): break
        print(scheme, ' | '.join(out), flush=True)
