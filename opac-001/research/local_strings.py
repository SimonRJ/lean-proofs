"""Can the partitions of n be split into Stanton strings (5 partitions with modified ranks
r, r+1, ..., r+4) where consecutive members differ by moving at most D cells?
CP-SAT model; every solution is re-verified."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from refine import partitions, rank

def mrank(l, n):
    r = rank(l)
    if n >= 2 and l == (n,): return n - 2
    if n >= 2 and l == (1,) * n: return 2 - n
    return r

def d(a, b):
    L = max(len(a), len(b)); a = list(a) + [0] * (L - len(a)); b = list(b) + [0] * (L - len(b))
    return sum(abs(x - y) for x, y in zip(a, b)) // 2

def solve(n, D, m=5, tlimit=300, extra=None):
    P = list(partitions(n)); R = [mrank(l, n) for l in P]
    byr = {}
    for i, r in enumerate(R): byr.setdefault(r, []).append(i)
    mdl = cp_model.CpModel()
    pos = [[mdl.NewBoolVar('') for _ in range(m)] for _ in P]
    for i in range(len(P)): mdl.AddExactlyOne(pos[i])
    E = {}
    for i, l in enumerate(P):
        for j in byr.get(R[i] + 1, []):
            if d(l, P[j]) <= D: E[(i, j)] = mdl.NewBoolVar('')
    out = {i: [] for i in range(len(P))}; inn = {i: [] for i in range(len(P))}
    for (i, j), v in E.items(): out[i].append(v); inn[j].append(v)
    for i in range(len(P)):
        mdl.Add(sum(out[i]) == 1 - pos[i][m - 1]) if out[i] else mdl.Add(pos[i][m - 1] == 1)
        mdl.Add(sum(inn[i]) == 1 - pos[i][0]) if inn[i] else mdl.Add(pos[i][0] == 1)
    for (i, j), v in E.items():
        for k in range(m - 1):
            mdl.AddImplication(pos[i][k], pos[j][k + 1]).OnlyEnforceIf(v) if False else \
                mdl.AddBoolOr([v.Not(), pos[i][k].Not(), pos[j][k + 1]])
        mdl.AddBoolOr([v.Not(), pos[i][m - 1].Not()])
    if extra: extra(mdl, P, E, pos)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return s.StatusName(st), None
    nxt = {i: j for (i, j), v in E.items() if s.Value(v)}
    strings = []
    for i in range(len(P)):
        if s.Value(pos[i][0]):
            st_ = [i]
            while st_[-1] in nxt: st_.append(nxt[st_[-1]])
            assert len(st_) == m
            for a, b in zip(st_, st_[1:]): assert R[b] == R[a] + 1 and d(P[a], P[b]) <= D
            strings.append([P[k] for k in st_])
    assert sum(len(x) for x in strings) == len(P)
    return 'FOUND (verified)', strings

if __name__ == '__main__':
    for n, D in [(4, 1), (9, 1), (14, 1), (19, 1), (24, 1)]:
        st, S = solve(n, D)
        print(f'n={n} D={D}: {st}', flush=True)
        if S and n <= 9:
            for x in S: print('   ', ' -> '.join(''.join(map(str, l)) if max(l) < 10 else str(l) for l in x))
