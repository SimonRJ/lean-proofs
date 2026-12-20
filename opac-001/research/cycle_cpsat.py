"""Does a rank m-CYCLE (sigma^m = 1, rank +1 mod m) exist in which every partition moves at
most D cells? CP-SAT with orbit labels forcing every orbit to have length exactly m."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from refine import partitions, rank

def d(a, b):
    L = max(len(a), len(b)); a = list(a) + [0] * (L - len(a)); b = list(b) + [0] * (L - len(b))
    return sum(abs(x - y) for x, y in zip(a, b)) // 2

def solve(m, n, D, tlimit=600):
    P = list(partitions(n)); cls = [rank(l) % m for l in P]
    C = [[i for i in range(len(P)) if cls[i] == r] for r in range(m)]
    k = len(C[0]); idx0 = {u: t for t, u in enumerate(C[0])}
    mdl = cp_model.CpModel()
    E = {}
    for r in range(m):
        for x in C[r]:
            for y in C[(r + 1) % m]:
                if d(P[x], P[y]) <= D: E[(x, y)] = mdl.NewBoolVar('')
    out = {i: [] for i in range(len(P))}; inn = {i: [] for i in range(len(P))}
    for (x, y), v in E.items(): out[x].append(v); inn[y].append(v)
    for i in range(len(P)):
        if not out[i] or not inn[i]: return 'infeasible (isolated partition)'
        mdl.AddExactlyOne(out[i]); mdl.AddExactlyOne(inn[i])
    lab = [mdl.NewIntVar(0, k - 1, '') for _ in P]
    for u in C[0]: mdl.Add(lab[u] == idx0[u])
    for (x, y), v in E.items():
        if cls[y] != 0: mdl.Add(lab[y] == lab[x]).OnlyEnforceIf(v)
        else: mdl.Add(lab[x] == idx0[y]).OnlyEnforceIf(v)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    res = s.StatusName(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sig = {x: y for (x, y), v in E.items() if s.Value(v)}
        # verify
        for x in range(len(P)):
            y = x
            for _ in range(m): y = sig[y]
            assert y == x and (rank(P[sig[x]]) - rank(P[x]) - 1) % m == 0 and d(P[x], P[sig[x]]) <= D
        return res + ' (verified)', sig, P
    return res

if __name__ == '__main__':
    for m, n, D in [(5, 9, 2), (5, 9, 3), (5, 14, 3), (5, 19, 3), (7, 12, 4), (7, 19, 4)]:
        r = solve(m, n, D)
        print(f'm={m} n={n} D={D}:', r if isinstance(r, str) else r[0], flush=True)
