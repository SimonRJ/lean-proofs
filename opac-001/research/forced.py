"""Which single-cell string edges are forced (in every decomposition) or forbidden (in none)?"""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from refine import partitions
from local_strings import mrank
from restricted_strings import moves

def build(n, m=5):
    P = list(partitions(n)); idx = {l: i for i, l in enumerate(P)}
    R = [mrank(l, n) for l in P]
    mdl = cp_model.CpModel()
    pos = [[mdl.NewBoolVar('') for _ in range(m)] for _ in P]
    for i in range(len(P)): mdl.AddExactlyOne(pos[i])
    E = {}; lab = {}
    for i, l in enumerate(P):
        for lb, t in moves(l):
            j = idx[t]
            if R[j] == R[i] + 1: E[(i, j)] = mdl.NewBoolVar(''); lab[(i, j)] = lb
    for i, l in enumerate(P):
        for j, t in enumerate(P):
            if (i, j) not in E and R[j] == R[i] + 1 and (t == (n,) or l == (1,) * n):
                if sum(abs(a - b) for a, b in zip(list(l) + [0] * n, list(t) + [0] * n)) == 2:
                    E[(i, j)] = mdl.NewBoolVar(''); lab[(i, j)] = ('X', 0)
    out = {i: [] for i in range(len(P))}; inn = {i: [] for i in range(len(P))}
    for (i, j), v in E.items(): out[i].append(v); inn[j].append(v)
    for i in range(len(P)):
        mdl.Add(sum(out[i]) == 1 - pos[i][m - 1]) if out[i] else mdl.Add(pos[i][m - 1] == 1)
        mdl.Add(sum(inn[i]) == 1 - pos[i][0]) if inn[i] else mdl.Add(pos[i][0] == 1)
    for (i, j), v in E.items():
        for k in range(m - 1): mdl.AddBoolOr([v.Not(), pos[i][k].Not(), pos[j][k + 1]])
        mdl.AddBoolOr([v.Not(), pos[i][m - 1].Not()])
    return mdl, P, R, E, lab, pos

def feasible(mdl, assumptions):
    mdl.ClearAssumptions(); mdl.AddAssumptions(assumptions)
    s = cp_model.CpSolver(); s.parameters.num_workers = 2; s.parameters.max_time_in_seconds = 60
    return s.Solve(mdl) in (cp_model.OPTIMAL, cp_model.FEASIBLE)

if __name__ == '__main__':
    for n in [9, 14]:
        mdl, P, R, E, lab, pos = build(n)
        forced, forbidden, free = [], [], []
        for e, v in E.items():
            can1 = feasible(mdl, [v]); can0 = feasible(mdl, [v.Not()])
            (forced if not can0 else forbidden if not can1 else free).append(e)
        # positions forced?
        print(f'n={n}: edges {len(E)}  forced {len(forced)}  forbidden {len(forbidden)}  free {len(free)}')
        fmt = lambda l: ''.join(map(str, l)) if max(l) < 10 else str(l)
        if n == 9:
            for e in forced: print('   forced   ', fmt(P[e[0]]), '->', fmt(P[e[1]]), lab[e])
            for e in free: print('   free     ', fmt(P[e[0]]), '->', fmt(P[e[1]]), lab[e])
        # start positions forced
        starts = [i for i in range(len(P)) if not feasible(mdl, [pos[i][0].Not()])]
        print('   partitions forced to start a string:', [fmt(P[i]) for i in starts][:40])
