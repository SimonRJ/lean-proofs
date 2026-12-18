"""Single-cell Stanton strings with A-moves from the highest removable row (the only
restriction that stays feasible). Minimise the number of B-moves that do NOT go to the
highest acceptable row, and list the exceptions."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from refine import partitions
from local_strings import mrank
from restricted_strings import moves, restrict

def run(n, objective='b_high', tlimit=300, m=5, show=True):
    P = list(partitions(n)); idx = {l: i for i, l in enumerate(P)}
    R = [mrank(l, n) for l in P]
    mdl = cp_model.CpModel()
    pos = [[mdl.NewBoolVar('') for _ in range(m)] for _ in P]
    for i in range(len(P)): mdl.AddExactlyOne(pos[i])
    E = {}; lab = {}
    for i, l in enumerate(P):
        mv = moves(l)
        Bs = sorted([x for x in mv if x[0][0] == 'B'], key=lambda x: x[0][1])
        bhigh = Bs[0][0] if Bs else None
        for lb, t in restrict(mv, a_pick='high'):
            j = idx[t]
            if R[j] == R[i] + 1:
                E[(i, j)] = mdl.NewBoolVar(''); lab[(i, j)] = (lb, lb == bhigh)
    for i, l in enumerate(P):  # modified rank edges at the extremes
        for j, t in enumerate(P):
            if (i, j) not in E and R[j] == R[i] + 1 and (t == (n,) or l == (1,) * n):
                if sum(abs(a - b) for a, b in zip(list(l) + [0] * n, list(t) + [0] * n)) == 2:
                    E[(i, j)] = mdl.NewBoolVar(''); lab[(i, j)] = (('X', 0), True)
    out = {i: [] for i in range(len(P))}; inn = {i: [] for i in range(len(P))}
    for (i, j), v in E.items(): out[i].append(v); inn[j].append(v)
    for i in range(len(P)):
        mdl.Add(sum(out[i]) == 1 - pos[i][m - 1]) if out[i] else mdl.Add(pos[i][m - 1] == 1)
        mdl.Add(sum(inn[i]) == 1 - pos[i][0]) if inn[i] else mdl.Add(pos[i][0] == 1)
    for (i, j), v in E.items():
        for k in range(m - 1): mdl.AddBoolOr([v.Not(), pos[i][k].Not(), pos[j][k + 1]])
        mdl.AddBoolOr([v.Not(), pos[i][m - 1].Not()])
    bad = [v for e, v in E.items() if lab[e][0][0] == 'B' and not lab[e][1]]
    mdl.Minimize(sum(bad))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    used = [(P[i], P[j], lab[(i, j)]) for (i, j), v in E.items() if s.Value(v)]
    exc = [(a, b, l[0]) for a, b, l in used if l[0][0] == 'B' and not l[1]]
    print(f'n={n}: {s.StatusName(st)}  non-highest B moves: {len(exc)} of {sum(1 for u in used if u[2][0][0]=="B")} B moves, {len(used)} edges')
    if show:
        for a, b, l in exc: print('    ', a, '->', b, l)
    return s, P, E, pos

if __name__ == '__main__':
    for n in [9, 14, 19]:
        run(n, show=(n <= 14))
