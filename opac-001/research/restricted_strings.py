"""Single-cell Stanton strings under restricted move rules.
Moves raising the rank by exactly one with one cell:
  A(i): move the last cell of row i (i >= 2) to row 1 (row i must not vanish)
  B(j): move the singleton last row to row j (2 <= j < len)
Rules restrict which of these moves may be used as string edges."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from refine import partitions, rank
from local_strings import mrank

def moves(l):
    """All rank+1 single-cell moves of l, with labels."""
    l = list(l); ln = len(l); res = []
    for i in range(1, ln):  # source row index i (0-based), i >= 1
        nxt = l[i + 1] if i + 1 < ln else 0
        if l[i] > nxt and l[i] >= 2:
            m = l[:]; m[i] -= 1; m[0] += 1
            res.append((('A', i + 1), tuple(m)))
    if ln >= 3 and l[-1] == 1:
        for j in range(1, ln - 1):
            if l[j - 1] > l[j]:
                m = l[:-1]; m[j] += 1
                res.append((('B', j + 1), tuple(m)))
    return res

RULES = {
 'any': lambda l, mv: mv,
 'A_high': lambda l, mv: [x for x in mv if x[0][0] == 'B'] + [min((x for x in mv if x[0][0] == 'A'), key=lambda x: x[0][1], default=None)] if any(x[0][0]=='A' for x in mv) else mv,
}

def restrict(mv, a_pick=None, b_pick=None, prefer=None):
    A = [x for x in mv if x[0][0] == 'A']; B = [x for x in mv if x[0][0] == 'B']
    if a_pick == 'high' and A: A = [min(A, key=lambda x: x[0][1])]
    if a_pick == 'low' and A: A = [max(A, key=lambda x: x[0][1])]
    if b_pick == 'high' and B: B = [min(B, key=lambda x: x[0][1])]
    if b_pick == 'low' and B: B = [max(B, key=lambda x: x[0][1])]
    if prefer == 'A' and A: B = []
    if prefer == 'B' and B: A = []
    return A + B

def solve(n, a_pick=None, b_pick=None, prefer=None, tlimit=300, m=5):
    P = list(partitions(n)); idx = {l: i for i, l in enumerate(P)}
    R = [mrank(l, n) for l in P]
    mdl = cp_model.CpModel()
    pos = [[mdl.NewBoolVar('') for _ in range(m)] for _ in P]
    for i in range(len(P)): mdl.AddExactlyOne(pos[i])
    E = {}
    for i, l in enumerate(P):
        for lab, t in restrict(moves(l), a_pick, b_pick, prefer):
            j = idx[t]
            if R[j] == R[i] + 1: E[(i, j)] = mdl.NewBoolVar('')
    # modified-rank special cases: (n-1,1) -> (n) has rank n-3 -> n-2 under Mrank: single cell
    for i, l in enumerate(P):
        for j, t in enumerate(P):
            if (i, j) not in E and R[j] == R[i] + 1 and (t == (n,) or l == (1,) * n):
                if sum(abs(a - b) for a, b in zip(list(l) + [0] * n, list(t) + [0] * n)) == 2:
                    E[(i, j)] = mdl.NewBoolVar('')
    out = {i: [] for i in range(len(P))}; inn = {i: [] for i in range(len(P))}
    for (i, j), v in E.items(): out[i].append(v); inn[j].append(v)
    for i in range(len(P)):
        mdl.Add(sum(out[i]) == 1 - pos[i][m - 1]) if out[i] else mdl.Add(pos[i][m - 1] == 1)
        mdl.Add(sum(inn[i]) == 1 - pos[i][0]) if inn[i] else mdl.Add(pos[i][0] == 1)
    for (i, j), v in E.items():
        for k in range(m - 1): mdl.AddBoolOr([v.Not(), pos[i][k].Not(), pos[j][k + 1]])
        mdl.AddBoolOr([v.Not(), pos[i][m - 1].Not()])
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    return s.StatusName(st), len(E), len(P)

if __name__ == '__main__':
    configs = [dict(), dict(prefer='A'), dict(prefer='B'), dict(a_pick='high'), dict(a_pick='low'),
               dict(b_pick='high'), dict(b_pick='low'), dict(a_pick='high', b_pick='high'),
               dict(a_pick='low', b_pick='low'), dict(a_pick='high', b_pick='low'), dict(a_pick='low', b_pick='high')]
    for cfg in configs:
        res = []
        for n in [4, 9, 14, 19]:
            st, ne, npart = solve(n, tlimit=120, **cfg)
            res.append(f'{n}:{st[:4]}')
            if st == 'INFEASIBLE': break
        print(cfg, ' '.join(res), flush=True)
