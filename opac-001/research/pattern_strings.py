"""Single-cell strings whose move sequence has a fixed shape: all B-moves (shorten the first
column) before all A-moves (lengthen the first row), or the reverse. The two modified-rank
edges at the extremes count as either type."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from forced import build

def solve(n, order='BA', tlimit=600):
    mdl, P, R, E, lab, pos = build(n)
    has = [mdl.NewBoolVar('') for _ in P]   # 'second phase reached'
    first, second = ('B', 'A') if order == 'BA' else ('A', 'B')
    for i in range(len(P)): mdl.AddImplication(pos[i][0], has[i].Not())
    for (i, j), v in E.items():
        t = lab[(i, j)][0]
        if t == second:
            mdl.AddImplication(v, has[j])
        elif t == first:
            mdl.AddBoolOr([v.Not(), has[i].Not()])       # first-phase move only before phase 2
            mdl.AddBoolOr([v.Not(), has[j].Not()])
        else:  # X edge: neutral, carries the phase
            mdl.AddBoolOr([v.Not(), has[i].Not(), has[j]]); mdl.AddBoolOr([v.Not(), has[i], has[j].Not()])
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    return s.StatusName(st)

if __name__ == '__main__':
    for order in ['BA', 'AB']:
        res = []
        for n in [4, 9, 14, 19, 24]:
            st = solve(n, order, tlimit=300)
            res.append(f'{n}:{st}')
            if st == 'INFEASIBLE': break
        print(order, ' '.join(res), flush=True)
