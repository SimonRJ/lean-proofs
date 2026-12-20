"""Single-cell Stanton strings that are closed under conjugation: if a string is used, its
conjugate (reversed) is also a string. Then the induced cycle sigma satisfies
c sigma c = sigma^-1, a D5 (resp. D7) action like Garvan-Kim-Stanton's."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from forced import build

def conj(l):
    return tuple(sum(1 for x in l if x > i) for i in range(l[0])) if l else ()

def solve(n, m=5, tlimit=600, crank_all=False, return_strings=False):
    mdl, P, R, E, lab, pos = build(n, m)
    idx = {l: i for i, l in enumerate(P)}
    c = [idx[conj(l)] for l in P]
    for (i, j), v in E.items():
        w = E.get((c[j], c[i]))
        if w is None: mdl.Add(v == 0)
        else: mdl.Add(v == w)
    for i in range(len(P)):
        for k in range(m): mdl.Add(pos[i][k] == pos[c[i]][m - 1 - k])
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    if return_strings:
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return s.StatusName(st), None
        nxt = {i: j for (i, j), v in E.items() if s.Value(v)}
        S = []
        for i in range(len(P)):
            if s.Value(pos[i][0]):
                ch = [i]
                while ch[-1] in nxt: ch.append(nxt[ch[-1]])
                assert len(ch) == m
                S.append([P[k] for k in ch])
        # independent verification
        from local_strings import mrank, d
        flat = sorted(l for st_ in S for l in st_); assert flat == sorted(P)
        SS = set(tuple(x) for x in S)
        for st_ in S:
            for a, b in zip(st_, st_[1:]): assert mrank(b, n) == mrank(a, n) + 1 and d(a, b) == 1
            assert tuple(conj(l) for l in reversed(st_)) in SS
        return s.StatusName(st) + ' (verified)', S
    return s.StatusName(st)

if __name__ == '__main__':
    for m, ns in [(5, [4, 9, 14, 19, 24]), (7, [5, 12, 19])]:
        res = []
        for n in ns:
            st = solve(n, m, tlimit=400)
            res.append(f'{n}:{st}')
            if st == 'INFEASIBLE': break
        print(f'mod {m}:', ' '.join(res), flush=True)
