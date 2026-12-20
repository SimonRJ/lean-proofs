"""Chain formulation. Find a partial injective map U (single-cell moves raising the
modified rank by one) whose maximal chains all have length divisible by m. Cutting each
chain into blocks of m from the bottom then gives strings canonically. Options restrict
which moves U may use; the objective maximises the number of edges (longest chains)."""
import sys
sys.path.insert(0, '.')
from ortools.sat.python import cp_model
from refine import partitions, conj
from local_strings import mrank
from restricted_strings import moves

def allowed_moves(l, n, a_rule, b_rule):
    mv = moves(l)
    A = [x for x in mv if x[0][0] == 'A']; B = [x for x in mv if x[0][0] == 'B']
    if a_rule == 'high' and A: A = [min(A, key=lambda x: x[0][1])]
    if b_rule == 'high' and B: B = [min(B, key=lambda x: x[0][1])]
    if b_rule == 'low' and B: B = [max(B, key=lambda x: x[0][1])]
    if b_rule == 'high2' and B: B = sorted(B, key=lambda x: x[0][1])[:2]
    return A + B

def solve(n, m=5, a_rule='high', b_rule=None, dihedral=False, objective='max_edges', tlimit=300):
    P = list(partitions(n)); idx = {l: i for i, l in enumerate(P)}
    R = [mrank(l, n) for l in P]
    mdl = cp_model.CpModel()
    pos = [[mdl.NewBoolVar('') for _ in range(m)] for _ in P]
    for i in range(len(P)): mdl.AddExactlyOne(pos[i])
    E = {}; lab = {}
    for i, l in enumerate(P):
        for lb, t in allowed_moves(l, n, a_rule, b_rule):
            j = idx[t]
            if R[j] == R[i] + 1: E[(i, j)] = mdl.NewBoolVar(''); lab[(i, j)] = lb
    top = idx[(n,)]; bot = idx[(1,) * n]
    for i, l in enumerate(P):
        if l == (n - 1, 1) and (i, top) not in E: E[(i, top)] = mdl.NewBoolVar(''); lab[(i, top)] = ('X', 0)
        if l == (2,) + (1,) * (n - 2) and (bot, i) not in E: E[(bot, i)] = mdl.NewBoolVar(''); lab[(bot, i)] = ('X', 0)
    out = {i: [] for i in range(len(P))}; inn = {i: [] for i in range(len(P))}
    for (i, j), v in E.items(): out[i].append(v); inn[j].append(v)
    hasout = []; hasin = []
    for i in range(len(P)):
        ho = mdl.NewBoolVar(''); hi = mdl.NewBoolVar('')
        mdl.Add(sum(out[i]) == ho); mdl.Add(sum(inn[i]) == hi)
        mdl.AddImplication(ho.Not(), pos[i][m - 1]); mdl.AddImplication(hi.Not(), pos[i][0])
        hasout.append(ho); hasin.append(hi)
    for (i, j), v in E.items():
        for k in range(m): mdl.AddBoolOr([v.Not(), pos[i][k].Not(), pos[j][(k + 1) % m]])
    if dihedral:
        c = [idx[conj(l)] for l in P]
        for (i, j), v in E.items():
            w = E.get((c[j], c[i]))
            mdl.Add(v == (w if w is not None else 0))
        for i in range(len(P)):
            for k in range(m): mdl.Add(pos[i][k] == pos[c[i]][m - 1 - k])
    if objective == 'max_edges': mdl.Maximize(sum(E.values()))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlimit; s.parameters.num_workers = 2
    st = s.Solve(mdl)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return s.StatusName(st), None
    U = {i: j for (i, j), v in E.items() if s.Value(v)}
    # verify chains
    starts = [i for i in range(len(P)) if i not in set(U.values())]
    lens = []
    seen = 0
    for i in starts:
        L = 1; x = i
        while x in U: x = U[x]; L += 1
        assert L % m == 0; lens.append(L); seen += L
    assert seen == len(P)
    return s.StatusName(st), dict(P=P, U=U, lab={k: lab[k] for k in U.items()}, lens=sorted(lens, reverse=True), pos=[next(k for k in range(m) if s.Value(pos[i][k])) for i in range(len(P))])

if __name__ == '__main__':
    for b_rule in [None, 'high2', 'high']:
        for dih in [False, True]:
            out = []
            for n in [4, 9, 14, 19]:
                st, res = solve(n, b_rule=b_rule, dihedral=dih, tlimit=120)
                out.append(f'{n}:{st[:4]}' + (f'(chains {len(res["lens"])}, longest {res["lens"][0]})' if res else ''))
                if res is None: break
            print(f'A=high B={b_rule} dihedral={dih}:', ' '.join(out), flush=True)
