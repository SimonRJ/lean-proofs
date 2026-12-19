"""Exact (over Q) computation of the cone {l in A_1 : l^3 = 0} for a central algebra,
using sympy Groebner bases.  Usage: python3 cube_locus.py class_index"""
import sys, json, itertools
import sympy as sp
import zalg

import os
cl = json.load(open(os.environ.get("OPAC_CLASSES", "../data/classes.json")))
i = int(sys.argv[1]); k = int(sys.argv[2]) if len(sys.argv) > 2 else 3
G = zalg.Graph(cl[i]["nv"], cl[i]["edges"])
n, gens = zalg.graph_gens(G, 0)
xs = sp.symbols("x1:%d" % (n + 1))
cs = sp.symbols("c1:%d" % (n + 1))
mons = [m for m in itertools.combinations_with_replacement(range(n), k)]
def monkey(m):
    e = [0] * n
    for t in m: e[t] += 1
    return tuple(e)
allm = sorted({monkey(m) for m in mons})
idx = {m: j for j, m in enumerate(allm)}
rows = []
for lin, e in gens:
    if e > k:
        continue
    L = sum(c * x for c, x in zip(lin, xs))
    for mono in itertools.combinations_with_replacement(range(n), k - e):
        f = sp.Poly(sp.expand(L ** e * sp.Mul(*[xs[t] for t in mono])), *xs)
        row = [0] * len(allm)
        for mon, c in f.terms():
            row[idx[mon]] = c
        rows.append(row)
M = sp.Matrix(rows)
# functionals vanishing on J_k: nullspace of M (columns = monomials)
N = M.nullspace()
print("dim J_k =", M.rank(), " h_k =", len(N))
ell = sum(c * x for c, x in zip(cs, xs))
f = sp.Poly(sp.expand(ell ** k), *xs)
vec = [0] * len(allm)
for mon, c in f.terms():
    vec[idx[mon]] = c
eqs = [sp.expand(sum(v * w for v, w in zip(vec, list(nv)))) for nv in N]
eqs = [e for e in eqs if e != 0]
Gb = sp.groebner(eqs, *cs, order="grevlex")
print("Groebner basis size", len(Gb.exprs))
# decompose: radical components via sympy's solve on the projective variety (dehomogenize charts)
sols = []
for chart in range(n):
    sub = {cs[chart]: 1}
    for j in range(chart):
        sub[cs[j]] = 0
    E = [sp.expand(e.subs(sub)) for e in Gb.exprs]
    E = [e for e in E if e != 0]
    free = [c for c in cs[chart + 1:]]
    s = sp.solve(E, free, dict=True) if E else [{}]
    for d in s:
        pt = [0] * chart + [1] + [d.get(c, c) for c in free]
        sols.append(pt)
for s in sols:
    print("component:", s)
