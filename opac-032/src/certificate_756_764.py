"""Exact (rational) check of the facts used to show that the central algebras of the two
6-vertex graphs (classes 756 and 764 in data/classes.json) are NOT isomorphic.

A = algebra of 756, B = algebra of 764 (variables x1..x5 = vertices 1..5, root 0).
Fact 1 (cube_locus.py): {l : l^3 = 0} is a line plus two extra points in both.
   A: line {x3 + c x4}, points x2, x5.     B: line {x1 + c x2}, points x4, x5.
Fact 2: in A every mixed monomial x2^a x5^b with a + b = 4 is 0, so (a x2 + b x5)^4 = 0.
Fact 3: in B, x4^3 x5, x4 x5^3, x4^4, x5^4 are 0 but x4^2 x5^2 is not, so
        (a x4 + b x5)^4 = 6 a^2 b^2 x4^2 x5^2 is nonzero whenever a, b are nonzero.
A graded isomorphism keeps 'l^k = 0', so it sends the two extra points of A to those of B,
and the line joining them to the line joining them.  Facts 2 and 3 then contradict each other.
"""
import json, itertools
import sympy as sp
import zalg

cl = json.load(open("../data/classes.json"))
def J(i, k):
    G = zalg.Graph(cl[i]["nv"], cl[i]["edges"]); n, gens = zalg.graph_gens(G, 0)
    xs = sp.symbols("x1:%d" % (n + 1))
    allm = sorted({tuple(sum(1 for t in m if t == v) for v in range(n)) for m in itertools.combinations_with_replacement(range(n), k)})
    idx = {m: j for j, m in enumerate(allm)}
    rows = []
    for lin, e in gens:
        if e > k: continue
        L = sum(c * x for c, x in zip(lin, xs))
        for mono in itertools.combinations_with_replacement(range(n), k - e):
            f = sp.Poly(sp.expand(L ** e * sp.Mul(*[xs[t] for t in mono])), *xs)
            row = [0] * len(allm)
            for mon, c in f.terms(): row[idx[mon]] = c
            rows.append(row)
    return sp.Matrix(rows), idx, n
def in_J(M, idx, n, expo):
    v = [0] * len(idx); v[idx[tuple(expo)]] = 1
    return M.rank() == M.col_join(sp.Matrix([v])).rank()
MA, iA, n = J(756, 4)
print("A: x2^a x5^b in J for a+b=4:", [in_J(MA, iA, n, [0, 4 - b, 0, 0, b]) for b in range(5)])
MB, iB, n = J(764, 4)
print("B: x4^a x5^b in J for a+b=4:", [in_J(MB, iB, n, [0, 0, 0, 4 - b, b]) for b in range(5)])
