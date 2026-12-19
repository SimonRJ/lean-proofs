"""Search for a graded isomorphism A -> B between two zonotopal algebras over GF(p).

An isomorphism is a linear substitution x_i -> phi(x_i) (a linear form in B) that is invertible
and sends every generator l_I^{e_I} of J_A into J_B.  Any isomorphism keeps the nilpotency
order of every linear form.  We assign phi(x_1), phi(x_2), ... one at a time (backtracking),
allowing only images with the right order, and after each step check that every partial sum
l_I = sum_{i in I} x_i whose variables are all assigned keeps its order.
A complete assignment that passes is an isomorphism over GF(p) (we also check rank).

Usage: python3 isosearch.py central|internal p classA classB
Assumes A_1 has basis x_1..x_n (true when the ideal has no linear generators).
"""
import sys, json, itertools, time
import numpy as np
import zalg
from orders import mult_mats, _proj_points


def orders_of(B, mats, coefs, p, cap=None):
    """orders of the linear forms sum_i coefs[:, i] x_i in B (coefs N x n)."""
    h = B.h; top = len(h) - 2; n = B.n
    N = coefs.shape[0]
    X = _xrows(B, p)
    cur = (coefs @ X) % p
    order = np.full(N, top + 2)
    alive = np.ones(N, bool)
    k = 1
    while True:
        zero = ~cur.any(axis=1)
        newly = alive & zero
        order[newly] = k
        alive &= ~zero
        if not alive.any() or k > top:
            break
        nxt = np.zeros((N, h[k + 1]), dtype=np.int64)
        for i in range(n):
            if coefs[:, i].any():
                nxt = (nxt + ((coefs[:, i:i + 1] * cur) % p) @ (mats[k][i] % p)) % p
        cur = nxt
        k += 1
    return order


def _xrows(A, p):
    if getattr(A, "_xr", None) is None:
        n = A.n
        V = np.zeros((n, A.R.M(1)), dtype=np.int64)
        for i in range(n):
            V[i, A.R.idx[1][tuple(1 if j == i else 0 for j in range(n))]] = 1
        A._xr = A.nf(1, V) % p
    return A._xr


def build(cl, i, K, variant="all"):
    G = zalg.Graph(cl[i]["nv"], cl[i]["edges"])
    n, gens = zalg.graph_gens(G, K, variant)
    return zalg.Algebra(n, gens), n


class Timeout(Exception):
    pass


def search(A, B, p, limit=None, verbose=True, seconds=None):
    n = A.n
    assert B.n == n and A.h == B.h and A.h[1] == n
    mA, mB = mult_mats(A), mult_mats(B)
    subsets = [I for r in range(1, n + 1) for I in itertools.combinations(range(n), r)]
    # orders in A of every l_I
    coefA = np.array([[1 if i in I else 0 for i in range(n)] for I in subsets], dtype=np.int64)
    ordA = dict(zip(subsets, orders_of(A, mA, coefA, p).tolist()))
    # all vectors of B_1 by order (projective points times scalars)
    pts = _proj_points(n, p)
    ordP = orders_of(B, mB, pts, p)
    byorder = {}
    for k in set(ordA[(i,)] for i in range(n)):
        P = pts[ordP == k]
        byorder[k] = P
    # variable order: fewest candidates first
    var_order = sorted(range(n), key=lambda i: len(byorder[ordA[(i,)]]))
    if verbose:
        print("orders of x_i in A:", [ordA[(i,)] for i in range(n)],
              "candidate points:", {k: len(v) for k, v in byorder.items()}, flush=True)
    found = []
    phi = np.zeros((n, n), dtype=np.int64)  # row i = image of x_i
    t0 = time.time()
    stats = [0] * (n + 1)

    def rec(depth):
        if limit and len(found) >= limit:
            return
        if seconds and time.time() - t0 > seconds:
            raise Timeout()
        if depth == n:
            if zalg.rank(zalg.fm(phi)) == n:
                found.append(phi.copy())
            return
        i = var_order[depth]
        base = byorder[ordA[(i,)]]
        if depth == 0:
            cands = base
        else:
            cands = np.vstack([(base * s) % p for s in range(1, p)])
        # check all subsets I containing i and otherwise inside assigned vars
        assigned = var_order[:depth]
        checks = [I for I in subsets if i in I and all(j in assigned or j == i for j in I) and len(I) > 1]
        ok = np.ones(len(cands), bool)
        for I in checks:
            rest = sum(phi[j] for j in I if j != i) % p
            forms = (cands + rest) % p
            o = orders_of(B, mB, forms[ok], p)
            idx = np.nonzero(ok)[0]
            ok[idx[o != ordA[I]]] = False
            if not ok.any():
                break
        for c in cands[ok]:
            phi[i] = c
            stats[depth + 1] += 1
            rec(depth + 1)
        phi[i] = 0

    rec(0)
    if verbose:
        print("search nodes per depth", stats, "time", round(time.time() - t0, 1), flush=True)
    return found


def verify_exact(cl, a, b, K, phi_int, variant="all"):
    return verify_exact_edges(cl[a]["nv"], cl[a]["edges"], cl[b]["nv"], cl[b]["edges"], K, phi_int, variant)


def verify_exact_edges(nva, Ea, nvb, Eb, K, phi_int, variant="all"):
    """Check over Q (exact rational linear algebra with flint fmpq_mat) that the integer
    substitution x_i -> sum_j phi[i][j] y_j maps every generator of J_A into J_B.
    Together with det(phi) != 0 and dim A = dim B (equal Hilbert functions) this proves
    that the two algebras are isomorphic over Q."""
    import flint
    GA = zalg.Graph(nva, Ea); GB = zalg.Graph(nvb, Eb)
    n, gA = zalg.graph_gens(GA, K, variant)
    _, gB = zalg.graph_gens(GB, K, variant)
    R = zalg.Ring(n)
    det = flint.fmpz_mat(n, n, [int(x) for x in np.asarray(phi_int).ravel()]).det()
    if det == 0:
        return False, "singular"
    top = max(e for _, e in gB)
    # J_B in degree d over Q: span of monomials * generators
    def JB(d):
        rows = []
        for lin, e in gB:
            if e > d:
                continue
            base = R.power(lin, e)[0]
            for mono in zalg.monomials(n, d - e):
                v = {}
                # multiply base (degree e) by monomial
                cur = {j: int(c) for j, c in enumerate(base) if c}
                dd = e
                for var, ex in enumerate(mono):
                    for _ in range(ex):
                        nw = {}
                        for j, c in cur.items():
                            m = list(R.mons[dd][j]); m[var] += 1
                            R.ensure(dd + 1)
                            k = R.idx[dd + 1][tuple(m)]
                            nw[k] = nw.get(k, 0) + c
                        cur = nw; dd += 1
                rows.append(cur)
        return rows
    for lin, e in gA:
        img = [sum(lin[i] * int(phi_int[i][j]) for i in range(n)) for j in range(n)]
        # exact integer expansion of img^e
        R.ensure(e + 1)
        v = {0: 1}
        for t in range(e):
            nw = {}
            for j, c in v.items():
                for var in range(n):
                    if img[var]:
                        m = list(R.mons[t][j]); m[var] += 1
                        k = R.idx[t + 1][tuple(m)]
                        nw[k] = nw.get(k, 0) + c * img[var]
            v = {k: c for k, c in nw.items() if c}
        if not v:
            continue
        rows = JB(e)
        M = len(R.mons[e])
        Mat = flint.fmpq_mat(len(rows) + 1, M)
        for r, row in enumerate(rows):
            for c, val in row.items():
                Mat[r, c] = val
        for c, val in v.items():
            Mat[len(rows), c] = val
        Mat0 = flint.fmpq_mat(len(rows), M)
        for r, row in enumerate(rows):
            for c, val in row.items():
                Mat0[r, c] = val
        if Mat.rank() != Mat0.rank():
            return False, ("generator not in J_B", lin, e)
    return True, "ok"


if __name__ == "__main__":
    kind, p, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    K = {"central": 0, "internal": -1}[kind]
    zalg.P = p
    cl = json.load(open("../data/classes.json"))
    A, n = build(cl, a, K); B, _ = build(cl, b, K)
    res = search(A, B, p, limit=3)
    print("isomorphisms found over GF(%d):" % p, len(res))
    for phi in res:
        print(phi.tolist())
