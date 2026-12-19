"""Nilpotency-order census over a small prime field.

For an algebra A = GF(p)[x]/J, every linear form l in A_1 has an order: the least k with
l^k = 0.  Any isomorphism A -> B maps forms of order k to forms of order k, so the number
of projective points of each order is an invariant (over GF(p)).
Usage: python3 orders.py central|internal p class_index ...
"""
import sys, json, itertools
import numpy as np
import zalg


def mult_mats(A):
    n = A.n
    top = len(A.h) - 2
    return [[A.mult(d, [1 if j == i else 0 for j in range(n)]) for i in range(n)] for d in range(top + 1)]


def census(A, p):
    """returns dict order -> number of projective points of A_1 with that order, and the
    points themselves grouped by order (as coordinate tuples in the basis of standard monomials)"""
    n = A.n
    h = A.h
    top = len(h) - 2
    mats = mult_mats(A)
    # coordinates of A_1: standard monomials of degree 1 are a subset of x_i; a linear form
    # sum c_i x_i has normal form computed via nf.  Enumerate projective points of the span of x_i
    # but identify forms with the same image: enumerate points of A_1 directly.
    h1 = h[1]
    # matrix X: rows = x_i, giving their image in A_1
    X = _xrows(A)
    # choose for each point of A_1 a preimage: A_1 coords w -> linear combo c with c X = w.
    # simpler: enumerate c over a complement basis.  Use columns: pick h1 variables whose images span.
    import flint
    sel = []
    cur = np.zeros((0, h1), dtype=np.int64)
    for i in range(n):
        test = np.vstack([cur, X[i:i + 1]])
        if zalg.rank(zalg.fm(test)) > cur.shape[0]:
            cur = test; sel.append(i)
    pts = _proj_points(h1, p)  # N x h1 coefficient vectors over selected variables
    # vector of l in A_1 coords: coefs @ X[sel]
    v = (pts @ X[sel]) % p  # N x h1   (l itself, degree-1 normal form)
    lin_coef = np.zeros((pts.shape[0], n), dtype=np.int64)
    lin_coef[:, sel] = pts
    order = np.full(pts.shape[0], -1)
    alive = np.ones(pts.shape[0], bool)
    cur = v
    k = 1
    while True:
        zero = ~cur.any(axis=1)
        newly = alive & zero
        order[newly] = k
        alive &= ~zero
        if not alive.any() or k > top + 1:
            break
        # multiply by l: degree k -> k+1
        nxt = np.zeros((pts.shape[0], h[k + 1]), dtype=np.int64)
        for i in range(n):
            if lin_coef[:, i].any():
                nxt = (nxt + (lin_coef[:, i:i + 1] * cur) % p @ (mats[k][i] % p)) % p
        cur = nxt
        k += 1
    from collections import Counter
    return dict(Counter(order.tolist())), pts, order


def _xrows(A):
    n = A.n
    V = np.zeros((n, A.R.M(1)), dtype=np.int64)
    for i in range(n):
        V[i, A.R.idx[1][tuple(1 if j == i else 0 for j in range(n))]] = 1
    return A.nf(1, V)


def _proj_points(m, p):
    out = []
    for lead in range(m):
        for rest in itertools.product(range(p), repeat=m - lead - 1):
            out.append([0] * lead + [1] + list(rest))
    return np.array(out, dtype=np.int64)


if __name__ == "__main__":
    kind = sys.argv[1]; p = int(sys.argv[2])
    K = {"central": 0, "internal": -1}[kind]
    zalg.P = p
    cl = json.load(open("../data/classes.json"))
    for s in sys.argv[3:]:
        i = int(s)
        G = zalg.Graph(cl[i]["nv"], cl[i]["edges"])
        n, gens = zalg.graph_gens(G, K)
        A = zalg.Algebra(n, gens)
        c, _, _ = census(A, p)
        print(i, "h", A.h[:-1], "orders", sorted(c.items()), flush=True)
