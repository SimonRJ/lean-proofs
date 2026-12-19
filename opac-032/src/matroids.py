"""Graphic matroids of small (multi)graphs: rank function, Tutte polynomial, circuits,
and an exact matroid isomorphism test (circuit hypergraphs compared with networkx)."""
import itertools
from collections import defaultdict
import networkx as nx


def comp_rank(nv, edges, mask):
    parent = list(range(nv))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    r = 0
    for i, (a, b) in enumerate(edges):
        if mask >> i & 1:
            x, y = find(a), find(b)
            if x != y:
                parent[x] = y; r += 1
    return r


def all_ranks(nv, edges):
    return [comp_rank(nv, edges, m) for m in range(1 << len(edges))]


def tutte(nv, edges, ranks=None):
    """Tutte polynomial as dict {(i,j): coef} meaning coef * x^i y^j."""
    m = len(edges)
    ranks = ranks or all_ranks(nv, edges)
    rE = ranks[(1 << m) - 1]
    # rank generating polynomial S(u,v) = sum u^{rE-r(A)} v^{|A|-r(A)};  T(x,y) = S(x-1,y-1)
    S = defaultdict(int)
    for mask in range(1 << m):
        r = ranks[mask]
        S[(rE - r, bin(mask).count("1") - r)] += 1
    T = defaultdict(int)
    from math import comb
    for (a, b), c in S.items():
        # (x-1)^a (y-1)^b
        for i in range(a + 1):
            for j in range(b + 1):
                T[(i, j)] += c * comb(a, i) * comb(b, j) * (-1) ** (a - i + b - j)
    return {k: v for k, v in T.items() if v}


def tutte_at_x(T, x):
    """polynomial in y (list of coefs) of T(x, y)"""
    out = defaultdict(int)
    for (i, j), c in T.items():
        out[j] += c * x ** i
    deg = max(out) if out else 0
    return [out[j] for j in range(deg + 1)]


def circuits(nv, edges, ranks=None):
    m = len(edges)
    ranks = ranks or all_ranks(nv, edges)
    out = []
    for mask in range(1, 1 << m):
        k = bin(mask).count("1")
        if ranks[mask] == k - 1:
            # dependent with nullity 1; circuit iff every proper subset obtained by removing one element is independent
            ok = True
            for i in range(m):
                if mask >> i & 1:
                    sub = mask ^ (1 << i)
                    if ranks[sub] != k - 1:
                        ok = False; break
            if ok:
                out.append(mask)
    return out


def matroid_graph(m, circs):
    H = nx.Graph()
    for i in range(m):
        H.add_node(("e", i), t=0)
    for c in circs:
        H.add_node(("c", c), t=1)
        for i in range(m):
            if c >> i & 1:
                H.add_edge(("e", i), ("c", c))
    return H


def matroid_iso(H1, H2):
    return nx.is_isomorphic(H1, H2, node_match=lambda a, b: a["t"] == b["t"])


def bridges(nv, edges, ranks):
    m = len(edges); full = (1 << m) - 1; rE = ranks[full]
    return [i for i in range(m) if ranks[full ^ (1 << i)] < rE]
