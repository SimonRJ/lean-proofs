"""Series reduction of bridgeless multigraphs, and a test of the idea that the internal
algebra only depends on the series-reduced graph.

Series pair: two edges e != f forming a 2-edge bond (removing both disconnects the graph).
Reduction: contract e (keep f).  Repeat while a series pair exists, except inside a block
that is already a digon (2 vertices, 2 parallel edges).  Afterwards, drop digon blocks
(their internal algebra is the field K, and blocks multiply by tensor product).
"""
import json, sys
from collections import defaultdict, Counter
import networkx as nx
from matroids import all_ranks, tutte, circuits, matroid_graph, matroid_iso


def components_ok(nv, edges):
    G = nx.MultiGraph(); G.add_nodes_from(range(nv)); G.add_edges_from(edges)
    return nx.is_connected(G)


def find_series_pair(nv, edges):
    m = len(edges)
    for i in range(m):
        for j in range(i + 1, m):
            rest = [e for k, e in enumerate(edges) if k not in (i, j)]
            if not components_ok(nv, rest):
                # make sure this is not a digon block on its own: the pair {i,j} parallel with
                # nothing else between those two vertices AND the block is just the digon
                a, b = edges[i]; c, d = edges[j]
                if {a, b} == {c, d}:
                    # parallel pair that is also a bond -> digon block; skip (handled later)
                    continue
                return i, j
    return None


def contract(nv, edges, i):
    a, b = edges[i]
    keep = min(a, b); gone = max(a, b)
    new = []
    for k, (u, v) in enumerate(edges):
        if k == i:
            continue
        u = keep if u == gone else u
        v = keep if v == gone else v
        u = u - 1 if u > gone else u
        v = v - 1 if v > gone else v
        new.append(tuple(sorted((u, v))))
    return nv - 1, new


def reduce_graph(nv, edges):
    edges = [tuple(sorted(e)) for e in edges]
    while True:
        sp = find_series_pair(nv, edges)
        if sp is None:
            break
        nv, edges = contract(nv, edges, sp[0])
    # drop digon blocks: a parallel pair (exactly 2 edges between u,v) that is a bond
    while True:
        cnt = Counter(edges)
        dropped = False
        for (u, v), c in cnt.items():
            if c == 2:
                rest = [e for e in edges if e != (u, v)]
                if not components_ok(nv, rest) or nv == 2:
                    # remove the digon and identify u with v
                    if nv == 2 and not rest:
                        return 1, []
                    tmp = [e for e in edges if e != (u, v)]
                    # identify u and v (cut vertex gluing does not change the matroid)
                    nv2, new = contract(nv, tmp + [(u, v)], len(tmp))
                    nv, edges = nv2, new
                    dropped = True
                    break
        if not dropped:
            break
    return nv, edges


if __name__ == "__main__":
    cl = json.load(open("../data/classes.json"))
    out = json.load(open("../data/internal_all.json"))
    inv_of = {}
    for g in out:
        for mbr in g["members"]:
            inv_of[mbr["class"]] = json.dumps(mbr["inv"], sort_keys=True)
    # reduced form of each class
    reps = []  # list of (nv, edges, H, key)
    red_of = {}
    for idx, rec in enumerate(cl):
        nv, E = reduce_graph(rec["nv"], rec["edges"])
        if not E:
            red_of[idx] = "EMPTY"; continue
        ranks = all_ranks(nv, E)
        T = tuple(sorted(tutte(nv, E, ranks).items()))
        H = matroid_graph(len(E), circuits(nv, E, ranks))
        rid = None
        for k, (nv2, E2, H2, T2) in enumerate(reps):
            if T2 == T and len(E2) == len(E) and matroid_iso(H, H2):
                rid = k; break
        if rid is None:
            reps.append((nv, E, H, T)); rid = len(reps) - 1
        red_of[idx] = rid
    print("classes", len(cl), "reduced forms", len(reps) + 1)
    # H1: same reduced form -> same invariants
    by_red = defaultdict(set)
    for idx, inv in inv_of.items():
        by_red[red_of[idx]].add(inv)
    bad = [r for r, s in by_red.items() if len(s) > 1]
    print("reduced forms whose classes have different invariants:", len(bad))
    # residual coincidences: distinct reduced forms with equal invariants
    by_inv = defaultdict(set)
    for idx, inv in inv_of.items():
        by_inv[inv].add(red_of[idx])
    resid = [(inv, s) for inv, s in by_inv.items() if len(s) > 1]
    print("invariant classes containing >1 reduced form:", len(resid))
    for inv, s in sorted(resid, key=lambda t: len(t[0])):
        d = json.loads(inv)
        print(" h", d["h"], "forms:", [("EMPTY" if r == "EMPTY" else sorted(Counter(reps[r][1]).items())) for r in s])
    json.dump({str(k): v for k, v in red_of.items()}, open("../data/reduced_of.json", "w"))
    json.dump([[nv, E] for nv, E, _, _ in reps], open("../data/reduced_reps.json", "w"))
