"""Enumerate connected bridgeless loopless (multi)graphs and sort them into graphic-matroid
isomorphism classes.  Output: data/classes.json, one entry per matroid class with a
representative graph, its Tutte polynomial and some counts.

Simple graphs: all connected bridgeless graphs with <= 7 vertices (networkx graph atlas).
Multigraphs: connected simple graphs with <= 6 vertices, edge multiplicities added so that
the total number of edges is <= MAXE_MULTI, kept if bridgeless.
Usage: python3 enumerate_graphs.py MAXE_MULTI
"""
import sys, json, itertools
import networkx as nx
from matroids import all_ranks, tutte, circuits, matroid_graph, matroid_iso, bridges

MAXE_MULTI = int(sys.argv[1]) if len(sys.argv) > 1 else 10
MAXE = int(sys.argv[2]) if len(sys.argv) > 2 else 16


def graphs():
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if n < 2 or not nx.is_connected(G):
            continue
        E = sorted(G.edges())
        if len(E) <= MAXE and not nx.has_bridges(G):
            yield n, E
        if n <= 6:
            k = len(E)
            for extra in range(1, MAXE_MULTI - k + 1):
                for combo in itertools.combinations_with_replacement(range(k), extra):
                    E2 = E + [E[i] for i in combo]
                    # bridgeless iff every edge of multiplicity 1 is a non-bridge in multigraph
                    yield n, E2


classes = {}  # key -> list of (H, record)
count = 0
for n, E in graphs():
    ranks = all_ranks(n, E)
    if bridges(n, E, ranks):
        continue
    count += 1
    T = tutte(n, E, ranks)
    key = (len(E), n - 1, tuple(sorted(T.items())))
    bucket = classes.setdefault(key, [])
    H = None
    found = False
    for rec in bucket:
        if rec["H"] is None:
            rec["H"] = matroid_graph(len(rec["E"]), circuits(rec["n"], rec["E"]))
        if H is None:
            H = matroid_graph(len(E), circuits(n, E, ranks))
        if matroid_iso(H, rec["H"]):
            rec["graphs"] += 1; found = True; break
    if not found:
        bucket.append({"n": n, "E": E, "T": sorted(T.items()), "graphs": 1, "H": H})

out = []
for key, bucket in classes.items():
    for rec in bucket:
        out.append({"nv": rec["n"], "edges": rec["E"], "m": len(rec["E"]), "rank": rec["n"] - 1,
                    "tutte": [[i, j, c] for (i, j), c in rec["T"]], "graphs_seen": rec["graphs"]})
out.sort(key=lambda r: (r["m"], r["rank"], r["edges"]))
OUT = sys.argv[3] if len(sys.argv) > 3 else "../data/classes.json"
json.dump(out, open(OUT, "w"))
print("graphs", count, "matroid classes", len(out))
