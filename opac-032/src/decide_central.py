"""Decide the central-case candidate pairs (distinct matroids, equal cheap invariants):
search for an isomorphism over GF(p) for several primes; verify exactly over Q if found."""
import json, sys, os
from collections import defaultdict
import numpy as np
import zalg
from isosearch import search, verify_exact_edges
from orders import census

CLS = os.environ.get("OPAC_CLASSES", "../data/classes.json")
RES = os.environ.get("OPAC_RES", "../data/central_all.json")
primes = [int(x) for x in sys.argv[1:]] or [13, 17]
from matroids import tutte_at_x
def good_h(cl, i, A):
    rec = cl[i]; T = {(x, y): c for x, y, c in rec["tutte"]}; g = rec["m"] - rec["rank"]
    poly = tutte_at_x(T, 1); poly += [0] * (g + 1 - len(poly))
    h = [poly[g - d] for d in range(g + 1)]
    while h and h[-1] == 0: h.pop()
    return tuple(A.h[:-1]) == tuple(h)
cl = json.load(open(CLS)); res = json.load(open(RES))
pairs = []
for g in res:
    by = defaultdict(list)
    for m in g["members"]:
        by[json.dumps(m["inv"], sort_keys=True)].append(m["class"])
    for v in by.values():
        if len(v) > 1:
            pairs.append(v)
out = []
for grp in pairs:
    a, b = grp[0], grp[1]
    rec = {"classes": grp, "edges": [cl[a]["edges"], cl[b]["edges"]], "results": {}}
    for p in primes:
        zalg.P = p
        algs = []
        for i in (a, b):
            G = zalg.Graph(cl[i]["nv"], cl[i]["edges"]); n, gens = zalg.graph_gens(G, 0)
            algs.append(zalg.Algebra(n, gens))
        h0 = tuple(cl[a]["_h"]) if "_h" in cl[a] else None
        if any(tuple(A.h) != tuple(algs[0].h) for A in algs) or not good_h(cl, a, algs[0]) or not good_h(cl, b, algs[1]):
            rec["results"][p] = "bad prime (Hilbert function changes mod p)"
            continue
        c0 = census(algs[0], p)[0]; c1 = census(algs[1], p)[0]
        if c0 != c1:
            rec["results"][p] = "census differs: %s vs %s" % (sorted(c0.items()), sorted(c1.items()))
            continue
        found = search(algs[0], algs[1], p, limit=1, verbose=False)
        rec["results"][p] = "iso" if found else "none (same census, exhaustive search)"
        if found:
            phi = np.where(found[0] > p // 2, found[0] - p, found[0])
            ok, msg = verify_exact_edges(cl[a]["nv"], cl[a]["edges"], cl[b]["nv"], cl[b]["edges"], 0, phi.tolist())
            rec["exact_Q"] = [ok, str(msg), phi.tolist()]
            print("!!! ISOMORPHISM", grp, p, ok, msg, phi.tolist(), flush=True)
            break
    print(grp, rec["results"], flush=True)
    out.append(rec)
json.dump(out, open(RES.replace(".json", "_decided.json"), "w"))
