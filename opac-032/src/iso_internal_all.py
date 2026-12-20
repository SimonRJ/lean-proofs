"""For every set of series-reduced graphs whose internal algebras share all cheap invariants,
decide isomorphism: search over GF(p); verify any isomorphism found exactly over Q."""
import json, sys
from collections import defaultdict
import numpy as np
import zalg
from isosearch import search, verify_exact_edges, Timeout

p = int(sys.argv[1]) if len(sys.argv) > 1 else 13
zalg.P = p
cl = json.load(open("../data/classes.json"))
inv = json.load(open("../data/internal_all.json"))
red_of = json.load(open("../data/reduced_of.json"))
reps = json.load(open("../data/reduced_reps.json"))
by_inv = defaultdict(set)
for g in inv:
    for m in g["members"]:
        r = red_of[str(m["class"])]
        if r != "EMPTY":
            by_inv[json.dumps(m["inv"], sort_keys=True)].add(r)
results = []
undecided = []
for key, rs in by_inv.items():
    rs = sorted(rs)
    if len(rs) < 2:
        continue
    h0 = tuple(json.loads(key)["h"])
    algs = None
    for p in [13, 17, 19, 23, 29, 31, 37, 41, 43]:
        zalg.P = p
        cand = {}
        for r in rs:
            nv, E = reps[r]
            G = zalg.Graph(nv, E); n, g = zalg.graph_gens(G, -1)
            cand[r] = zalg.Algebra(n, g)
        if all(tuple(A.h[:-1]) == h0 for A in cand.values()):
            algs = cand; break
        print("  prime", p, "is bad for this group (Hilbert function changes mod p)", flush=True)
    if algs is None:
        print('h', json.loads(key)['h'], 'reduced forms', rs, '-> no good prime found, skipped', flush=True)
        continue
    # greedy partition into isomorphism classes
    classes = []
    for r in rs:
        placed = False
        for c in classes:
            A, B = algs[c[0]], algs[r]
            if A.n != B.n or A.h != B.h:
                continue
            if A.h[1] != A.n:
                print("  skip: linear forms in ideal", c[0], r, A.h, A.n, flush=True)
                continue
            try:
                res = search(A, B, p, limit=1, verbose=False, seconds=180)
            except Timeout:
                print("  undecided (search stopped after 180 s):", c[0], r, flush=True)
                undecided.append([c[0], r]); continue
            if res:
                phi = res[0]
                phi_int = np.where(phi > p // 2, phi - p, phi)
                ok, msg = verify_exact_edges(reps[c[0]][0], reps[c[0]][1], reps[r][0], reps[r][1], -1, phi_int.tolist())
                c.append(r); placed = True
                results.append({"a": c[0], "b": r, "phi": phi_int.tolist(), "exact_Q": ok, "msg": str(msg)})
                break
        if not placed:
            classes.append([r])
    h = json.loads(key)["h"]
    print("h", h, "reduced forms", rs, "-> iso classes over GF(%d)" % p, classes, flush=True)
    json.dump({"isos": results, "undecided": undecided}, open("../data/internal_isos.json", "w"))
    zalg.P = 13
json.dump({"isos": results, "undecided": undecided}, open("../data/internal_isos.json", "w"))
print("isomorphisms found", len(results), "verified over Q:", sum(r["exact_Q"] for r in results))
