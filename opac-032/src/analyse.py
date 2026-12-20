"""Group matroid classes by Hilbert function and compute algebra invariants inside groups.

Usage: python3 analyse.py central|internal [variant] [maxcost]
Writes data/<kind>_<variant>.json : list of groups, each a list of
{class index, graph, invariants (two random seeds)}.
"""
import sys, json, time
from collections import defaultdict
from multiprocessing import Pool
from zalg import Graph, Algebra, graph_gens, invariants
from matroids import tutte_at_x

kind = sys.argv[1]
variant = sys.argv[2] if len(sys.argv) > 2 else "all"
maxcost = float(sys.argv[3]) if len(sys.argv) > 3 else 1e9
K = {"central": 0, "internal": -1}[kind]
import os
CLS = os.environ.get("OPAC_CLASSES", "../data/classes.json")
TAG = os.environ.get("OPAC_TAG", "")
classes = json.load(open(CLS))


def hilbert(rec):
    T = {(i, j): c for i, j, c in rec["tutte"]}
    g = rec["m"] - rec["rank"]
    poly = tutte_at_x(T, 1 if K == 0 else 0)  # coefficients of y^j
    poly += [0] * (g + 1 - len(poly))
    h = [poly[g - d] for d in range(g + 1)]
    while h and h[-1] == 0:
        h.pop()
    return tuple(h)


groups = defaultdict(list)
for idx, rec in enumerate(classes):
    h = hilbert(rec)
    if not h:
        continue  # zero algebra
    key = (h,) if K == -1 else (rec["m"], rec["rank"], h)
    groups[key].append(idx)

todo = [(key, idxs) for key, idxs in groups.items() if len(idxs) > 1]
print(kind, variant, "classes", len(classes), "Hilbert groups", len(groups), "groups with >1 class", len(todo),
      "classes to compute", sum(len(i) for _, i in todo), flush=True)


def work(idx):
    rec = classes[idx]
    t = time.time()
    G = Graph(rec["nv"], rec["edges"])
    n, gens = graph_gens(G, K, variant)
    A = Algebra(n, gens)
    i1 = invariants(A, seed=1)
    i2 = invariants(A, seed=2)
    assert tuple(A.h[:-1]) == hilbert(rec), (idx, A.h, hilbert(rec))
    return idx, i1, i2, time.time() - t


if __name__ == "__main__":
    jobs = [i for _, idxs in todo for i in idxs]
    jobs.sort(key=lambda i: sum(hilbert(classes[i])))
    jobs = [i for i in jobs if sum(hilbert(classes[i])) <= maxcost]
    res = {}
    with Pool(int(os.environ.get("OPAC_PROCS", "4"))) as pool:
        for k, (idx, i1, i2, dt) in enumerate(pool.imap_unordered(work, jobs)):
            res[idx] = (i1, i2)
            if k % 50 == 0:
                print(k, len(jobs), round(dt, 1), flush=True)
    out = []
    for key, idxs in todo:
        grp = []
        for i in idxs:
            if i in res:
                i1, i2 = res[i]
                grp.append({"class": i, "nv": classes[i]["nv"], "edges": classes[i]["edges"],
                            "inv": {k: list(v) for k, v in i1.items()}, "seed_agree": i1 == i2})
        out.append({"hilbert": list(key[-1]), "members": grp})
    json.dump(out, open(f"../data/{kind}_{variant}{TAG}.json", "w"), default=list)
    # summary: within each group, sub-group by invariants
    ncand = 0
    for g in out:
        byinv = defaultdict(list)
        for mbr in g["members"]:
            byinv[json.dumps(mbr["inv"], sort_keys=True)].append(mbr["class"])
        for v in byinv.values():
            if len(v) > 1:
                ncand += 1
                print("SAME INVARIANTS:", v, [classes[i]["edges"] for i in v])
    print("seed disagreements:", sum(1 for g in out for m in g["members"] if not m["seed_agree"]))
    print("groups of distinct matroids with equal invariants:", ncand)
