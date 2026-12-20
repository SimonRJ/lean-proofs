"""Test guess H6: internal algebra = tensor product over the parts left after cutting the
2-sum decomposition at circuits that contain a real edge."""
import json
from collections import defaultdict
from spqr import cut_components
from matroids import all_ranks, tutte, circuits, matroid_graph, matroid_iso

cl = json.load(open("../data/classes.json"))
inv = json.load(open("../data/internal_all.json"))
inv_of = {m["class"]: json.dumps(m["inv"], sort_keys=True) for g in inv for m in g["members"]}
reps = []
def mkey(nv, E):
    ranks = all_ranks(nv, E)
    T = tuple(sorted(tutte(nv, E, ranks).items()))
    H = matroid_graph(len(E), circuits(nv, E, ranks))
    for k, (T2, H2, m2) in enumerate(reps):
        if T2 == T and m2 == len(E) and matroid_iso(H, H2):
            return k
    reps.append((T, H, len(E))); return len(reps) - 1
key = {}
for i, rec in enumerate(cl):
    comps = cut_components(rec["nv"], rec["edges"])
    ks = []
    for nv, E in comps:
        # a component that is a digon or a single edge contributes K
        if len(E) <= 2:
            continue
        ks.append(mkey(nv, E))
    key[i] = tuple(sorted(ks))
by_key = defaultdict(set)
for i, s in inv_of.items():
    by_key[key[i]].add(s)
bad = [k for k, s in by_key.items() if len(s) > 1]
print("cut-multisets:", len(set(key.values())), " with differing invariants:", len(bad))
by_inv = defaultdict(set)
for i, s in inv_of.items():
    by_inv[s].add(key[i])
multi = [(s, ks) for s, ks in by_inv.items() if len(ks) > 1]
print("invariant classes with >1 cut-multiset:", len(multi))
for s, ks in multi:
    print("  h", json.loads(s)["h"], [list(k) for k in ks])
json.dump({str(i): list(k) for i, k in key.items()}, open("../data/cut_of.json", "w"))
