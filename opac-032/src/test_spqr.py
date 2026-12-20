"""Test: internal algebra determined by the multiset of non-circuit pieces (R and P nodes)."""
import json
from collections import defaultdict
from spqr import decomposition
import networkx as nx

cl = json.load(open("../data/classes.json"))
inv = json.load(open("../data/internal_all.json"))
inv_of = {m["class"]: json.dumps(m["inv"], sort_keys=True) for g in inv for m in g["members"]}
# canonical piece keys: refine WL hash keys by real isomorphism
rgraphs = []  # (key, H) representatives
def canon(piece, H):
    if piece[0] == "P":
        return piece
    for k, (key, H2) in enumerate(rgraphs):
        if key == piece[1] and nx.is_isomorphic(H, H2):
            return ("R", k, H.number_of_nodes(), H.number_of_edges())
    rgraphs.append((piece[1], H)); return ("R", len(rgraphs) - 1, H.number_of_nodes(), H.number_of_edges())

dec = {}
for i, rec in enumerate(cl):
    ms, Hs = decomposition(rec["nv"], rec["edges"])
    it = iter(Hs); keys = []
    for pc in ms:
        keys.append(canon(pc, next(it)) if pc[0] == "R" else pc)
    dec[i] = tuple(sorted(keys, key=str))
# P pieces of size 2 shouldn't appear; P_k contributes K[x]/x^(k-1); R pieces contribute I(R).
by_dec = defaultdict(set)
for i, s in inv_of.items():
    by_dec[dec[i]].add(s)
bad = [d for d, s in by_dec.items() if len(s) > 1]
print("piece-multisets:", len(set(dec.values())), " multisets whose classes have different invariants:", len(bad))
for d in bad[:10]:
    print("  BAD", d)
by_inv = defaultdict(set)
for i, s in inv_of.items():
    by_inv[s].add(dec[i])
multi = [(s, ds) for s, ds in by_inv.items() if len(ds) > 1]
print("invariant classes with >1 piece-multiset:", len(multi))
for s, ds in multi:
    print("  h", json.loads(s)["h"], [list(d) for d in ds])
json.dump({str(i): [list(x) for x in d] for i, d in dec.items()}, open("../data/spqr_of.json", "w"))
json.dump([[list(H.edges())] for _, H in rgraphs], open("../data/spqr_rpieces.json", "w"))
