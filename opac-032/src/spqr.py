"""Canonical 2-sum decomposition (Tutte / Cunningham-Edmonds, the 'SPQR tree') of a small
loopless multigraph, done by brute force.

Pieces: 3-connected pieces ('R'), circuits ('S'), bonds = parallel classes ('P').
Virtual edges (where two pieces were glued) count as ordinary edges of each piece.
Returns the multiset of non-circuit pieces: ('P', k) for a bond with k elements and
('R', key) for a 3-connected piece, where key identifies the graph up to isomorphism.

Used to test the guess:  internal algebra of G  =  tensor product over the R and P pieces.
"""
import itertools
from collections import Counter, defaultdict
import networkx as nx

_fresh = itertools.count(10 ** 6)


def blocks(nv, edges):
    G = nx.Graph(); G.add_nodes_from(range(nv)); G.add_edges_from(edges)
    out = []
    for comp in nx.biconnected_components(G):
        sub = [e for e in edges if e[0] in comp and e[1] in comp]
        out.append(sub)
    return out


def find_split(E):
    """E: list of (u, v, label).  Returns (A, B, u, v) with |A|, |B| >= 2 sharing only u, v, or None."""
    verts = sorted({x for e in E for x in e[:2]})
    if len(E) <= 3:
        return None
    for u, v in itertools.combinations(verts, 2):
        uv = [e for e in E if {e[0], e[1]} == {u, v}]
        rest = [e for e in E if {e[0], e[1]} != {u, v}]
        H = nx.Graph()
        for e in rest:
            a, b = e[0], e[1]
            for x in (a, b):
                if x not in (u, v):
                    H.add_node(x)
            if a not in (u, v) and b not in (u, v):
                H.add_edge(a, b)
        comps = list(nx.connected_components(H))
        parts = []
        for C in comps:
            parts.append([e for e in rest if e[0] in C or e[1] in C])
        # candidate A's
        cands = [p for p in parts]
        if len(uv) >= 2:
            cands.append(uv)
        if not rest and len(uv) >= 4:
            cands.append(uv[:2])
        for A in cands:
            ids = {id(e) for e in A}
            B = [e for e in E if id(e) not in ids]
            if len(A) >= 2 and len(B) >= 2:
                return A, B, u, v
    return None


def decompose_block(E, counter):
    """returns list of pieces, each a list of edges (u, v, label); labels 'vN' are virtual."""
    sp = find_split(E)
    if sp is None:
        return [E]
    A, B, u, v = sp
    counter[0] += 1
    lab = "v%d" % counter[0]
    return decompose_block(A + [(u, v, lab)], counter) + decompose_block(B + [(u, v, lab)], counter)


def piece_type(P):
    verts = {x for e in P for x in e[:2]}
    if len(verts) == 2:
        return "P"
    # circuit: every vertex degree 2 and connected
    deg = Counter()
    for e in P:
        deg[e[0]] += 1; deg[e[1]] += 1
    if all(d == 2 for d in deg.values()):
        return "S"
    return "R"


def merge(pieces):
    """merge adjacent pieces of the same type S-S or P-P (sharing a virtual edge)."""
    changed = True
    while changed:
        changed = False
        for i, j in itertools.combinations(range(len(pieces)), 2):
            ti, tj = piece_type(pieces[i]), piece_type(pieces[j])
            if ti != tj or ti == "R":
                continue
            vi = {e[2] for e in pieces[i] if str(e[2]).startswith("v")}
            vj = {e[2] for e in pieces[j] if str(e[2]).startswith("v")}
            common = vi & vj
            if not common:
                continue
            lab = common.pop()
            a = [e for e in pieces[i] if e[2] != lab]
            b = [e for e in pieces[j] if e[2] != lab]
            if ti == "P":
                # relabel b's vertices onto a's two vertices
                newp = a + b
                (x, y) = sorted({t for e in a for t in e[:2]})
                newp = [(x, y, e[2]) for e in newp]
            else:
                # circuits: glue the two paths at the endpoints of the virtual edge
                ea = [e for e in pieces[i] if e[2] == lab][0]
                eb = [e for e in pieces[j] if e[2] == lab][0]
                # rename vertices of b: eb endpoints -> ea endpoints, others fresh
                ren = {eb[0]: ea[0], eb[1]: ea[1]}
                for e in b:
                    for t in e[:2]:
                        if t not in ren:
                            ren[t] = next(_fresh)
                newp = a + [(ren[e[0]], ren[e[1]], e[2]) for e in b]
            pieces = [p for k, p in enumerate(pieces) if k not in (i, j)] + [newp]
            changed = True
            break
    return pieces


def r_key(P):
    G = nx.MultiGraph()
    for e in P:
        G.add_edge(e[0], e[1])
    H = nx.Graph(G)  # 3-connected pieces are simple
    return nx.weisfeiler_lehman_graph_hash(H, iterations=4), H


def decomposition(nv, edges):
    """multiset of non-circuit pieces of the canonical decomposition, over all blocks."""
    out = []
    graphs = []
    for blk in blocks(nv, [tuple(e) for e in edges]):
        if len(blk) <= 2:
            continue  # bridge or digon: contributes nothing to the internal algebra
        E = [(a, b, i) for i, (a, b) in enumerate(blk)]
        pieces = merge(decompose_block(E, [0]))
        for P in pieces:
            t = piece_type(P)
            if t == "P":
                out.append(("P", len(P)))
            elif t == "R":
                k, H = r_key(P)
                out.append(("R", k, H.number_of_nodes(), H.number_of_edges()))
                graphs.append(H)
    return sorted(out, key=str), graphs


def cut_components(nv, edges):
    """Cut the decomposition tree at every circuit piece that has at least one real edge.
    Returns a list of graphs (edge lists): the remaining connected parts of the tree, glued
    back together by 2-sums, where every virtual edge leading to a removed circuit becomes a
    real edge.  Guess: internal algebra of G = tensor product of internal algebras of these."""
    comps = []
    for blk in blocks(nv, [tuple(e) for e in edges]):
        if len(blk) <= 2:
            continue
        E = [(a, b, i) for i, (a, b) in enumerate(blk)]
        pieces = merge(decompose_block(E, [0]))
        isvirt = lambda e: str(e[2]).startswith("v")
        cutS = [k for k, P in enumerate(pieces) if piece_type(P) == "S" and any(not isvirt(e) for e in P)]
        keep = [k for k in range(len(pieces)) if k not in cutS]
        # adjacency among kept pieces through shared virtual labels
        lab_owner = defaultdict(list)
        for k in range(len(pieces)):
            for e in pieces[k]:
                if isvirt(e):
                    lab_owner[e[2]].append(k)
        Gt = nx.Graph(); Gt.add_nodes_from(keep)
        for lab, ks in lab_owner.items():
            if len(ks) == 2 and ks[0] in keep and ks[1] in keep:
                Gt.add_edge(ks[0], ks[1], lab=lab)
        for comp in nx.connected_components(Gt):
            comp = sorted(comp)
            parent = {}
            def find(x):
                while parent.setdefault(x, x) != x:
                    parent[x] = parent[parent[x]]; x = parent[x]
                return x
            def union(a, b):
                parent[find(a)] = find(b)
            glued = set()
            for a, b, d in Gt.subgraph(comp).edges(data=True):
                lab = d["lab"]
                ea = [e for e in pieces[a] if e[2] == lab][0]
                eb = [e for e in pieces[b] if e[2] == lab][0]
                union((a, ea[0]), (b, eb[0])); union((a, ea[1]), (b, eb[1]))
                glued.add(lab)
            out = []
            for k in comp:
                for e in pieces[k]:
                    if e[2] in glued:
                        continue
                    out.append((find((k, e[0])), find((k, e[1]))))
            names = {}
            for u, v in out:
                names.setdefault(u, len(names)); names.setdefault(v, len(names))
            comps.append((len(names), [tuple(sorted((names[u], names[v]))) for u, v in out]))
    return comps
