"""Why does the class 2 -> class 3 transition (mod 5) need moves of 3 cells?
Find a Hall violator at threshold 2 via Konig's theorem."""
import sys
sys.path.insert(0, '.')
import networkx as nx
from networkx.algorithms import bipartite
from refine import partitions, rank

def d(a, b):
    L = max(len(a), len(b)); a = list(a) + [0] * (L - len(a)); b = list(b) + [0] * (L - len(b))
    return sum(abs(x - y) for x, y in zip(a, b)) // 2

for n in [4, 9, 14, 19, 24]:
    A = [l for l in partitions(n) if rank(l) % 5 == 2]
    B = [l for l in partitions(n) if rank(l) % 5 == 3]
    G = nx.Graph()
    G.add_nodes_from([('A', a) for a in A]); G.add_nodes_from([('B', b) for b in B])
    for a in A:
        for b in B:
            if d(a, b) <= 2: G.add_edge(('A', a), ('B', b))
    top = [('A', a) for a in A]
    M = bipartite.hopcroft_karp_matching(G, top_nodes=top)
    cover = bipartite.to_vertex_cover(G, M, top_nodes=top)
    S = [v[1] for v in top if v not in cover]          # Hall violator in A
    N = sorted({u[1] for v in S for u in G[('A', v)]})
    msize = sum(1 for v in top if v in M)
    print(f'n={n}: |A|={len(A)} max matching={msize} deficiency={len(A)-msize}  |S|={len(S)} |N(S)|={len(N)}')
    if len(S) <= 12:
        print('   S =', [(l, rank(l)) for l in S])
        print('   N(S) =', [(l, rank(l)) for l in N])
