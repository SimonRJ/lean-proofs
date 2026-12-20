"""Do Glaisher-type moves explain stage 3?  Families of Durfee size d are partitions mu of n-d^2
into parts <= d (s_i = multiplicity of i).  Move types (all keep size and Durfee size):
  G2: two parts i -> one part 2i   (2i <= d)        [1 - zeta q^i divides 1 - zeta^2 q^{2i}]
  G3: three parts i -> one part 3i (3i <= d)        [1 - zeta q^i divides 1 - zeta^-2 q^{3i}]
Max matching of families with opposite signed-monomial values along these edges, compared with
the value-level optimum and with complement moves (family_moves.py)."""
import sys
from collections import defaultdict
import networkx as nx
sys.path.insert(0, '.')
from family_residual import families
from family_signs import key_of

def run(n, m, kinds):
    res = []
    d = 1
    while d * d <= n:
        fams = {}
        for s in families(n - d * d, d):
            sv = tuple(s.get(i, 0) for i in range(1, d + 1))
            k = key_of(sv, m)
            if k is not None: fams[sv] = k
        G = nx.Graph(); G.add_nodes_from(fams)
        for sv, k in fams.items():
            for c in kinds:
                for i in range(1, d // c + 1):
                    if sv[i - 1] >= c:
                        t = list(sv); t[i - 1] -= c; t[c * i - 1] += 1; t = tuple(t)
                        if t in fams and fams[t][1] == k[1] and fams[t][0] == -k[0]:
                            G.add_edge(sv, t)
        M = nx.max_weight_matching(G, maxcardinality=True)
        C = defaultdict(lambda: [0, 0])
        for sv, k in fams.items(): C[k[1]][0 if k[0] > 0 else 1] += 1
        res.append((d, len(fams), len(M), sum(min(a, b) for a, b in C.values())))
        d += 1
    return res

if __name__ == '__main__':
    m = int(sys.argv[1]); kinds = [int(c) for c in sys.argv[2].split(',')]
    for n in map(int, sys.argv[3:]):
        R = run(n, m, kinds)
        print(f'mod {m} moves {kinds} n={n}: matched {sum(r[2] for r in R)} / optimum {sum(r[3] for r in R)}   ' +
              ' '.join(f'd{d}:{a}/{b}' for d, f, a, b in R), flush=True)
