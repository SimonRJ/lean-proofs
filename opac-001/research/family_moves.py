"""How much of the optimal negation matching between Durfee families can 'complement moves'
achieve?  A complement move flips r_i -> M - r_i (M = m-2) on an odd set S of indices, which
negates the family value, and changes the size by D = sum_{i in S} i (M - 2 r_i); it is allowed
when D = 0 (exact, like rule E) or D = 0 mod m, compensated by t_1 (like rule D).
We compute a maximum matching in the move graph and compare it with the optimum
sum_key min(N+, N-) of the pure value-level negation matching."""
import sys, itertools
from collections import Counter, defaultdict
import networkx as nx
sys.path.insert(0, '.')
from family_residual import families
from family_signs import key_of

def run(n, m, maxS=3, comp=True):
    M = m - 2
    res = []
    d = 1
    while d * d <= n:
        fams = []
        for s in families(n - d * d, d):
            sv = tuple(s.get(i, 0) for i in range(1, d + 1))
            k = key_of(sv, m)
            if k is not None: fams.append((sv, k))
        idx = {sv: k for sv, k in fams}
        G = nx.Graph()
        for sv, k in fams:
            G.add_node(sv)
            r = [x % m for x in sv]; t = [x // m for x in sv]
            for size in range(1, maxS + 1, 2):
                for S in itertools.combinations(range(d), size):
                    r2 = r[:]
                    D = 0
                    for i in S:
                        r2[i] = M - r[i]; D += (i + 1) * (r2[i] - r[i])
                    t2 = t[:]
                    if D != 0:
                        if not comp or D % m: continue
                        t2[0] -= D // m
                        if t2[0] < 0: continue
                    sv2 = tuple(m * a + b for a, b in zip(t2, r2))
                    if sv2 in idx:
                        assert idx[sv2][1] == k[1] and idx[sv2][0] == -k[0]
                        G.add_edge(sv, sv2)
        match = nx.max_weight_matching(G, maxcardinality=True)
        C = defaultdict(lambda: [0, 0])
        for sv, k in fams: C[k[1]][0 if k[0] > 0 else 1] += 1
        opt = sum(min(a, b) for a, b in C.values())
        res.append((d, len(fams), len(match), opt))
        d += 1
    return res

if __name__ == '__main__':
    m = int(sys.argv[1]); maxS = int(sys.argv[2]); ns = [int(x) for x in sys.argv[3:]]
    for n in ns:
        R = run(n, m, maxS)
        tm = sum(x[2] for x in R); to = sum(x[3] for x in R); tf = sum(x[1] for x in R)
        print(f'mod {m} |S|<={maxS} n={n}: families {tf}, matched pairs {tm} / optimum {to}   ' +
              ' '.join(f'd{d}:{a}/{b}' for d, f, a, b in R), flush=True)
