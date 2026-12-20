"""Bottleneck experiment for OPAC-001.

For each transition r -> r+1 (mod m) between rank classes of partitions of n,
find the smallest D such that a bijection exists in which every partition moves
at most D cells (D = half the size of the symmetric difference of Young diagrams).
Any rank cycle is in particular such a bijection for every r, so D_min(n) is a
lower bound on the locality of ANY rank cycle on partitions of n.
"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
sys.path.insert(0, '.')
from refine import partitions, rank

def dist_matrix(A, B):
    L = max(max(len(x) for x in A), max(len(x) for x in B))
    a = np.array([list(x) + [0] * (L - len(x)) for x in A], dtype=np.int32)
    b = np.array([list(x) + [0] * (L - len(x)) for x in B], dtype=np.int32)
    return np.abs(a[:, None, :] - b[None, :, :]).sum(axis=2) // 2

def perfect(Dm, D):
    g = csr_matrix((Dm <= D).astype(np.int8))
    match = maximum_bipartite_matching(g, perm_type='column')
    return (match >= 0).all()

def bottleneck(Dm):
    lo, hi = 1, int(Dm.max())
    while lo < hi:
        mid = (lo + hi) // 2
        if perfect(Dm, mid): hi = mid
        else: lo = mid + 1
    return lo

def run(m, n):
    cls = {r: [] for r in range(m)}
    for l in partitions(n):
        cls[rank(l) % m].append(l)
    out = []
    for r in range(m):
        Dm = dist_matrix(cls[r], cls[(r + 1) % m])
        out.append(bottleneck(Dm))
    return out

if __name__ == '__main__':
    for m, ns in [(5, [4, 9, 14, 19, 24, 29, 34, 39]), (7, [5, 12, 19, 26, 33, 40])]:
        for n in ns:
            b = run(m, n)
            print(f'mod {m}  n={n:3d}  min max-move per transition r->r+1: {b}  overall {max(b)}', flush=True)
