"""Rank residues of reduced partitions by (Durfee size d, size N), via generating functions.
Reduced (mod m): s_i = mult_i(A) + mult_i(B) <= m - 2 for every i <= d.
GF for fixed d: q^{d^2} prod_{i<=d} sum_{s=0}^{m-2} q^{i s} sum_{a=0}^{s} z^{2a-s}, z mod m."""
import sys
from collections import defaultdict

def reduced_counts(d, m, Nmax):
    # poly: dict N -> list of m residue counts
    poly = {d * d: [1] + [0] * (m - 1)}
    for i in range(1, d + 1):
        new = defaultdict(lambda: [0] * m)
        for N, vec in poly.items():
            for s in range(0, m - 1):
                N2 = N + i * s
                if N2 > Nmax: break
                for a in range(s + 1):
                    sh = (2 * a - s) % m
                    tgt = new[N2]
                    for r in range(m): tgt[(r + sh) % m] += vec[r]
        poly = dict(new)
    return poly

if __name__ == '__main__':
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    res = 4 if m == 5 else 5
    Nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    bad = 0; checked = 0; eps = {}
    for d in range(1, 40):
        if d * d > Nmax: break
        poly = reduced_counts(d, m, Nmax)
        for N, v in poly.items():
            if N % m != res: continue
            checked += 1
            others = v[1:]
            if m == 5:
                if not (len(set(others)) == 1): bad += 1; print('pattern fails', d, N, v)
                eps[(d, N)] = v[0] - v[1]
            else:
                eps[(d, N)] = v
    print(f'mod {m}: checked {checked} (d, N) pairs with N = {res} mod {m}, N <= {Nmax}; classes 1..{m-1} equal in all but {bad}')
    if m == 5:
        nz = {k: e for k, e in eps.items() if e}
        print('nonzero defects eps = N0 - N1 (first 40):', sorted(nz.items())[:40])
        print('defect values seen:', sorted(set(eps.values())))
