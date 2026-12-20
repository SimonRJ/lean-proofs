"""Per-Durfee-size defects E_d(n) = sum_{lambda |- n, Durfee d} zeta^rank, in Z[alpha] (a + b alpha),
for n = 5k+4. ASD <=> sum_d E_d(n) = 0. Print E_d as series in k."""
import sys
sys.path.insert(0, '.')
from durfee_residual import durfee_rank_counts

def to_alpha(v):
    # v = residue counts for m = 5; zeta-sum = v0 + (v1+v4) alpha + (v2+v3)(-1-alpha)
    assert v[1] == v[4] and v[2] == v[3]
    return (v[0] - v[2], v[1] - v[2])

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 210
    ks = list(range(0, (N - 4) // 5 + 1))
    tabs = {}
    for d in range(1, 15):
        if d * d > N: break
        t = durfee_rank_counts(d, N, 5)
        tabs[d] = [to_alpha(t[5 * k + 4]) for k in ks]
    for d, row in tabs.items():
        nz = [(k, v) for k, v in zip(ks, row) if v != (0, 0)]
        print(f'd={d:2d}: ' + ', '.join(f'k{k}:{v[0]}{v[1]:+d}a' if v[1] else f'k{k}:{v[0]}' for k, v in nz[:16]))
    tot = [(sum(tabs[d][i][0] for d in tabs), sum(tabs[d][i][1] for d in tabs)) for i in range(len(ks))]
    print('sum over d (should be 0):', set(tot))
