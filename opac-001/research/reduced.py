"""Leftovers of the Durfee block rule = (reduced partition lam', inert tau).
Reduced: in the Durfee decomposition (d; A, B) every part size i <= d occurs at most 3
times in A and B together (mod 7: at most 5 times). Is the rank equidistributed on reduced
partitions of each size N = 4 mod 5 with fixed Durfee size d?"""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import decompose, mults

def is_reduced(l, m=5):
    d, A, B = decompose(l)
    return all(x + y <= m - 2 for x, y in zip(mults(A, d), mults(B, d)))

if __name__ == '__main__':
    for m, res, maxn in [(5, 4, 44), (7, 5, 47)]:
        print(f'== mod {m}')
        for N in range(res, maxn + 1, m):
            byd = defaultdict(Counter); tot = Counter()
            for l in partitions(N):
                if is_reduced(l, m):
                    d = decompose(l)[0]
                    byd[d][rank(l) % m] += 1; tot[rank(l) % m] += 1
            per_d = {d: [c[r] for r in range(m)] for d, c in sorted(byd.items())}
            eq_d = all(len(set(v)) == 1 for v in per_d.values())
            print(f'N={N}: reduced total {sum(tot.values())} residues {[tot[r] for r in range(m)]}; equidistributed for every d: {eq_d}; per d: {per_d}', flush=True)
