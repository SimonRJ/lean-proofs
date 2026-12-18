"""After block rule + crystal strings, each family leaves unpaired string leftovers ('atoms')
of length rho in {1..m-1}, residues {-(rho-1),...,rho-1}. Count atoms per Durfee size d,
and compare 'pair rho with m-rho across families of the same d' with the cross-Durfee
residual (the irreducible minimum)."""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from family_residual import families
from crystal_strings import cg_lengths

def atoms_per_d(n, m):
    out = defaultdict(Counter)
    d = 1
    while d * d <= n:
        for s in families(n - d * d, d):
            svec = [s.get(i, 0) for i in range(1, d + 1)]
            rs = [(si + 1) % m for si in svec]
            if 0 in rs: continue
            strings = cg_lengths([r for r in rs if r > 1]) if any(r > 1 for r in rs) else Counter({1: 1})
            cnt = Counter()
            for L, mult in strings.items():
                if L % m: cnt[L % m] += mult
            for rho in range(1, m):
                if rho < m - rho:
                    p = min(cnt[rho], cnt[m - rho]); cnt[rho] -= p; cnt[m - rho] -= p
            for rho, c in cnt.items():
                if c: out[d][rho] += c
        d += 1
    return out

if __name__ == '__main__':
    m = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        A = atoms_per_d(n, m)
        tot_left = 0; desc = []
        for d in sorted(A):
            cnt = Counter(A[d]); left_d = 0
            for rho in range(1, m):
                if rho < m - rho:
                    p = min(cnt[rho], cnt[m - rho]); cnt[rho] -= p; cnt[m - rho] -= p
            left_d = sum(rho * c for rho, c in cnt.items())
            tot_left += left_d
            desc.append(f'd{d}:' + ','.join(f'{rho}x{A[d][rho]}' for rho in sorted(A[d]) if A[d][rho]))
        print(f'mod {m} n={n}: atoms ' + ' '.join(desc) + f' | after pairing within each d: {tot_left} left', flush=True)
