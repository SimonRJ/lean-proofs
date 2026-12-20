"""Cumulative per-Durfee defect S_d(x) = sum_{d'<=d} E_{d'}(x) (n = 5k+4, coefficients in Z[alpha]).
Test: is (1 - x^{d-1})(1 - x^d) S_d(x) a single monomial?  Print the first terms."""
import sys
sys.path.insert(0, '.')
from durfee_residual import durfee_rank_counts
from durfee_defects import to_alpha

N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
K = (N - 4) // 5
S = [(0, 0)] * (K + 1)
for d in range(1, 16):
    if d * d > N: break
    t = durfee_rank_counts(d, N, 5)
    E = [to_alpha(t[5 * k + 4]) for k in range(K + 1)]
    S = [(S[k][0] + E[k][0], S[k][1] + E[k][1]) for k in range(K + 1)]
    # multiply by (1 - x^{d-1})(1 - x^d)
    def mulfac(seq, e):
        return [(seq[k][0] - (seq[k - e][0] if k >= e and e > 0 else 0), seq[k][1] - (seq[k - e][1] if k >= e and e > 0 else 0)) for k in range(len(seq))] if e > 0 else [(0, 0)] * len(seq)
    T = S
    if d >= 2: T = mulfac(T, d - 1)
    T = mulfac(T, d)
    valid = K - 0  # coefficients reliable up to K (N bound); ignore tail beyond lowest exponent of next Durfee size
    nz = [(k, v) for k, v in enumerate(T) if v != (0, 0)]
    # contributions of Durfee sizes > d start around k ~ ((d+1)^2 - 4)/5
    cutoff = ((d + 1) ** 2 - 4) // 5
    shown = [(k, v) for k, v in nz if k < cutoff + 40][:10]
    print(f'd={d:2d}: (1-x^{d-1})(1-x^{d}) S_d = ' + ' + '.join(f'({v[0]}{v[1]:+d}a)x^{k}' if v[1] else f'{v[0]}x^{k}' for k, v in shown) + (' ...' if len(nz) > 10 else ''))
