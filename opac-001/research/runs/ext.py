import sys
exec(open('/tmp/psi/psi.py').read().split("m = int(sys.argv[1])")[0])
def run(m, res, top):
    half = (m - 1) // 2
    for n in range(res, top + 1, m):
        N = rank_counts_fast(n); R = max(abs(r) for r in N); psi = {}
        for k in range(R + half, -R - half - 1, -1):
            psi[k] = N.get(k + half, 0) - sum(psi.get(k + half + j, 0) for j in range(-half + 1, half + 1))
        ok = all(psi.get(k, 0) == 0 for k in range(-R - half, -R + half))
        mult = {L: psi.get(L - 1, 0) - psi.get(L + 1, 0) for L in range(1, n + 2)}
        neg = {L: v for L, v in mult.items() if v < 0}
        coef_neg = {k: v for k, v in psi.items() if v < 0}
        print('m=%d n=%3d divisible=%s  negative multiplicities %s  negative coefficients psi_k at k=%s' % (m, n, ok, neg, sorted(coef_neg)))
run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
