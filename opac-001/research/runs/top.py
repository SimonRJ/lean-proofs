import sys
sys.argv = ['x', '5', '4', '4']
exec(open('/tmp/psi/psi.py').read().split("m = int(sys.argv[1])")[0])
def psi_mult(m, n):
    half = (m - 1) // 2
    N = rank_counts_fast(n); R = max(abs(r) for r in N); psi = {}
    for k in range(R + half, -R - half - 1, -1):
        psi[k] = N.get(k + half, 0) - sum(psi.get(k + half + j, 0) for j in range(-half + 1, half + 1))
    hw = {L: N.get(L - 1, 0) - N.get(L + 1, 0) for L in range(1, n + 2)}
    mult = {L: psi.get(L - 1, 0) - psi.get(L + 1, 0) for L in range(1, n + 2)}
    return mult, hw
for m, ns in ((5, (39, 44, 49, 54)), (7, (47, 54, 61))):
    print('m=%d: multiplicity of [n-j] in psi, j=0..24' % m)
    for n in ns:
        mult, hw = psi_mult(m, n)
        print('  n=%d psi :' % n, [mult.get(n - j, 0) for j in range(25)])
    for n in ns[:1]:
        mult, hw = psi_mult(m, n)
        print('  n=%d chi :' % n, [hw.get(n - j, 0) for j in range(25)])
