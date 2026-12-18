"""Family values. A Durfee family (d; s_1..s_d) evaluates at a primitive m-th root zeta to
prod_i [s_i+1], and [s+1] depends only on r = s mod m with [m-j] = -[j].
So a nonzero family has value  eps * prod_j [j]^{k_j}  (j = 2..(m-1)/2), a signed monomial.
Count, per Durfee size d, families by (eps, k); 'negation matching' pairs equal monomials of
opposite sign. Report the net signed monomial counts that a sign-reversing involution on
families would leave."""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from family_residual import families

def key_of(svec, m):
    h = (m - 1) // 2
    eps = 1; k = [0] * (h + 1)
    for s in svec:
        j = s % m + 1               # [j], j in 1..m
        if j == m: return None
        if j > h: eps = -eps; j = m - j
        k[j] += 1
    return eps, tuple(k[2:])

if __name__ == '__main__':
    m = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        line = []; tot_fam = 0; tot_net = 0
        d = 1
        while d * d <= n:
            C = Counter(); nz = 0
            for s in families(n - d * d, d):
                kk = key_of([s.get(i, 0) for i in range(1, d + 1)], m)
                if kk is None: continue
                nz += 1; C[kk[1]] += kk[0]
            net = {k: v for k, v in C.items() if v}
            tot_fam += nz; tot_net += sum(abs(v) for v in net.values())
            line.append(f'd{d}: {nz} nonzero fam, net ' + (' '.join(f'{v:+d}*{list(k)}' for k, v in sorted(net.items())) or '0'))
            d += 1
        print(f'mod {m} n={n}: {tot_fam} nonzero families -> {tot_net} after negation matching', flush=True)
        for x in line: print('   ', x)
