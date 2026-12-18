"""Best possible coverage for rules that never leave a Durfee family (d and all s_i fixed):
a family's residue multiset is prod_i C_{s_i}; at most m*min_r of it can be cycled inside the
family. Compare the sum of family residuals with the block rule's fixed set and with the
cross-Durfee residual."""
import sys
sys.path.insert(0, '.')

def chain(s, m):
    v = [0] * m
    for a in range(s + 1): v[(2 * a - s) % m] += 1
    return v

def conv(u, v, m):
    w = [0] * m
    for i, x in enumerate(u):
        if x:
            for j, y in enumerate(v):
                if y: w[(i + j) % m] += x * y
    return w

def families(N, d, maxpart=None):
    """partitions of N into parts <= d, as multiplicity vectors s[1..d]"""
    if maxpart is None: maxpart = d
    if N == 0: yield {}; return
    for p in range(min(N, maxpart), 0, -1):
        for rest in families(N - p, d, p):
            r = dict(rest); r[p] = r.get(p, 0) + 1; yield r

if __name__ == '__main__':
    m = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        fam_res = 0; block_left = 0; total = 0
        d = 1
        while d * d <= n:
            for s in families(n - d * d, d):
                v = [1] + [0] * (m - 1); lft = 1
                for i in range(1, d + 1):
                    si = s.get(i, 0)
                    v = conv(v, chain(si, m), m)
                    lft *= ((si + 1) % m)
                fam_res += sum(v) - m * min(v); block_left += lft; total += sum(v)
            d += 1
        print(f'mod {m} n={n}: p={total}  block-rule fixed={block_left}  best possible within families={fam_res}', flush=True)
