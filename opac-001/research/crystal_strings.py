"""Within-family strategies (exact totals over all families of size n):
 (a) block rule (lines in the first eligible coordinate)             -> fixed sum prod r_i
 (b) block rule, then sl2 Clebsch-Gordan strings on each leftover box, blocks along strings,
     and pairing of complementary leftovers (lengths r and m-r)
 (c) Clebsch-Gordan strings of the whole family + blocks + complementary pairing
 (d) family optimum  sum (N_r - m*min N_r)
A string of length L leaves r = L mod m elements with centred residues {-(r-1),...,r-1};
leftovers of lengths r and m-r combine into a complete residue system."""
import sys
from collections import Counter
sys.path.insert(0, '.')
from family_residual import families, chain, conv

def weights_poly(lengths):
    """exact weight multiplicities of tensor product of strings with given lengths (dims)"""
    w = Counter({0: 1})
    for L in lengths:
        k = L - 1; nw = Counter()
        for x, c in w.items():
            for a in range(L): nw[x + 2 * a - k] += c
        w = nw
    return w

def cg_lengths(lengths):
    """multiset of irreducible string lengths (k+1) in the tensor product"""
    w = weights_poly(lengths)
    out = Counter()
    for k in sorted([x for x in w if x >= 0]):
        mult = w[k] - w.get(k + 2, 0)
        if mult: out[k + 1] += mult
    return out

def leftover_after_pairing(strings, m):
    cnt = Counter()
    for L, mult in strings.items():
        r = L % m
        if r: cnt[r] += mult
    left = 0
    for r in range(1, m):
        if r < m - r:
            p = min(cnt[r], cnt[m - r]); left += r * (cnt[r] - p) + (m - r) * (cnt[m - r] - p)
        elif r == m - r:
            pass
    return left

if __name__ == '__main__':
    m = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        A = B = C = D = 0; tot = 0
        d = 1
        while d * d <= n:
            for s in families(n - d * d, d):
                svec = [s.get(i, 0) for i in range(1, d + 1)]
                # (a)
                rs = [(si + 1) % m for si in svec]
                boxa = 1
                for r in rs: boxa *= r
                A += boxa
                # (b): leftover box = tensor product of strings of lengths r_i (only if all r_i>0)
                if boxa:
                    B += leftover_after_pairing(cg_lengths([r for r in rs if r > 1]), m) if any(r > 1 for r in rs) else 1
                # (c)
                C += leftover_after_pairing(cg_lengths([si + 1 for si in svec]), m)
                # (d)
                v = [1] + [0] * (m - 1)
                for si in svec: v = conv(v, chain(si, m), m)
                D += sum(v) - m * min(v); tot += sum(v)
            d += 1
        print(f'mod {m} n={n}: p={tot}  (a) block={A}  (b) block+CG+pairing={B}  (c) CG+pairing={C}  (d) optimum={D}', flush=True)
