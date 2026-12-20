"""Exact test of the handover's rules D (single chain, i = m, compensated by t_1) and
E (three chains 1+2=3) on actual partitions, applied after the Lean-proven block rule.
Exceptional encoding (block rule's fixed set): s_i = m t_i + r_i (0<=r_i<=m-2),
a_i = m t_i + c_i (0<=c_i<=r_i).  rank = sum_i (2 a_i - s_i).
Checks for every rule: size preserved, Durfee size preserved, image exceptional, rank +1 mod m,
order m, and that the composite (block rule, then D, then E) is a bijection."""
import sys
from collections import Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import decompose, compose, mults, phi

def encode(l, m):
    d, A, B = decompose(l)
    a = mults(A, d); b = mults(B, d)
    s = [x + y for x, y in zip(a, b)]
    t = [x // m for x in s]; r = [x % m for x in s]
    c = [x - m * ti for x, ti in zip(a, t)]
    return d, r, c, t

def decode(d, r, c, t, m):
    a = [m * ti + ci for ti, ci in zip(t, c)]
    b = [ri - ci for ri, ci in zip(r, c)]
    assert all(x >= 0 for x in a + b), (r, c, t)
    A = [k + 1 for k in range(d) for _ in range(a[k])]
    B = [k + 1 for k in range(d) for _ in range(b[k])]
    return compose(d, A, B)

def is_exceptional(l, m): return phi(l, m) is None

def rule_D(l, m):
    """Handover rule D with i = m (index m-1 in 0-based lists). Returns image or None."""
    d, r, c, t = encode(l, m)
    i = m - 1
    if d < m: return None
    L = r[i] + t[0]
    if L < max(r[i], m - 2 - r[i]): return None
    s = min(r[i], m - 2 - r[i])
    u = c[i] if r[i] == s else s + 1 + c[i]
    u2 = (u + (m + 1) // 2) % m
    if u2 <= s: r2, c2 = s, u2
    else: r2, c2 = m - 2 - s, u2 - s - 1
    r = r[:]; c = c[:]; t = t[:]
    r[i], c[i] = r2, c2; t[0] = L - r2
    return decode(d, r, c, t, m)

def rule_E(l, m, ijk=(1, 2, 3)):
    """Handover rule E: chains i+j=k. A: (r_i,r_j,r_k)=(0,0,m-2); B: (m-2,m-2,0)."""
    d, r, c, t = encode(l, m)
    i, j, k = [x - 1 for x in ijk]
    if d < ijk[2]: return None
    M = m - 2
    contrib = lambda cc, rr: (2 * cc - rr) % m        # chain rank contribution mod m
    if (r[i], r[j], r[k]) == (0, 0, M):
        x, y = contrib(c[k], M), 0
    elif (r[i], r[j], r[k]) == (M, M, 0):
        x, y = contrib(c[i], M), contrib(c[j], M)
    else:
        return None
    y2 = (y + 1) % m
    inv = lambda val: [cc for cc in range(M + 1) if contrib(cc, M) == val][0]
    r = r[:]; c = c[:]
    if y2 == 0:
        r[i], r[j], r[k] = 0, 0, M; c[i] = c[j] = 0; c[k] = inv(x)
    else:
        r[i], r[j], r[k] = M, M, 0; c[i] = inv(x); c[j] = inv(y2); c[k] = 0
    return decode(d, r, c, t, m)

def composite(l, m, use_D=True, use_E=True):
    p = phi(l, m)
    if p is not None: return p, 'block'
    if use_D:
        q = rule_D(l, m)
        if q is not None: return q, 'D'
    if use_E:
        q = rule_E(l, m)
        if q is not None: return q, 'E'
    return l, 'fixed'

if __name__ == '__main__':
    m = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        P = list(partitions(n)); Pset = set(P)
        img = {}; kind = Counter()
        for l in P:
            q, k = composite(l, m); img[l] = q; kind[k] += 1
            assert q in Pset and sum(q) == n
            if k in ('D', 'E'):
                assert decompose(q)[0] == decompose(l)[0], 'Durfee size changed'
                assert is_exceptional(q, m), 'image not exceptional'
                assert (rank(q) - rank(l) - 1) % m == 0, 'rank step wrong'
        assert len(set(img.values())) == len(P), 'not a bijection'
        for l in P:
            x = l
            for _ in range(m): x = img[x]
            assert x == l, 'order is not m'
        exc = sum(1 for l in P if is_exceptional(l, m))
        print(f'mod {m} n={n}: p={len(P)} exceptional={exc} ({100*exc/len(P):.2f}%)  moved by D={kind["D"]} by E={kind["E"]}  still fixed={kind["fixed"]} ({100*kind["fixed"]/len(P):.2f}%)  [all checks passed]', flush=True)
