"""Stage G: Glaisher groups as an explicit rule, inserted between the block rule and the crystal
stage.  For a block-fixed partition with Durfee size d (j = floor(d/2)):
  L1 (doubling): least i in (j/2, j], 2i <= d, with M = s_i + 2 r_{2i} >= m or M == 2.
  L2 (tripling, only if no L1): least i in (j/3, j/2], 3i <= d, 3i not an L1 coordinate,
      with N = s_i + 3 r_{3i} >= 8.
The group's block-fixed partitions are  S' x U, where S' (spectator leftover box) is common and
U = disjoint union over r of B((M - c r) mod m) x B(r)  (c = 2 or 3) depends only on M mod m
(for M >= threshold) -- a fixed finite set with residues equidistributed.
Rule: rotate the U-coordinate by a fixed 5-cycle structure on U (j-th element of residue class
rho -> j-th element of class rho+1, elements ordered by (r, c_i, c_ci)).  Rank +1 mod m.
Everything else: crystal stage (crystal_rule.stage2).  Verifies bijection, order m, rank +1."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import phi
from handover_rules import encode, decode
from crystal_rule import stage2

from functools import lru_cache

def qint(x, m):
    """[x]_zeta as a residue-count vector is awkward; use exact value via cos sums (float)"""
    import cmath
    if x % m == 0: return 0.0
    z = cmath.exp(2j * cmath.pi / m)
    return ((z ** x - z ** (-x)) / (z - 1 / z)).real

def layers(m):
    return [c for c in range(2, m + 1) if c % m in [k for k in range(m) if k not in (1, m - 1)] and c < m] or [2, 3]

@lru_cache(None)
def zero_set(c, m):
    """M with sum_r [M - c r + 1][r + 1] = 0 (r <= m-2, M - c r >= 0), up to large M"""
    Z = set()
    for M in range(0, c * (m - 2) + 3 * m):
        v = sum(qint(M - c * r + 1, m) * qint(r + 1, m) for r in range(m - 1) if M - c * r >= 0)
        if abs(v) < 1e-9: Z.add(M)
    return Z

def qualifies(c, M, m):
    return M >= c * (m - 2) + 3 * m or M in zero_set(c, m)

def gkey(d, s, m):
    j = d // 2
    used = set()
    for c in LAYERS[m]:
        cand = [i for i in range(j // c + 1, j // (c - 1) + 1) if c * i <= d and c * i not in used]
        for i in cand:
            M = s[i - 1] + c * (s[c * i - 1] % m)
            if qualifies(c, M, m): return (c, i, M)
        used |= {c * i for i in cand}
    return None

LAYERS = {5: [2, 3], 7: [2, 3, 4, 5]}

UCACHE = {}
def uset(c, M, m):
    key = (m, c, M) if M < c * (m - 2) else (m, c, 'L', M % m)
    if key in UCACHE: return UCACHE[key]
    els = []
    for r in range(m - 1):
        si = M - c * r
        if si < 0 or si % m == m - 1: continue
        ri = si % m
        for ci in range(ri + 1):
            for cc in range(r + 1):
                els.append((r, ci, cc, ((2 * ci - ri) + (2 * cc - r)) % m))
    byres = defaultdict(list)
    for e in sorted(els): byres[e[3]].append(e)
    sizes = {len(byres[x]) for x in range(m)}
    assert len(sizes) == 1, ('U not equidistributed', c, M)
    nxt = {}
    for rho in range(m):
        for idx, e in enumerate(byres[rho]): nxt[(e[0], e[1], e[2])] = byres[(rho + 1) % m][idx][:3]
    UCACHE[key] = nxt
    return nxt

def stageG(l, m):
    d, r, c, t = encode(l, m)
    s = [m * a + b for a, b in zip(t, r)]
    g = gkey(d, s, m)
    if g is None: return None
    cmul, i, M = g
    k = cmul * i
    nxt = uset(cmul, M, m)
    rr = r[k - 1]
    # recover the member index rr and positions; s_i = M - cmul*rr
    assert s[i - 1] == M - cmul * rr
    r2, ci2, cc2 = nxt[(rr, c[i - 1], c[k - 1])]
    si2 = M - cmul * r2
    r = r[:]; c = c[:]; t = t[:]
    t[i - 1], r[i - 1], c[i - 1] = si2 // m, si2 % m, ci2
    r[k - 1], c[k - 1] = r2, cc2
    return tuple(decode(d, r, c, t, m))

def full(l, m, cache):
    p = phi(l, m)
    if p is not None: return p, 'block'
    q = stageG(l, m)
    if q is not None: return q, 'glaisher'
    q = stage2(l, m, cache)
    if q is not None: return q, 'crystal'
    return l, 'fixed'

if __name__ == '__main__':
    m = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        P = [tuple(x) for x in partitions(n)]; cache = {}
        img = {}; kinds = Counter()
        for l in P:
            q, k = full(l, m, cache); q = tuple(q); img[l] = q; kinds[k] += 1
            assert sum(q) == n
            if k != 'fixed': assert (rank(q) - rank(l) - 1) % m == 0, (l, q, k)
        assert len(set(img.values())) == len(P), 'not a bijection'
        for l in P:
            x = l
            for _ in range(m): x = img[x]
            assert x == l, 'order is not m'
        print(f'mod {m} n={n}: p={len(P)} block={kinds["block"]} glaisher={kinds["glaisher"]} crystal={kinds["crystal"]} fixed={kinds["fixed"]} ({100*kinds["fixed"]/len(P):.2f}%)  [bijection, order {m}, rank+1 verified]', flush=True)
