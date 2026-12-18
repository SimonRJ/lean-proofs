"""Durfee-multiplicity block rule.
lambda <-> (d; A, B): d = Durfee size, A = conjugate of the part right of the square
(parts <= d), B = the part below the square (parts <= d). rank = len(A) - len(B).
For each part size i <= d let a_i = mult_i(A), b_i = mult_i(B), s_i = a_i + b_i.
Fixing d and all s_i (a 'fibre'), rank = sum_i (2 a_i - s_i): a product of chains.
Rule: take the smallest i whose a_i lies in a complete block of 5 consecutive values of
[0, s_i] (blocks from the bottom), and rotate a_i by +3 inside its block (rank +6 or -4).
Leftovers: a_i in the remainder of every chain."""
import sys
from collections import Counter
sys.path.insert(0, '.')
from refine import partitions, rank, conj

def durfee(l): return sum(1 for i, x in enumerate(l) if x >= i + 1)

def decompose(l):
    d = durfee(l)
    right = [x - d for x in l[:d] if x > d]          # alpha, at most d rows
    A = conj(tuple(right)) if right else ()          # parts <= d
    B = tuple(l[d:])                                 # parts <= d
    return d, A, B

def compose(d, A, B):
    alpha = conj(tuple(sorted(A, reverse=True))) if A else ()
    rows = [d + (alpha[i] if i < len(alpha) else 0) for i in range(d)] + sorted(B, reverse=True)
    return tuple(rows)

def mults(p, d): c = Counter(p); return [c.get(i, 0) for i in range(1, d + 1)]

def phi(l, m=5, mode='low'):
    """Returns phi(l) or None if l is a leftover."""
    d, A, B = decompose(l)
    a = mults(A, d); b = mults(B, d); s = [x + y for x, y in zip(a, b)]
    for i in range(d):
        full = (s[i] + 1) // m * m             # number of values in complete blocks
        if mode == 'low':
            lo, hi = 0, full                     # blocks occupy [0, full)
        else:                                    # 'high': blocks occupy [s+1-full, s]
            lo, hi = s[i] + 1 - full, s[i] + 1
        if lo <= a[i] < hi:
            u = (a[i] - lo) // m
            na = lo + m * u + ((a[i] - lo - m * u + 3) % m) if m == 5 else lo + m * u + ((a[i] - lo - m * u + (m + 1) // 2) % m)
            delta = na - a[i]
            a2 = a[:]; b2 = b[:]; a2[i] += delta; b2[i] -= delta
            A2 = [k + 1 for k in range(d) for _ in range(a2[k])]
            B2 = [k + 1 for k in range(d) for _ in range(b2[k])]
            return compose(d, A2, B2)
    return None

if __name__ == '__main__':
    for m, ns in [(5, [4, 9, 14, 19, 24, 29, 34, 39]), (7, [5, 12, 19, 26, 33])]:
        for n in ns:
            P = list(partitions(n)); left = []
            ok = True
            for l in P:
                assert compose(*decompose(l)) == l
                t = phi(l, m)
                if t is None: left.append(l); continue
                if (rank(t) - rank(l) - 1) % m: ok = False
            # check phi is a bijection of period m on its domain
            dom = [l for l in P if phi(l, m) is not None]
            for l in dom:
                x = l
                for _ in range(m): x = phi(x, m)
                assert x == l
            cnt = Counter(rank(l) % m for l in left)
            print(f'mod {m} n={n}: p(n)={len(P)}  natural cycle covers {len(dom)} ({100*len(dom)/len(P):.1f}%), leftovers {len(left)}  rank residues of leftovers {[cnt[r] for r in range(m)]}  rank-step ok={ok}', flush=True)

def blocks_sym(s, m=5):
    """Reflection-symmetric block system on [0, s]: pairs of blocks from both ends, plus a
    central block of m consecutive values when the middle segment has odd length >= m.
    Returns a dict value -> (block_start, list_of_block_values)."""
    nb = (s + 1) // m
    out = {}
    k = nb // 2
    for u in range(k):
        lo = m * u; blk = list(range(lo, lo + m))
        for v in blk: out[v] = blk
        blk2 = [s - v for v in blk][::-1]
        for v in blk2: out[v] = blk2
    mid_lo, mid_hi = m * k, s - m * k
    L = mid_hi - mid_lo + 1
    if L >= m and L % 2 == 1:
        c = (mid_lo + mid_hi) // 2; blk = list(range(c - m // 2, c + m // 2 + 1))
        for v in blk: out[v] = blk
    return out

def phi_sym(l, m=5):
    d, A, B = decompose(l)
    a = mults(A, d); b = mults(B, d); s = [x + y for x, y in zip(a, b)]
    step = 3 if m == 5 else (m + 1) // 2
    for i in range(d):
        bl = blocks_sym(s[i], m)
        if a[i] in bl:
            blk = bl[a[i]]
            # go to the block element whose residue is a + step (mod m)
            target = [v for v in blk if (v - a[i] - step) % m == 0][0]
            delta = target - a[i]
            a2 = a[:]; b2 = b[:]; a2[i] += delta; b2[i] -= delta
            A2 = [k + 1 for k in range(d) for _ in range(a2[k])]
            B2 = [k + 1 for k in range(d) for _ in range(b2[k])]
            return compose(d, A2, B2)
    return None
