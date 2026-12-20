"""Explicit stage-2 rule: sl2 crystal strings on the block rule's leftover boxes.

A partition fixed by the Durfee block rule has, for each part size i <= d,
  s_i = m t_i + r_i  (0 <= r_i <= m-2),   a_i = m t_i + c_i  (0 <= c_i <= r_i).
Inside its family (d, s fixed) the leftover box is the tensor product of strings of lengths
r_i + 1 with coordinates c_i; the box weight is sum_i (2c_i - r_i) and rank = const + weight.

Crystal operators (Kashiwara signature rule, factors ordered by part size i):
  for each factor write eps_i = r_i - c_i minus signs, then phi_i = c_i plus signs;
  cancel adjacent '+-' pairs; e raises the factor of the rightmost uncancelled '-',
  f lowers the factor of the leftmost uncancelled '+'.
Stage 2: move along the string inside complete blocks of m (by (m+1)/2 positions);
leftovers of strings of complementary lengths r, m-r are paired (strings ordered by their
highest-weight element) and cycled by residue.  Everything else stays fixed."""
import sys
from collections import defaultdict
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import decompose, phi
from handover_rules import encode, decode

def signature(r, c):
    seq = []
    for j in range(len(r)):
        seq += [('-', j)] * (r[j] - c[j]) + [('+', j)] * c[j]
    stack = []
    for sym in seq:
        if sym[0] == '-' and stack and stack[-1][0] == '+': stack.pop()
        else: stack.append(sym)
    minus = [j for s, j in stack if s == '-']; plus = [j for s, j in stack if s == '+']
    return minus, plus          # reduced word is  - ... - + ... +

def e_op(r, c):
    minus, plus = signature(r, c)
    if not minus: return None
    c = list(c); c[minus[-1]] += 1; return tuple(c)

def f_op(r, c):
    minus, plus = signature(r, c)
    if not plus: return None
    c = list(c); c[plus[0]] -= 1; return tuple(c)

def string_info(r, c):
    minus, plus = signature(r, c)
    return len(minus), len(plus)      # up, down

def top_of(r, c):
    while True:
        n = e_op(r, c)
        if n is None: return c
        c = n

def move(r, c, k):
    for _ in range(abs(k)):
        c = e_op(r, c) if k > 0 else f_op(r, c)
    return c

def stage2(l, m, cache):
    """image of a block-rule-fixed partition under the crystal stage, or None if it stays fixed"""
    d, rr, cc, tt = encode(l, m)
    key = (d, tuple(rr), tuple(tt))
    r = tuple(rr); c = tuple(cc)
    up, down = string_info(r, c)
    L = up + down + 1; pos = down
    full = (L // m) * m
    step = (m + 1) // 2
    if pos < full:
        u = pos // m
        newpos = m * u + ((pos - m * u + step) % m)
        c2 = move(r, c, newpos - pos)
        return decode(d, list(r), list(c2), list(tt), m)
    # leftover of its string: pair with complementary string in the same family
    if key not in cache:
        # enumerate all box elements, group strings by highest-weight element
        import itertools
        tops = set()
        for cand in itertools.product(*[range(x + 1) for x in r]):
            tops.add(top_of(r, cand))
        bylen = defaultdict(list)
        for tp in sorted(tops):
            upt, downt = string_info(r, tp)
            Lt = downt + 1
            if Lt % m: bylen[Lt % m].append(tp)
        pairs = {}
        for rho in range(1, m):
            if rho < m - rho:
                A = bylen[rho]; B = bylen[m - rho]
                for x, y in zip(A, B): pairs[x] = (x, y); pairs[y] = (x, y)
        cache[key] = pairs
    pairs = cache[key]
    tp = top_of(r, c)
    if tp not in pairs: return None
    x, y = pairs[tp]
    # the leftover elements of strings x and y (positions >= full of each string)
    elems = []
    for t0 in (x, y):
        Lt = string_info(r, t0)[1] + 1
        fullt = (Lt // m) * m
        for p in range(fullt, Lt):
            elems.append(move(r, t0, -(Lt - 1 - p)))       # element at position p
    wt = lambda cv: sum(2 * ci - ri for ci, ri in zip(cv, r)) % m
    target = (wt(c) + 1) % m
    cands = [e_ for e_ in elems if wt(e_) == target]
    assert len(cands) == 1, 'paired leftovers are not a complete residue system'
    return decode(d, list(r), list(cands[0]), list(tt), m)

def full_rule(l, m, cache):
    p = phi(l, m)
    if p is not None: return p, 'block'
    q = stage2(l, m, cache)
    if q is not None: return q, 'crystal'
    return l, 'fixed'

if __name__ == '__main__':
    m = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        P = list(partitions(n)); cache = {}
        img = {}; kinds = defaultdict(int)
        for l in P:
            q, k = full_rule(l, m, cache); img[l] = q; kinds[k] += 1
            assert sum(q) == n
            if k == 'crystal':
                assert decompose(q)[0] == decompose(l)[0]
                assert phi(q, m) is None
                assert (rank(q) - rank(l) - 1) % m == 0
        assert len(set(img.values())) == len(P), 'not a bijection'
        for l in P:
            x = l
            for _ in range(m): x = img[x]
            assert x == l, 'order is not m'
        print(f'mod {m} n={n}: p={len(P)} block={kinds["block"]} crystal={kinds["crystal"]} still fixed={kinds["fixed"]}  [bijection, order {m}, rank+1 verified]', flush=True)
