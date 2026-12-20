"""Stage G*: string pairing across Glaisher-related families (generalises the zero-sum groups).
For a block-fixed partition with Durfee size d >= 2, take the first doubling pair (i, 2i),
i in (j/2, j], for ANY M = s_i + 2 r_{2i}.  The group's members r have pair boxes
B(r_i) x B(r) (r_i = (M - 2r) mod m).  Split every pair box into sl2 strings; cycle
 - strings of length = 0 mod m, and
 - pairs of strings with complementary lengths mod m (sorted canonically),
by a fixed residue table on the U-coordinate (S' fixed).  Elements of unpaired strings go to
the crystal stage on S' x (pair box) with factor order (S' in part-size order, then i, 2i):
S' x W is a subcrystal for any union W of pair-box strings.  Verified: bijection, order m,
rank +1.  Optionally: tripling layer first (zero-sum groups only) is NOT used here."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import phi
from handover_rules import encode, decode
from crystal_rule import string_info, move, top_of

def pair_strings(ri, r):
    """strings of B(ri) x B(r): dict top -> list of elements (ci, cc) in position order (bottom first)"""
    S = defaultdict(list)
    for ci in range(ri + 1):
        for cc in range(r + 1):
            S[top_of((ri, r), (ci, cc))].append((ci, cc))
    out = {}
    for tp, els in S.items():
        # order along the string by position = number of uncancelled '+' (down)
        els.sort(key=lambda e: string_info((ri, r), e)[1])
        out[tp] = els
    return out

UC = {}
def ustructure(M, m, cm=2):
    """Lean-aligned table: strings (r, mu) ordered by r then mu; a string of length = 0 (mod m)
    is cycled alone; a string of length rho is paired with the string of length m - rho having
    the same index in its class; group elements in lexicographic order."""
    key = (m, cm, M) if M < cm * (m - 2) else (m, cm, 'L', M % m)
    if key in UC: return UC[key]
    strs = []
    for r in range(m - 1):
        si = M - cm * r
        if si < 0 or si % m == m - 1: continue
        ri = si % m
        for mu in range(min(ri, r) + 1): strs.append((r, mu, ri + r + 1 - 2 * mu))
    cls = defaultdict(list)
    for st in strs: cls[st[2] % m].append(st)
    def group(st):
        rho = st[2] % m
        if rho == 0: return [st]
        i = cls[rho].index(st); other = cls[m - rho]
        if i < len(other): return [st, other[i]] if rho < m - rho else [other[i], st]
        return None
    res = lambda e: ((2 * e[1] - ((M - cm * e[0]) % m)) + (2 * e[2] - e[0])) % m
    nxt = {}
    for st in strs:
        G = group(st)
        if G is None: continue
        Gs = {(g[0], g[1]) for g in G}
        els = []
        for r in range(m - 1):
            si = M - cm * r
            if si < 0 or si % m == m - 1: continue
            ri = si % m
            for ci in range(ri + 1):
                for cc in range(r + 1):
                    if (r, min(ci, r - cc)) in Gs: els.append((r, ci, cc))
        els.sort()
        byres = defaultdict(list)
        for e in els: byres[res(e)].append(e)
        assert len({len(byres[x]) for x in range(m)}) == 1, 'group not equidistributed'
        for rho in range(m):
            for idx, e in enumerate(byres[rho]): nxt[e] = byres[(rho + 1) % m][idx]
    UC[key] = nxt
    return nxt

def pairs_for(d, layers):
    """admissible pairs (c, i) in order: doubling i in (j/2, j], then tripling i in (j/3, j/2]
    with 3i not a doubling partner, ... (coordinates pairwise disjoint)"""
    j = d // 2; out = []; used = set()
    for cm in layers:
        cand = [i for i in range(j // cm + 1, j // (cm - 1) + 1) if cm * i <= d and cm * i not in used]
        out += [(cm, i) for i in cand]
        used |= {cm * i for i in cand}
    return out

LAYERS = [2, 3]
USE_P = False

def stage_star(l, m):
    d, r, c, t = encode(l, m)
    if d < 2: return None
    s = [m * a + b for a, b in zip(t, r)]
    prs = pairs_for(d, LAYERS)
    for cm, i in prs:
        k = cm * i
        M = s[i - 1] + cm * r[k - 1]
        nxt = ustructure(M, m, cm)
        u = (r[k - 1], c[i - 1], c[k - 1])
        if u in nxt:
            r2, ci2, cc2 = nxt[u]
            si2 = M - cm * r2
            r = r[:]; c = c[:]; t = t[:]
            t[i - 1], r[i - 1], c[i - 1] = si2 // m, si2 % m, ci2
            r[k - 1], c[k - 1] = r2, cc2
            return tuple(decode(d, r, c, t, m)), 'G*'
    # crystal on S' x pair boxes, factor order: others, then the pairs in order
    paired = [x for cm, i in prs for x in (i - 1, cm * i - 1)]
    order = [x for x in range(d) if x not in paired] + paired
    rr = tuple(r[x] for x in order); cc = tuple(c[x] for x in order)
    up, down = string_info(rr, cc)
    L = up + down + 1; pos = down; full = (L // m) * m
    if pos >= full: return None
    uu = pos // m
    newpos = m * uu + ((pos - m * uu + (m + 1) // 2) % m)
    c2 = move(rr, cc, newpos - pos)
    c = c[:]
    for x, v in zip(order, c2): c[x] = v
    return tuple(decode(d, r, c, t, m)), 'crystal'

def full(l, m):
    p = phi(l, m)
    if p is not None: return tuple(p), 'block'
    q = stage_star(l, m)
    if q is not None: return q
    if encode(l, m)[0] < 2:   # d = 1: single chain, crystal = nothing beyond block
        return l, 'fixed'
    return l, 'fixed'

# ---------- stage P*: complementary pairing of global-string leftovers across super-groups ----------
import itertools

def unpaired_strings(M, m, cm):
    """for the group with value M: list of (r, element list) of strings NOT cycled by ustructure"""
    nxt = ustructure(M, m, cm)
    out = []
    for r in range(m - 1):
        si = M - cm * r
        if si < 0 or si % m == m - 1: continue
        ri = si % m
        for tp, els in sorted(pair_strings(ri, r).items()):
            if (r, els[0][0], els[0][1]) not in nxt:
                out.append((r, ri, [(ci, cc) for ci, cc in els]))
    return out

PC = {}
def superpair(l, m):
    d, r, c, t = encode(l, m)
    if d < 2: return None
    s = [m * a + b for a, b in zip(t, r)]
    prs = pairs_for(d, LAYERS)
    paired = [x for cm, i in prs for x in (i - 1, cm * i - 1)]
    others = [x for x in range(d) if x not in paired]
    Ms = [(cm, i, s[i - 1] + cm * r[cm * i - 1], t[cm * i - 1]) for cm, i in prs]
    key = (d, tuple(s[x] for x in others), tuple(Ms))
    if key not in PC:
        # enumerate all elements: (member tuple, S' coords c, pair coords c) as global factor lists
        rS = [r[x] for x in others]
        groups_unp = [unpaired_strings(M, m, cm) for cm, i, M, tt in Ms]
        # member choices: for each pair, choose an unpaired string's member r (and ri)
        member_sets = []
        for unp in groups_unp:
            mem = sorted({(rr, ri) for rr, ri, els in unp})
            member_sets.append((mem, unp))
        strings = []    # list of (sortkey, [elements]) ; element = (member tuple, cvec in order)
        for mtuple in itertools.product(*[ms[0] for ms in member_sets]):
            rr = tuple(rS) + tuple(v for (rm, ri) in mtuple for v in (ri, rm))
            # allowed c for pair coords: elements lying in unpaired strings of that member
            allowed = []
            for (rm, ri), (mem, unp) in zip(mtuple, member_sets):
                allowed.append({e for (r0, ri0, els) in unp if r0 == rm for e in els})
            seen = {}
            for cS in itertools.product(*[range(x + 1) for x in rS]):
                for pc in itertools.product(*[sorted(a) for a in allowed]):
                    cc = tuple(cS) + tuple(v for e in pc for v in e)
                    tp = top_of(rr, cc)
                    seen.setdefault(tp, []).append(cc)
            for tp, els in seen.items():
                els.sort(key=lambda e: string_info(rr, e)[1])
                L = len(els); full = (L // m) * m
                left = els[full:]
                if left: strings.append(((mtuple, tp), rr, left))
        strings.sort(key=lambda z: z[0])
        resf = lambda rr, cc: sum(2 * a - b for a, b in zip(cc, rr)) % m
        by = defaultdict(list)
        for sk, rr, left in strings: by[len(left)].append((sk, rr, left))
        nxt = {}
        for rho in range(1, m):
            if rho < m - rho:
                A, B = by[rho], by[m - rho]
                for a, b in zip(A, B):
                    g = [(a[0][0], a[1], e) for e in a[2]] + [(b[0][0], b[1], e) for e in b[2]]
                    byres = defaultdict(list)
                    for el in sorted(g): byres[resf(el[1], el[2])].append(el)
                    assert len({len(byres[x]) for x in range(m)}) == 1
                    for rr0 in range(m):
                        for idx, el in enumerate(byres[rr0]): nxt[(el[0], el[2])] = byres[(rr0 + 1) % m][idx]
        PC[key] = (nxt, others, prs)
    nxt, others, prs = PC[key]
    # current element
    mtuple = tuple((r[cm * i - 1], r[i - 1]) for cm, i in prs)
    cc = tuple(c[x] for x in others) + tuple(v for cm, i in prs for v in (c[i - 1], c[cm * i - 1]))
    if (mtuple, cc) not in nxt: return None
    m2, rr2, cc2 = nxt[(mtuple, cc)]
    r = r[:]; c = c[:]; t = t[:]
    for x, v in zip(others, cc2[:len(others)]): c[x] = v
    pos = len(others)
    # rebuild pair coordinates from member tuple m2
    for idx, (cm, i) in enumerate(prs):
        rm, ri = m2[idx]
        Mv = [x for x in key_Ms(key) if x[0] == cm and x[1] == i][0][2]
        si2 = Mv - cm * rm
        t[i - 1], r[i - 1] = si2 // m, si2 % m
        r[cm * i - 1] = rm
        c[i - 1], c[cm * i - 1] = cc2[pos + 2 * idx], cc2[pos + 2 * idx + 1]
    return tuple(decode(d, r, c, t, m))

def key_Ms(key): return key[2]

def full2(l, m):
    q, kind = full(l, m)
    if kind != 'fixed': return q, kind
    q = superpair(l, m)
    if q is not None: return q, 'P*'
    return l, 'fixed'

if __name__ == '__main__':
    m = int(sys.argv[1])
    LAYERS[:] = [int(x) for x in sys.argv[2].split(',')]
    sys.argv = sys.argv[1:]
    for n in map(int, sys.argv[2:]):
        P = [tuple(sorted(x, reverse=True)) for x in partitions(n)]
        img = {}; K = Counter()
        for l in P:
            q, kind = (full2 if USE_P else full)(l, m); img[l] = q; K[kind] += 1
            assert sum(q) == n
            if kind != 'fixed': assert (rank(q) - rank(l) - 1) % m == 0, (l, q, kind)
        assert len(set(img.values())) == len(P), 'not a bijection'
        for l in P:
            x = l
            for _ in range(m): x = img[x]
            assert x == l, 'order'
        print(f'mod {m} n={n}: block {K["block"]} G* {K["G*"]} crystal {K["crystal"]} P* {K["P*"]} fixed {K["fixed"]} ({100*K["fixed"]/len(P):.2f}%) [verified]', flush=True)

