"""Stage P**: complementary pairing of leftover string pieces across a whole bucket
(d, complete blocks T, weight w), after block + G* + reordered crystal (+ optional P*).
Each fixed element lies in the incomplete piece of its global string (crystal order: others,
then pairs). Pieces of complementary lengths are paired in canonical order within the bucket and
cycled by a residue table.  Verifies bijection / order / rank +1 and reports what is left."""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
from handover_rules import encode
from crystal_rule import string_info, top_of

def bucket_and_piece(l, m):
    d, r, c, t = encode(l, m)
    s = [m * a + b for a, b in zip(t, r)]
    prs = GS.pairs_for(d, GS.LAYERS) if d >= 2 else []
    paired = [x for cm, i in prs for x in (i - 1, cm * i - 1)]
    others = [k for k in range(d) if k not in paired]
    T = tuple((cm, i, t[cm * i - 1]) for cm, i in prs) + tuple((k, t[k]) for k in others)
    w = sum(i * (s[i - 1] + cm * r[cm * i - 1]) for cm, i in prs) + sum((k + 1) * r[k] for k in others)
    order = others + paired
    rr = tuple(r[x] for x in order); cc = tuple(c[x] for x in order)
    up, down = string_info(rr, cc); L = up + down + 1; full = (L // m) * m
    piece = (tuple(s), top_of(rr, cc))          # family + string top identify the piece
    return (d, T, w), piece, L - full

if __name__ == '__main__':
    m = int(sys.argv[1]); usep = sys.argv[2] == 'P'; GS.LAYERS[:] = [2, 3]
    for n in map(int, sys.argv[3:]):
        P = [tuple(sorted(x, reverse=True)) for x in partitions(n)]
        img = {}; K = Counter(); fixed = []
        for l in P:
            q, kind = (GS.full2 if usep else GS.full)(l, m)
            img[l] = q; K[kind] += 1
            if kind == 'fixed': fixed.append(l)
        buckets = defaultdict(lambda: defaultdict(list)); plen = {}
        for l in fixed:
            bk, pc, ln = bucket_and_piece(l, m)
            buckets[bk][pc].append(l); plen[(bk, pc)] = ln
        moved = 0
        for bk, pieces in buckets.items():
            by = defaultdict(list)
            for pc in sorted(pieces):
                assert len(pieces[pc]) == plen[(bk, pc)], 'piece not complete'
                by[plen[(bk, pc)]].append(pc)
            for rho in range(1, m):
                if rho < m - rho:
                    for a, b in zip(by[rho], by[m - rho]):
                        els = sorted(pieces[a] + pieces[b])
                        byres = defaultdict(list)
                        for e in els: byres[rank(e) % m].append(e)
                        assert len({len(byres[x]) for x in range(m)}) == 1
                        for x in range(m):
                            for idx, e in enumerate(byres[x]): img[e] = byres[(x + 1) % m][idx]
                        moved += len(els)
        assert len(set(img.values())) == len(P)
        for l in P:
            x = l
            for _ in range(m): x = img[x]
            assert x == l
        for l in P:
            if img[l] != l: assert (rank(img[l]) - rank(l) - 1) % m == 0
        left = sum(1 for l in P if img[l] == l)
        print(f'mod {m} n={n} ({"P*+" if usep else ""}P**): P** moved {moved}, fixed {left} ({100*left/len(P):.3f}%) [verified]', flush=True)
