import sys, itertools
sys.path.insert(0, '/home/claude/work')
from star import *

def thresholds(m, c):
    """For each local pair state (r_p, r_q, c_p, c_q), the membership sequence of
    CMt(canon(m t + r_p + c r_q), e) in t, and the least T* after which it is constant."""
    T = {(5,2):6, (5,3):9, (7,2):10, (7,3):15}[(m,c)]
    out = {}
    for rp in range(m-1):
        for rq in range(m-1):
            for cp in range(rp+1):
                for cq in range(rq+1):
                    e = (rq, cp, cq)
                    seq = [CMt(m, c, canon(m, c, m*t + rp + c*rq), e) for t in range(6)]
                    Tst = next(t for t in range(6) if m*t + rp + c*rq >= T)  # key-stable from here
                    star = Tst
                    while star > 0 and seq[star-1] == seq[Tst]:
                        star -= 1
                    out[(rp, rq, cp, cq)] = (seq, Tst, star)
    return out

def lower_pairs(d):
    return [(2, p, pq(2, p)) for p in range(d) if cand2(d, p)] + \
           [(3, p, pq(3, p)) for p in range(d) if cand3(d, p)]

def regions(m, d):
    """Canonical decomposition of the starPerm residual at Durfee size d.
    Yields (rvec, cvec, lowspec) where lowspec maps lower index p -> ('pt', v) or ('tail', T)."""
    LP = lower_pairs(d)
    thr = {c: thresholds(m, c) for c in (2, 3)}
    box = []
    for rs in itertools.product(range(m-1), repeat=d):
        for cs in itertools.product(*[range(r+1) for r in rs]):
            box.append((rs, cs))
    for rs, cs in box:
        # crystal condition (t-independent): use t = 0 data
        a = list(cs); b = [r - c for r, c in zip(rs, cs)]
        if crystalAtO(m, d, a, b):
            continue
        choices = []
        ok = True
        for c, p, q in LP:
            seq, Tst, star = thr[c][(rs[p], rs[q], cs[p], cs[q])]
            opts = [('pt', v) for v in range(star) if not seq[v]]
            if not seq[Tst]:
                opts.append(('tail', star))
            if not opts:
                ok = False; break
            choices.append([(p, o) for o in opts])
        if not ok: continue
        for combo in itertools.product(*choices):
            yield rs, cs, dict(combo)

def region_count_table(m, d, N):
    """count[n][rho] from the region decomposition, sizes n <= N."""
    from collections import defaultdict
    cnt = defaultdict(lambda: [0]*m)
    LP = {p for _, p, _ in lower_pairs(d)}
    for rs, cs, spec in regions(m, d):
        C = d*d + sum((j+1)*rs[j] for j in range(d))
        rho = sum(2*cs[j] - rs[j] for j in range(d)) % m
        fixed_t = {}; free = []
        for j in range(d):
            if j in spec:
                kind, v = spec[j]
                fixed_t[j] = v
                if kind == 'tail': free.append(j)
            else:
                free.append(j)
        C0 = C + sum(m*(j+1)*v for j, v in fixed_t.items())
        if C0 > N: continue
        # count solutions of sum over free j of m(j+1) u_j = n - C0
        ws = [m*(j+1) for j in free]
        ways = [0]*(N - C0 + 1); ways[0] = 1
        for w in ws:
            for x in range(w, len(ways)):
                ways[x] += ways[x-w]
        for x, wv in enumerate(ways):
            if wv: cnt[C0 + x][rho] += wv
    return cnt

if __name__ == '__main__':
    m = int(sys.argv[1]); N = int(sys.argv[2])
    for c in (2, 3):
        th = thresholds(m, c)
        diff = {k: v for k, v in th.items() if v[2] > 0}
        print(f"m={m} c={c}: local states {len(th)}, with t-dependence {len(diff)}, "
              f"max key threshold {max(v[1] for v in th.values())}, max exact threshold {max(v[2] for v in th.values())}")
        for k, v in sorted(diff.items()):
            print("   state (rp,rq,cp,cq)=", k, "member seq t=0..5:", ''.join('1' if x else '0' for x in v[0]), "exact T*=", v[2])
