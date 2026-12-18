"""Check (exhaustively, small cases) the Lean-style cmove: for adjacent factors P, P+1 the local
matching count min(c_P, r_{P+1} - c_{P+1}) is preserved by every move cmove r d c K."""
import itertools
def sstep(p, x, y):
    mu = min(p[1], x); return (p[0] + (x - mu), p[1] - mu + y)
def scan(r, c, i):
    p = (0, 0)
    for j in range(i): p = sstep(p, r[j] - c[j], c[j])
    return p
def cmove(r, i, c, K):
    if i == 0: return list(c)
    E, F = scan(r, c, i - 1)
    x = r[i - 1] - c[i - 1]; mu = min(F, x); sl = x - mu + c[i - 1]
    out = cmove(r, i - 1, c, mu + max(0, K - sl))
    out[i - 1] = min(K, sl)
    return out
bad = 0; tested = 0
for d in range(2, 6):
    for r in itertools.product(range(4), repeat=d):
        for c in itertools.product(*[range(x + 1) for x in r]):
            E, F = scan(r, c, d)
            for K in range(E + F + 1):
                c2 = cmove(r, d, c, K)
                for P in range(d - 1):
                    tested += 1
                    if min(c[P], r[P + 1] - c[P + 1]) != min(c2[P], r[P + 1] - c2[P + 1]): bad += 1
print('tested', tested, 'violations', bad)
