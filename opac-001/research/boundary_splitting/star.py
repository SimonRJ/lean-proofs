# Faithful Python transcription of the Lean definitions of starPerm fixedness
# (DurfeeBlocks, Crystal, CrystalOrd, Glaisher, GlaisherStar, GlaisherStarFive/Seven).
from functools import lru_cache

def durfee_data(lam):
    lam = sorted(lam, reverse=True)
    d = 0
    while d < len(lam) and lam[d] >= d + 1:
        d += 1
    a = [0]*d; b = [0]*d
    for i in range(d):
        a[i] = (lam[i] - lam[i+1]) if i + 1 < d else lam[i] - d
    for x in lam[d:]:
        b[x-1] += 1
    return d, a, b

def rank(lam):
    return (max(lam) if lam else 0) - len(lam)

def inblock(m, s, x):
    return x < m * ((s + 1) // m)

def pq(c, p): return c*(p+1) - 1
def cand2(d, p): return d//4 < p+1 <= d//2
def cand3(d, p):
    i = p + 1
    return (d//2//3 < i <= d//4 and 3*i <= d and
            not (3*i % 2 == 0 and d//4 < 3*i//2 <= d//2))

def canon(m, c, M):
    T = {(5,2):6, (5,3):9, (7,2):10, (7,3):15}[(m,c)]
    return M if M < T else T + (M - T) % m

def memberOK(m, c, K, r):
    return r <= m-2 and c*r <= K and (K - c*r) % m != m-1

def strLen(m, c, K, s):
    return (K - c*s[0]) % m + s[0] + 1 - 2*s[1]

@lru_cache(None)
def strList(m, c, K):
    out = []
    for r in range(m-1):
        if memberOK(m, c, K, r):
            for mu in range(min((K - c*r) % m, r) + 1):
                out.append((r, mu))
    return tuple(out)

def strClass(m, c, K, rho):
    return [s for s in strList(m, c, K) if strLen(m, c, K, s) % m == rho]

@lru_cache(None)
def strGroup(m, c, K, s):
    L = strLen(m, c, K, s) % m
    if L == 0: return (s,)
    i = strClass(m, c, K, L).index(s)
    other = strClass(m, c, K, m - L)
    if i < len(other):
        return (s, other[i]) if L < m - L else (other[i], s)
    return None

def UMem(m, c, M, e):
    r, cp, cq = e
    return r <= m-2 and c*r <= M and (M - c*r) % m != m-1 and cp <= (M - c*r) % m and cq <= r

def strOf(e): return (e[0], min(e[1], e[0] - e[2]))

def CMt(m, c, K, e):
    return UMem(m, c, K, e) and strGroup(m, c, K, strOf(e)) is not None

def GPs(m, c, d, a, b, p):
    if not (cand2(d, p) if c == 2 else cand3(d, p)): return False
    q = pq(c, p)
    s = lambda k: a[k] + b[k]
    M = s(p) + c * (s(q) % m)
    e = (s(q) % m, a[p] - m*(s(p)//m), a[q] - m*(s(q)//m))
    return CMt(m, c, canon(m, c, M), e)

def starOrd(d):
    def paired(x):
        return any(cand2(d, q) and x in (q, pq(2, q)) for q in range(d)) or \
               any(cand3(d, q) and x in (q, pq(3, q)) for q in range(d))
    o = [x for x in range(d) if not paired(x)]
    for q in range(d):
        if cand2(d, q): o += [q, pq(2, q)]
    for q in range(d):
        if cand3(d, q): o += [q, pq(3, q)]
    return o

def scan(rs, cs):
    E = F = 0
    for r, c in zip(rs, cs):
        x, y = r - c, c
        mn = min(F, x)
        E, F = E + (x - mn), F - mn + y
    return E, F

def base(m, s): return m * ((s + 1) // m)

def block_fixed(m, d, a, b):
    return all(not inblock(m, a[j] + b[j], a[j]) for j in range(d))

def crystalAtO(m, d, a, b):
    if not block_fixed(m, d, a, b): return False
    o = starOrd(d)
    rs = [a[j] + b[j] - base(m, a[j] + b[j]) for j in o]
    cs = [a[j] - base(m, a[j] + b[j]) for j in o]
    E, F = scan(rs, cs)
    return inblock(m, E + F, F)

def star_fixed_data(m, d, a, b):
    """True iff starPerm (m = 5 or 7) fixes the partition with Durfee data (d, a, b)."""
    if not block_fixed(m, d, a, b): return False
    if any(GPs(m, 2, d, a, b, p) for p in range(d)): return False
    if any(GPs(m, 3, d, a, b, p) for p in range(d)): return False
    return not crystalAtO(m, d, a, b)

def star_fixed(m, lam):
    d, a, b = durfee_data(lam)
    return star_fixed_data(m, d, a, b)

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield []; return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest
