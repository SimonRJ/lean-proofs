"""Which natural statistics s have rank mod m equidistributed on every fibre of s?
If s passes, a rank cycle could in principle preserve s. Data only, no proofs."""
import sys
from collections import defaultdict, Counter

def partitions(n, k=None):
    if k is None: k = n
    if n == 0:
        yield (); return
    for j in range(min(n, k), 0, -1):
        for t in partitions(n - j, j):
            yield (j,) + t

def conj(l):
    return tuple(sum(1 for x in l if x > i) for i in range(l[0])) if l else ()

def rank(l): return (l[0] if l else 0) - len(l)

def durfee(l): return sum(1 for i, x in enumerate(l) if x >= i + 1)

def agcrank(l):
    w = l.count(1)
    if w == 0: return l[0] if l else 0
    return sum(1 for x in l if x > w) - w

def bgrank(l): return sum((-1) ** i * (x % 2) for i, x in enumerate(l))

def nodd(l): return sum(x % 2 for x in l)
def srank(l): return nodd(l) - nodd(conj(l))

def abacus(l, t):
    # beta numbers with N beads, N multiple of t and >= len(l)
    N = t * ((len(l) + t) // t)
    beta = [ (l[i] if i < len(l) else 0) + (N - 1 - i) for i in range(N)]
    runners = [sorted(b // t for b in beta if b % t == r) for r in range(t)]
    counts = [len(x) for x in runners]
    base = N // t
    vec = tuple(c - base for c in counts)
    # quotient: for each runner, positions -> partition
    quot = []
    for r in range(t):
        pos = sorted(runners[r], reverse=True)
        k = len(pos)
        quot.append(tuple(p - (k - 1 - i) for i, p in enumerate(pos) if p - (k - 1 - i) > 0))
    return vec, tuple(quot)

def core_vec(l, t): return abacus(l, t)[0]
def quot_sizes(l, t): return tuple(sum(q) for q in abacus(l, t)[1])

STATS = {
    'durfee': durfee,
    'nparts': len,
    'largest': lambda l: l[0],
    'agcrank_mod': None,  # filled per modulus
    'bgrank': bgrank,
    'srank_mod4': lambda l: srank(l) % 4,
    'nodd': nodd,
    'ndistinct': lambda l: len(set(l)),
    'core': None, 'quot_sizes': None,
    'smallest': lambda l: l[-1],
    'n_ones': lambda l: l.count(1),
    'selfconj': lambda l: l == conj(l),
    'durfee_mod2': lambda l: durfee(l) % 2,
    'perimeter': lambda l: l[0] + len(l),
    'rank_abs': lambda l: abs(rank(l)),
}

def test(m, ns):
    res = {}
    for name, f in STATS.items():
        if name == 'agcrank_mod': f = lambda l: agcrank(l) % m
        if name == 'core': f = lambda l: core_vec(l, m)
        if name == 'quot_sizes': f = lambda l: quot_sizes(l, m)
        ok = True; worst = None
        for n in ns:
            fib = defaultdict(Counter)
            for l in partitions(n):
                fib[f(l)][rank(l) % m] += 1
            for key, c in fib.items():
                vals = [c[a] for a in range(m)]
                if len(set(vals)) > 1:
                    ok = False; worst = (n, key, vals); break
            if not ok: break
        res[name] = (ok, worst)
    return res

if __name__ == '__main__':
    for m, ns in [(5, [4, 9, 14, 19, 24, 29]), (7, [5, 12, 19, 26])]:
        print(f'== rank mod {m} on n = {ns}')
        for name, (ok, w) in test(m, ns).items():
            print(f'  {name:12s} {"EQUIDISTRIBUTED on every fibre" if ok else "fails: n=%s fibre=%s counts=%s" % w}')
