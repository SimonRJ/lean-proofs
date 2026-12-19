"""Search for natural statistics that refine rank equidistribution mod m on partitions of n = mk+delta.
For a statistic S, check: for every value s, #{lambda : S = s, rank = a mod m} is the same for all a."""
import sys
from collections import Counter, defaultdict
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'boundary_splitting'))
from star import partitions

def rank(l): return l[0] - len(l) if l else 0
def crank(l):
    w = l.count(1)
    if w == 0: return l[0]
    mu = sum(1 for x in l if x > w)
    return mu - w
def conj(l): return tuple(sum(1 for x in l if x > i) for i in range(l[0])) if l else ()
def core_quot(l, t):
    # abacus via beta numbers
    k = len(l)
    beta = [l[i] + (k - 1 - i) for i in range(k)]
    # make number of beads multiple of t
    pad = (-k) % t
    beta = [b + pad for b in beta] + list(range(pad - 1, -1, -1))
    runners = defaultdict(list)
    for b in beta: runners[b % t].append(b // t)
    counts = [len(runners[i]) for i in range(t)]
    # core: push beads down
    core_beta = sorted([i + t * j for i in range(t) for j in range(counts[i])], reverse=True)
    K = len(core_beta)
    core = tuple(x for x in (core_beta[i] - (K - 1 - i) for i in range(K)) if x > 0)
    quot = []
    for i in range(t):
        bs = sorted(runners[i], reverse=True); c = len(bs)
        quot.append(tuple(x for x in (bs[j] - (c - 1 - j) for j in range(c)) if x > 0))
    return core, tuple(quot)

STATS = {
  'crank mod m': lambda l, m: crank(l) % m,
  'crank': lambda l, m: crank(l),
  'm-core': lambda l, m: core_quot(l, m)[0],
  'm-core size': lambda l, m: sum(core_quot(l, m)[0]),
  'm-quotient sizes': lambda l, m: tuple(sum(q) for q in core_quot(l, m)[1]),
  'number of parts mod m': lambda l, m: len(l) % m,
  'largest part mod m': lambda l, m: l[0] % m,
  'number of distinct parts': lambda l, m: len(set(l)),
  'self-conjugate?': lambda l, m: conj(l) == tuple(l),
  'multiplicity of 1': lambda l, m: l.count(1),
  'number of odd parts mod 2': lambda l, m: sum(x % 2 for x in l) % 2,
}
if __name__ == '__main__':
    m = int(sys.argv[1]); delta = {5: 4, 7: 5}[m]
    K = int(sys.argv[2])
    Ps = {n: [tuple(l) for l in partitions(n)] for n in range(delta, delta + m * K + 1, m)}
    for name, f in STATS.items():
        first = None
        for n, P in Ps.items():
            c = defaultdict(Counter)
            for l in P: c[f(l, m)][rank(l) % m] += 1
            bad = [s for s, v in c.items() if len({v[a] for a in range(m)}) > 1]
            if bad:
                first = (n, len(bad), len(c)); break
        print('%-26s %s' % (name, 'refines for all tested n' if first is None else 'fails at n=%d (%d of %d fibres unbalanced)' % first))
