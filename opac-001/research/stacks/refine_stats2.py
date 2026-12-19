import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from refine_stats import *
def O(l): return sum(x % 2 for x in l)
def bg(l): return sum((x % 2) * (1 if i % 2 == 0 else -1) for i, x in enumerate(l))
S2 = {
  'Andrews-Stanley (O(l)-O(l\')) mod 4': lambda l, m: (O(l) - O(conj(l))) % 4,
  'O(l)-O(l\')': lambda l, m: O(l) - O(conj(l)),
  'BG-rank': lambda l, m: bg(l),
  'BG-rank mod m': lambda l, m: bg(l) % m,
  '2-core': lambda l, m: core_quot(l, 2)[0],
  '3-core': lambda l, m: core_quot(l, 3)[0],
  '4-core': lambda l, m: core_quot(l, 4)[0],
  'Durfee size parity': lambda l, m: sum(1 for i, x in enumerate(l) if x > i) % 2,
  'number of parts parity': lambda l, m: len(l) % 2,
  'largest part parity': lambda l, m: l[0] % 2,
  'O(l\') mod 2': lambda l, m: O(conj(l)) % 2,
  'O(l\') mod 4': lambda l, m: O(conj(l)) % 4,
  'O(l) mod 4': lambda l, m: O(l) % 4,
}
m = int(sys.argv[1]); delta = {5: 4, 7: 5}[m]; K = int(sys.argv[2])
Ps = {n: [tuple(l) for l in partitions(n)] for n in range(delta, delta + m * K + 1, m)}
for name, f in S2.items():
    first = None
    for n, P in Ps.items():
        c = defaultdict(Counter)
        for l in P: c[f(l, m)][rank(l) % m] += 1
        bad = [s for s, v in c.items() if len({v[a] for a in range(m)}) > 1]
        if bad: first = (n, len(bad), len(c)); break
    print('%-36s %s' % (name, 'refines for all tested n' if first is None else 'fails at n=%d (%d of %d fibres unbalanced)' % first))
