"""Which statistics refine the complementary balance n_l = n_{m-l} on tableau symbols?"""
import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tsym import tsyms
from collections import Counter, defaultdict
stats = {
  'durfee d': lambda r, d, top, bot: d,
  'legs (#bottom)': lambda r, d, top, bot: len(bot),
  'legs sum': lambda r, d, top, bot: sum(bot),
  'd and legs': lambda r, d, top, bot: (d, len(bot)),
  'largest top entry': lambda r, d, top, bot: max(top) if top else 0,
  'd - largest entry': lambda r, d, top, bot: d - max(top + bot + [0]),
}
for m, ns in ((5, range(4, 40, 5)), (7, range(5, 41, 7))):
    for name, f in stats.items():
        first = None
        for n in ns:
            T = tsyms(n)
            c = defaultdict(Counter)
            for r, d, top, bot, l in T: c[f(r, d, top, bot)][r % m] += 1
            bad = [k for k, v in c.items() if any(v[l - 1] != v[(m - l - 1) % m] for l in range(1, (m + 1) // 2))]
            if bad and first is None: first = (n, sorted(bad)[:3])
        print('m=%d %-20s %s' % (m, name, 'balanced for all tested n' if first is None else 'first failure at n=%d, values %s' % first))
