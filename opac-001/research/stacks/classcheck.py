import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tsym import tsyms
from collections import Counter
for m, ns in ((5, range(4, 45, 5)), (7, range(5, 41, 7))):
    for n in ns:
        T = tsyms(n)
        c = Counter(r % m for r, *_ in T)
        pairs = [(c[l - 1], c[(m - l - 1) % m]) for l in range(1, (m + 1) // 2)]
        byd = Counter((d, r % m) for r, d, *_ in T)
        print(m, n, 'tableau symbols', len(T), 'complementary class counts', pairs, 'ok' if all(a == b for a, b in pairs) else 'FAIL')
