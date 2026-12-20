"""List highest-weight partitions (Durfee symbols) by stack type, for a chosen tensor order."""
import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'boundary_splitting'))
from star import durfee_data, partitions
def hw(d, a, b, order):
    plus = 0
    for j in order:
        if b[j] > plus: return False
        plus = plus - b[j] + a[j]
    return True
def run(m, n, rev):
    out = {}
    for l in partitions(n):
        d, a, b = durfee_data(l)
        order = list(range(d))[::-1] if rev else list(range(d))
        if hw(d, a, b, order):
            r = sum(a) - sum(b)
            out.setdefault((r + 1) % m, []).append((d, r, tuple(l), tuple(a), tuple(b)))
    return out
if __name__ == '__main__':
    m, n, rev = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out = run(m, n, rev)
    print({t: len(v) for t, v in sorted(out.items())})
    for t in map(int, sys.argv[4:]):
        print('type', t)
        for d, r, l, a, b in sorted(out.get(t, [])): print('   d', d, 'rank', r, l, 'a', a, 'b', b)
