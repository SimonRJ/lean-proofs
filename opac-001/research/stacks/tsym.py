"""Tableau Durfee symbols: Durfee symbol (top row = arm column heights, bottom row = leg lengths,
both increasing) whose bottom row is strictly larger columnwise. These are exactly the
highest-weight partitions (increasing tensor order); string length = rank + 1."""
import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'boundary_splitting'))
from star import durfee_data, partitions
def symbol(l):
    d, a, b = durfee_data(l)
    top = [j + 1 for j in range(d) for _ in range(a[j])]
    bot = [j + 1 for j in range(d) for _ in range(b[j])]
    return d, top, bot
def is_tab(top, bot):
    return len(bot) <= len(top) and all(bot[i] > top[i] for i in range(len(bot)))
def tsyms(n):
    out = []
    for l in partitions(n):
        d, top, bot = symbol(l)
        if is_tab(top, bot): out.append((len(top) - len(bot), d, top, bot, tuple(l)))
    return out
if __name__ == '__main__':
    m, n = int(sys.argv[1]), int(sys.argv[2])
    pairs = {5: [(0, 3), (1, 2)], 7: [(0, 5), (1, 4), (2, 3)]}[m]
    T = tsyms(n)
    for c1, c2 in pairs:
        A = sorted(t for t in T if t[0] % m == c1); B = sorted(t for t in T if t[0] % m == c2)
        print('== rank %d vs %d (mod %d): %d vs %d' % (c1, c2, m, len(A), len(B)))
        for side in (A, B):
            for r, d, top, bot, l in side: print('   r=%2d d=%d  top=%s bot=%s   %s' % (r, d, top, bot, l))
            print('   --')
