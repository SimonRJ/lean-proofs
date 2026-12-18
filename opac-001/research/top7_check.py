import sys
sys.path.insert(0, '.')
from refine import rank
import glaisher_star as GS
GS.LAYERS[:] = [2, 3]
m = 7; ok = True
for n in range(5, 260, 7):
    k = (n - 5) // 7
    hooks = [tuple([n - j] + [1] * j) for j in range(5)]
    if k % 2 == 0:
        a = (n - 1) // 2
        extra = [(a + 1, a), (a, a, 1)]
    else:
        b = n // 2 - 1
        extra = [(b, b, 1, 1), (b - 1, b - 1, 2, 1, 1)]
    S = hooks + extra
    res = sorted(rank(l) % m for l in S)
    fx = all(GS.full(l, m)[1] == 'fixed' for l in S)
    if res != list(range(7)) or not fx:
        ok = False; print('FAIL', n, res, fx)
print('all ok' if ok else 'failures')
