"""Search for a uniform top cycle for m = 7, n = 7k+5 with k odd."""
import sys
sys.path.insert(0, '.')
from refine import partitions, rank
import glaisher_star as GS
GS.LAYERS[:] = [2, 3]
def durf(l): return sum(1 for i, x in enumerate(l) if x >= i + 1)
m = 7
for n in map(int, sys.argv[1:]):
    P = [tuple(sorted(x, reverse=True)) for x in partitions(n)]
    fixed = [l for l in P if GS.full(l, m)[1] == 'fixed']
    small = [l for l in fixed if durf(l) <= 2]
    print(f'n={n}: fixed {len(fixed)}, durfee<=2: {len(small)}')
    for l in sorted(small, key=lambda l: (durf(l), rank(l) % m)):
        print('   d', durf(l), 'res', rank(l) % m, list(l) if len(l) < 12 else str(list(l[:10])) + '...')
