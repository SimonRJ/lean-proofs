import sys
sys.path.insert(0, '.')
from refine import partitions, rank
from glaisher_rule import full
from golden_groups import svec
m = int(sys.argv[1]); D = int(sys.argv[2])
for n in map(int, sys.argv[3:]):
    cache = {}; out = []
    for l in partitions(n):
        l = tuple(sorted(l, reverse=True))
        if full(l, m, cache)[1] == 'fixed':
            d, s = svec(l)
            if d <= D: out.append((d, rank(l) % m, l))
    out.sort()
    print(f'n={n}: ' + '  '.join(f'd{d} r{r} {list(l) if len(l) < 12 else str(list(l[:6]))+"…"}' for d, r, l in out))
