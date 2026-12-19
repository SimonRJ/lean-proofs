import sys, os
sys.path.insert(0, '/home/claude/research')
from star import durfee_data, star_fixed, partitions, rank
from fam7_check import M1, top7
from overlap7 import code_of, keys
DMAX = int(os.environ.get('DMAX', '5'))
for n in map(int, sys.argv[1:]):
    k = (n - 5) // 7
    extra = set(top7(n)) | (set(M1((k - 1) // 2)) if k % 2 == 1 else set())
    left = [tuple(l) for l in partitions(n) if star_fixed(7, l)]
    left = [l for l in left if l not in extra and code_of(l) not in keys and durfee_data(l)[0] <= DMAX]
    print(f'== n={n}: {len(left)} left with Durfee <= {DMAX}')
    for l in sorted(left, key=lambda l: (durfee_data(l)[0], rank(l) % 7)):
        d, a, b = durfee_data(l)
        s = [x + y for x, y in zip(a, b)]
        print(f'   res {rank(l) % 7} d={d} a={a} b={b} r={[x % 7 for x in s]} t={[x // 7 for x in s]} {list(l)}')
