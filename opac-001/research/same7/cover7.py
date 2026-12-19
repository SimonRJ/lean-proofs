import json, sys
sys.path.insert(0, '/home/claude/research')
from star import durfee_data, star_fixed, partitions
from fam7_check import M1, top7
from overlap7 import code_of, keys
for n in map(int, sys.argv[1:]):
    k = (n - 5) // 7
    fixed = [tuple(l) for l in partitions(n) if star_fixed(7, l)]
    extra = set(top7(n)) | (set(M1((k - 1) // 2)) if k % 2 == 1 else set())
    moved_same = [l for l in fixed if durfee_data(l)[0] <= 4 and code_of(l) in keys]
    left = [l for l in fixed if l not in extra and not (durfee_data(l)[0] <= 4 and code_of(l) in keys)]
    from collections import Counter
    print(f'n={n}: starPerm leaves {len(fixed)}; same-size table moves {len(moved_same)}; '
          f'left after full7S {len(left)} by Durfee {dict(sorted(Counter(durfee_data(l)[0] for l in left).items()))}', flush=True)
