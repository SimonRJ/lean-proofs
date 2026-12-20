"""Check the first m = 7 cascade families F1 (G(t1>=1,t2) + T3(t1-1,t2+1)) and
F2 (G(0,t2) + T4(0,0,t2,0)) against the leftovers of full7S (Durfee <= 5 table)."""
import sys, os
sys.path.insert(0, '/home/claude/research')
os.environ.setdefault('CYC7', 'cycles7_d5.json')
from star import durfee_data, star_fixed, partitions, rank
from fam7_check import M1, top7
from overlap7 import code_of, keys
from carry_check import dlist
G = {2: ([0, 0, 3], [1, 0, 0]), 3: ([0, 0, 0], [1, 0, 3]), 4: ([1, 0, 3], [0, 0, 0]), 5: ([0, 0, 1], [1, 0, 2])}
T3 = {0: ([1, 0, 0], [0, 1, 0]), 1: ([0, 0, 1], [0, 0, 0]), 6: ([0, 0, 0], [0, 0, 1])}
T4 = {0: ([0, 1, 0, 0], [1, 0, 0, 0]), 1: ([0, 0, 1, 0], [0, 0, 0, 0]), 6: ([0, 0, 0, 0], [0, 0, 1, 0])}
def pt(corner, t):
    a, b = corner
    return dlist(len(a), [7 * t[j] + a[j] for j in range(len(a))], b)
def F1(p0, p1):
    return [pt(T3[r], [0, p0, p1 + 1]) if r in T3 else pt(G[r], [0, p0 + 1, p1]) for r in range(7)]
def F2(p0):
    return [pt(T4[r], [0, 0, p0, 0]) if r in T4 else pt(G[r], [0, 0, p0]) for r in range(7)]
bad = 0
for n in map(int, sys.argv[1:]):
    k = (n - 5) // 7
    fixed = [tuple(l) for l in partitions(n) if star_fixed(7, l)]
    extra = set(top7(n)) | (set(M1((k - 1) // 2)) if k % 2 == 1 else set())
    left = {l for l in fixed if l not in extra and code_of(l) not in keys}
    fam = []
    for p0 in range(n):
        for p1 in range(n):
            C = F1(p0, p1)
            if sum(C[0]) == n: fam.append(C)
        C = F2(p0)
        if sum(C[0]) == n: fam.append(C)
    used = [l for C in fam for l in C]
    ok = len(used) == len(set(used)) and set(used) <= left and all(
        [rank(l) % 7 for l in C] == list(range(7)) for C in fam)
    bad += not ok
    rest = left - set(used)
    from collections import Counter
    print(f'n={n}: left {len(left)}, cascade cycles {len(fam)}, ok {ok}, still left {len(rest)} '
          f'by Durfee {dict(sorted(Counter(durfee_data(l)[0] for l in rest).items()))}', flush=True)
print('failures', bad)
