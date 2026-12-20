"""Families F3 (corner 26) and F4a, F4b (corner 33): Durfee-4 regions at t = (0,0,p0,p1) with
Durfee-5 regions at t = (0,0,p0,p1,0). Checked together with F1, F2 against full7S leftovers."""
import sys, os
sys.path.insert(0, '/home/claude/research')
os.environ.setdefault('CYC7', 'cycles7_d5.json')
from star import durfee_data, star_fixed, partitions, rank
from fam7_check import M1, top7
from overlap7 import code_of, keys
from casc7 import F1, F2, pt
def dec(code):
    d = code % 100; x = code // 100; rs = []; cs = []
    R = [0,1,1,2,2,2,3,3,3,3,4,4,4,4,4,5,5,5,5,5,5]; Cc = [0,0,1,0,1,2,0,1,2,3,0,1,2,3,4,0,1,2,3,4,5]
    for j in range(d): i = x % 100; x //= 100; rs.append(R[i]); cs.append(Cc[i])
    return [c for c in cs], [r - c for r, c in zip(rs, cs)]
F3k = [102020104, 205, 102020204, 205000004, 201000604, 202000904, 105]
F4a = [20000000705, 20000010205, 902000304, 901020004, 901000504, 902020004, 10000020105]
F4b = [20001000005, 20000020105, 20002000005, 902010004, 902000404, 20000000605, 20000010105]
def fam45(keyl, p0, p1):
    out = []
    for x in keyl:
        a, b = dec(x)
        t = [0, 0, p0, p1] + ([0] if len(a) == 5 else [])
        out.append(pt((a, b), t))
    return out
bad = 0
for n in map(int, sys.argv[1:]):
    k = (n - 5) // 7
    fixed = [tuple(l) for l in partitions(n) if star_fixed(7, l)]
    extra = set(top7(n)) | (set(M1((k - 1) // 2)) if k % 2 == 1 else set())
    left = {l for l in fixed if l not in extra and code_of(l) not in keys}
    fam = []
    for p0 in range(n):
        for p1 in range(n):
            for C in (F1(p0, p1), fam45(F3k, p0, p1), fam45(F4a, p0, p1), fam45(F4b, p0, p1)):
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
