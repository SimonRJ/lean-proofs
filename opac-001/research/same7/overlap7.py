import json, sys
sys.path.insert(0, '/home/claude/research')
from star import durfee_data
from fam7_check import M1, M2a, M2b, top7
cycles = json.load(open('cycles7_d4.json')); keys = {x for c in cycles for x in c}
def idx(r, c): return r * (r + 1) // 2 + c
def code_of(lam):
    d, a, b = durfee_data(lam)
    x = 0
    for j in reversed(range(d)):
        s = a[j] + b[j]; x = x * 100 + idx(s % 7, a[j] - 7 * (s // 7))
    return d + 100 * x
hits = set()
for u in range(4):
    for n, fams in ((12 + 14 * u, [M1(u)]), (33 + 14 * u, [M2a(u), M2b(u)])):
        for C in fams + [top7(n), top7(n + 7)]:
            for lam in C:
                if code_of(lam) in keys: hits.add((code_of(lam), lam))
print('family members inside table regions:', len(hits), sorted(hits)[:10])
for name, f in (('M1', lambda u: M1(u)), ('M2a', lambda u: M2a(u)), ('M2b', lambda u: M2b(u)),
                ('top', lambda u: top7(12 + 14 * u) + top7(19 + 14 * u))):
    h = sorted({code_of(l) for u in range(4) for l in f(u) if code_of(l) in keys})
    print(name, 'regions inside the table:', h)
