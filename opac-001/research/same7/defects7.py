"""Defect regions (left after same-size cycling) for m = 7, Durfee size <= D."""
import sys, json
from collections import defaultdict
from regions import regions, lower_pairs
m = 7; D = int(sys.argv[1])
cycles = json.load(open(f'cycles7_d{D}.json')); used = {x for c in cycles for x in c}
def idx(r, c): return r * (r + 1) // 2 + c
def code(d, rs, cs):
    x = 0
    for j in reversed(range(d)): x = x * 100 + idx(rs[j], cs[j])
    return d + 100 * x
out = defaultdict(list)
for d in range(1, D + 1):
    low = {p for _, p, _ in lower_pairs(d)}
    free = tuple(j + 1 for j in range(d) if j not in low)
    for rs, cs, spec in regions(m, d):
        x = code(d, rs, cs)
        if x in used: continue
        CS = sum((j + 1) * rs[j] for j in range(d))
        rho = sum(2 * cs[j] - rs[j] for j in range(d)) % m
        out[(d, CS)].append((rho, rs, cs, x))
for (d, CS), L in sorted(out.items()):
    low = {p for _, p, _ in lower_pairs(d)}
    free = [j + 1 for j in range(d) if j not in low]
    res = sorted(r for r, *_ in L)
    print(f'd={d} C={d*d+CS} free sizes {free}: residues {res}')
    if len(sys.argv) > 2:
        for rho, rs, cs, x in sorted(L): print(f'      res {rho} r={list(rs)} c={list(cs)} code {x}')
