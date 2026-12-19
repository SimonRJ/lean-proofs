"""Same-size cycles for m = 7 (Durfee size <= D): generate the Lean table of region cycles.
Region code: d + 100 * sum_j 100^j * idx(r_j, c_j), idx(r, c) = r(r+1)/2 + c (r <= 5)."""
import sys, json
from collections import defaultdict
from regions import regions
m = 7; D = int(sys.argv[1]); CH = int(sys.argv[2])
def idx(r, c): return r * (r + 1) // 2 + c
def code(d, rs, cs):
    x = 0
    for j in reversed(range(d)): x = x * 100 + idx(rs[j], cs[j])
    return d + 100 * x
groups = defaultdict(lambda: defaultdict(list)); bad = 0
for d in range(1, D + 1):
    for rs, cs, spec in regions(m, d):
        if any(v != ('pt', 0) for v in spec.values()): bad += 1; continue
        CS = sum((j + 1) * rs[j] for j in range(d))
        rho = sum(2 * cs[j] - rs[j] for j in range(d)) % m
        groups[(d, CS)][rho].append(code(d, rs, cs))
print('regions with a lower coordinate not frozen at 0:', bad)
cycles = []
for key in sorted(groups):
    byres = groups[key]
    for r in byres: byres[r].sort()
    k = min(len(byres[r]) for r in range(m))
    for i in range(k): cycles.append([byres[r][i] for r in range(m)])
print('cycles:', len(cycles))
json.dump(cycles, open(f'cycles7_d{D}.json', 'w'))
