import os
import sys, json
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim7 import corners, code
CMAX = 6*6 + 5*(1+2+3+4+5+6)
groups = defaultdict(lambda: defaultdict(list))
for rs, cs, C, rho in corners(6, CMAX):
    if C % 7 != 5: continue
    groups[C][rho].append(code(6, rs, cs))
cycles = []; defects = {}
for C in sorted(groups):
    by = groups[C]
    for r in by: by[r].sort()
    k = min(len(by[r]) for r in range(7))
    for i in range(k): cycles.append([by[r][i] for r in range(7)])
    defects[C] = {r: by[r][k:] for r in range(7) if len(by[r]) > k}
print('cycles', len(cycles))
for C, d in defects.items(): print(C, {r: len(v) for r, v in d.items()})
json.dump(cycles, open('./cycles7_d6.json', 'w'))
json.dump({str(C): {str(r): v for r, v in d.items()} for C, d in defects.items()}, open('./defects6.json', 'w'))
