"""Same-size cycling for m = 7: group starPerm-residual regions by (d, free set, corner size C0);
inside a group, regions with residues 0..6 form 7-cycles (t kept fixed). Report what is left."""
import sys
from collections import defaultdict
from regions import regions, lower_pairs

m = 7
D = int(sys.argv[1]); NS = [int(x) for x in sys.argv[2:]]

def ways(free, M):
    w = [1] + [0] * M
    for j in free:
        s = m * (j + 1)
        for x in range(s, M + 1): w[x] += w[x - s]
    return w

groups = defaultdict(lambda: defaultdict(list))
for d in range(1, D + 1):
    nreg = 0
    for rs, cs, spec in regions(m, d):
        nreg += 1
        C = d * d + sum((j + 1) * rs[j] for j in range(d))
        rho = sum(2 * cs[j] - rs[j] for j in range(d)) % m
        fixed_t = {}; free = []
        for j in range(d):
            if j in spec:
                kind, v = spec[j]; fixed_t[j] = v
                if kind == 'tail': free.append(j)
            else:
                free.append(j)
        C0 = C + sum(m * (j + 1) * v for j, v in fixed_t.items())
        groups[(d, tuple(free), C0)][rho].append((rs, cs))
    print(f'd={d}: {nreg} regions', flush=True)

Nmax = max(NS)
tot = defaultdict(int); left = defaultdict(int); ncyc = 0; ndef = 0
defects = defaultdict(lambda: defaultdict(int))
for (d, free, C0), byres in groups.items():
    cnt = [len(byres[r]) for r in range(m)]
    k = min(cnt); ncyc += k
    dvec = tuple(c - k for c in cnt); ndef += sum(dvec)
    if C0 > Nmax: continue
    w = ways(free, Nmax - C0)
    for n in NS:
        if n >= C0:
            x = w[n - C0]
            tot[(n, d)] += x * sum(cnt)
            left[(n, d)] += x * sum(dvec)
            if x and sum(dvec): defects[(n, d)][dvec] += x
print(f'region cycles: {ncyc}, defect regions: {ndef}')
for n in NS:
    T = sum(tot[(n, d)] for d in range(1, D + 1)); L = sum(left[(n, d)] for d in range(1, D + 1))
    print(f'n={n}: residual (d<={D}) {T}, left after same-size cycling {L}; by d:',
          {d: (tot[(n, d)], left[(n, d)]) for d in range(1, D + 1) if tot[(n, d)]})
