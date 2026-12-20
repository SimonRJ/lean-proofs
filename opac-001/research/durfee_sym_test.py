import sys
from collections import Counter
sys.path.insert(0, '.')
from refine import partitions, rank, conj
from durfee_blocks import phi_sym
for m, ns in [(5, [4, 9, 14, 19, 24, 29, 34, 39, 44]), (7, [5, 12, 19, 26, 33, 40])]:
    for n in ns:
        P = list(partitions(n)); dom = []; left = 0
        for l in P:
            t = phi_sym(l, m)
            if t is None: left += 1; continue
            dom.append(l)
            assert (rank(t) - rank(l) - 1) % m == 0
            assert phi_sym(conj(t), m) is not None and conj(phi_sym(conj(t), m)) == l   # c phi c = phi^-1
        for l in dom:
            x = l
            for _ in range(m): x = phi_sym(x, m)
            assert x == l
        print(f'mod {m} n={n}: symmetric block rule covers {100*len(dom)/len(P):.1f}% ({len(dom)}/{len(P)}), leftovers {left}; verified rank+1, order {m}, c phi c = phi^-1', flush=True)
