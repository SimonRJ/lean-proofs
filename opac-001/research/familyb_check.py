"""Check ChatGPT's family (b): n = 44 + 30t, Durfee-5 singleton + Durfee-6 four-string."""
import sys
sys.path.insert(0, '.')
from refine import rank
import glaisher_star as GS
from carry_check import dlist, cycle, top
GS.LAYERS[:] = [2, 3]

def famb(t):
    P0 = dlist(5, [2, 1, 10 * t, 1, 2], [1, 0, 0, 0, 0])
    P = {r: dlist(6, [a0, 1, 0, 0, 0, 5 * t], [b0, 0, 1, 0, 0, 0])
         for r, (a0, b0) in {3: (3, 0), 1: (2, 1), 4: (1, 2), 2: (0, 3)}.items()}
    return [P0, P[1], P[2], P[3], P[4]]   # residues 0,1,2,3,4

bad = 0
for t in range(0, 40):
    n = 44 + 30 * t; k = (n - 4) // 5
    C = famb(t)
    others = set(top(n))
    for B in range(1, k + 1):
        if 3 * B <= k - 1 and (k - 1 - 3 * B) % 2 == 0:
            others |= set(cycle((k - 1 - 3 * B) // 2, B))
    ok = all(sum(l) == n for l in C) and [rank(l) % 5 for l in C] == [0, 1, 2, 3, 4]
    fx = [GS.full(l, 5)[1] for l in C]
    ok &= all(f == 'fixed' for f in fx) and not (set(C) & others) and len(set(C)) == 5
    if not ok or t < 2:
        print(t, n, ok, [list(l) if len(l) < 12 else len(l) for l in C], fx)
    bad += not ok
print('failures:', bad, 'of 40 (n = 44 .. 1214)')
