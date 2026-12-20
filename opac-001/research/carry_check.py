"""Check the (A, B) carry 5-cycles for m = 5 against the Lean-verified rule starPerm (= GS.full).
Source: d=3, arms (0, 5A, 5B), B >= 1.  Destinations (residues 1, 2, 3, 4 in that order):
  A = 2h:   d=4, arms/legs a=(0,a1,5(B-1),a3), b=(0,b1,0,b3) with
            (a1,b1,a3,b3) = (1,1,1+5h,0), (0,2,5h,1), (2,0,1+5h,0), (0,2,1+5h,0)
  A = 2h+1: d=5, a=(a0,a1,5(B-1),1+5h,0), b=(b0,b1,0,0,0) with
            (a0,b0,a1,b1) = (2,1,0,1), (0,3,0,1), (2,1,1,0), (1,2,0,1)"""
import sys
sys.path.insert(0, '.')
from refine import rank
import glaisher_star as GS
GS.LAYERS[:] = [2, 3]

def dlist(d, a, b):
    rows = [d + sum(a[j] for j in range(i, d)) for i in range(d)]
    legs = []
    for j in range(d - 1, -1, -1): legs += [j + 1] * b[j]
    return tuple(rows + legs)

def cycle(A, B):
    src = dlist(3, [0, 5 * A, 5 * B], [0, 0, 0])
    h = A // 2
    if A % 2 == 0:
        Q = [dlist(4, [0, a1, 5 * (B - 1), a3], [0, b1, 0, b3]) for a1, b1, a3, b3 in
             [(1, 1, 1 + 5 * h, 0), (0, 2, 5 * h, 1), (2, 0, 1 + 5 * h, 0), (0, 2, 1 + 5 * h, 0)]]
    else:
        Q = [dlist(5, [a0, a1, 5 * (B - 1), 1 + 5 * h, 0], [b0, b1, 0, 0, 0]) for a0, b0, a1, b1 in
             [(2, 1, 0, 1), (0, 3, 0, 1), (2, 1, 1, 0), (1, 2, 0, 1)]]
    return [src] + Q

def top(n):
    hooks = [tuple([n - j] + [1] * j) for j in range(4)]
    k = (n - 4) // 5
    p = (n // 2, n // 2) if k % 2 == 0 else ((n - 3) // 2, (n - 3) // 2, 3)
    return hooks + [p]

bad = 0; total = 0
for k in range(1, 121):
    n = 5 * k + 4
    seen = set(top(n))
    for B in range(1, k + 1):
        for A in range(0, k + 1):
            if 2 * A + 3 * B != k - 1: continue
            C = cycle(A, B); total += 1
            ok = all(sum(l) == n for l in C)
            ok &= [rank(l) % 5 for l in C] == [0, 1, 2, 3, 4]
            ok &= all(GS.full(l, 5)[1] == 'fixed' for l in C)
            ok &= not (set(C) & seen) and len(set(C)) == 5
            seen |= set(C)
            if not ok:
                bad += 1; print('FAIL', n, A, B, C, [rank(l) % 5 for l in C],
                                [GS.full(l, 5)[1] for l in C])
print(f'{total} cycles checked for n = 9 .. {5*120+4}; failures: {bad}')
