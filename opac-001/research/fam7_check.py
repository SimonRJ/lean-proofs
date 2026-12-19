"""Candidate mod-7 family M1 for k odd (n = 12 + 14u), read off from the n = 12 and n = 26 leftovers."""
import sys
sys.path.insert(0, '.')
from refine import rank
import glaisher_star as GS
from carry_check import dlist
GS.LAYERS[:] = [2, 3]

def top7(n):
    k = (n - 5) // 7
    hooks = [tuple([n - j] + [1] * j) for j in range(5)]
    if k % 2 == 0:
        a = (n - 1) // 2; extra = [(a + 1, a), (a, a, 1)]
    else:
        b = n // 2 - 1; extra = [(b, b, 1, 1), (b - 1, b - 1, 2, 1, 1)]
    return hooks + extra

def M1(u):
    return [dlist(3, [1, 7 * u, 0], [0, 1, 0]),          # res 0
            dlist(3, [0, 7 * u, 1], [0, 0, 0]),          # res 1
            dlist(2, [0, 7 * u], [2, 3]),                # res 2
            dlist(2, [1, 3 + 7 * u], [1, 0]),            # res 3
            dlist(2, [0, 1 + 7 * u], [2, 2]),            # res 4
            dlist(2, [2, 3 + 7 * u], [0, 0]),            # res 5
            dlist(3, [0, 7 * u, 0], [0, 0, 1])]          # res 6
bad = 0
for u in range(0, 60):
    n = 12 + 14 * u
    C = M1(u)
    ok = all(sum(l) == n for l in C) and [rank(l) % 7 for l in C] == list(range(7))
    fx = [GS.full(l, 7)[1] for l in C]
    ok &= all(f == 'fixed' for f in fx) and len(set(C)) == 7 and not (set(C) & set(top7(n)))
    if not ok: print('FAIL', u, n, C, [rank(l) % 7 for l in C], fx)
    bad += not ok
print('M1 failures:', bad, 'of 60 (n = 12 .. 838)')

def M2a(u):   # k even, n = 33 + 14u: length-1 piece + length-6 piece, all Durfee 3
    return [dlist(3, [1, 7 * u, 7], [0, 1, 0]),
            dlist(3, [0, 10 + 7 * u, 0], [1, 0, 1]),
            dlist(3, [0, 7 + 7 * u, 0], [1, 3, 1]),
            dlist(3, [1, 10 + 7 * u, 0], [0, 0, 1]),
            dlist(3, [0, 8 + 7 * u, 0], [1, 2, 1]),
            dlist(3, [1, 10 + 7 * u, 1], [0, 0, 0]),
            dlist(3, [0, 9 + 7 * u, 0], [1, 1, 1])]

def M2b(u):   # k even, n = 33 + 14u: length-2 piece + length-5 piece, all Durfee 3
    return [dlist(3, [1, 7 + 7 * u, 1], [0, 0, 2]),
            dlist(3, [0, 7 * u, 8], [0, 0, 0]),
            dlist(3, [1, 7 + 7 * u, 2], [0, 0, 1]),
            dlist(3, [0, 7 + 7 * u, 0], [1, 0, 3]),
            dlist(3, [1, 7 + 7 * u, 3], [0, 0, 0]),
            dlist(3, [1, 7 + 7 * u, 0], [0, 0, 3]),
            dlist(3, [0, 7 * u, 7], [0, 0, 1])]

bad = 0
for u in range(0, 60):
    n = 33 + 14 * u
    A, B = M2a(u), M2b(u)
    ok = True
    for C in (A, B):
        ok &= all(sum(l) == n for l in C) and [rank(l) % 7 for l in C] == list(range(7))
        ok &= all(GS.full(l, 7)[1] == 'fixed' for l in C) and len(set(C)) == 7
    ok &= not (set(A) & set(B)) and not ((set(A) | set(B)) & set(top7(n)))
    if not ok: print('FAIL', u, n, [rank(l) % 7 for l in A], [rank(l) % 7 for l in B],
                     [GS.full(l, 7)[1] for l in A + B])
    bad += not ok
print('M2 failures:', bad, 'of 60 (n = 33 .. 859)')
