"""Region-level simulator for the m = 7 rule: which residual points (d, corner, t) are covered
by casc7 (+ optionally a Durfee-6 same-size table), for n = 7k + 5 <= NMAX."""
import sys, os, json, itertools
from collections import defaultdict, Counter
import os
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
sys.path.insert(0, R + '/boundary_splitting')
from star import cand2, cand3, pq, crystalAtO, CMt, canon
m = 7

def low_set(d): return {p for p in range(d) if cand2(d, p) or cand3(d, p)}
def exc(c):
    return {(rp, rq, cp, cq) for rp in range(m-1) for rq in range(m-1)
            for cp in range(rp+1) for cq in range(rq+1)
            if not CMt(m, c, canon(m, c, rp + c*rq), (rq, cp, cq))}
EXC = {2: exc(2), 3: exc(3)}
def corners(d, Cmax):
    pairs = [(2, p, pq(2, p)) for p in range(d) if cand2(d, p)] + [(3, p, pq(3, p)) for p in range(d) if cand3(d, p)]
    out = []
    def rec(j, rs, C):
        if j == d:
            for cs in itertools.product(*[range(r+1) for r in rs]):
                if any((rs[p], rs[q], cs[p], cs[q]) not in EXC[c] for c, p, q in pairs): continue
                a = list(cs); b = [r - c for r, c in zip(rs, cs)]
                if crystalAtO(m, d, a, b): continue
                rho = sum(2*cs[i] - rs[i] for i in range(d)) % m
                out.append((tuple(rs), tuple(cs), C, rho))
            return
        for r in range(m-1):
            if C + (j+1)*r > Cmax: break
            rec(j+1, rs + [r], C + (j+1)*r)
    rec(0, [], d*d)
    return out
def idx(r, c): return r*(r+1)//2 + c
def code(d, rs, cs):
    x = 0
    for j in reversed(range(d)): x = x*100 + idx(rs[j], cs[j])
    return d + 100*x
RT = [0,1,1,2,2,2,3,3,3,3,4,4,4,4,4,5,5,5,5,5,5]; CT = [0,0,1,0,1,2,0,1,2,3,0,1,2,3,4,0,1,2,3,4,5]
def dec(x):
    d = x % 100; v = x // 100; rs = []; cs = []
    for j in range(d): i = v % 100; v //= 100; rs.append(RT[i]); cs.append(CT[i])
    return d, tuple(rs), tuple(cs)
def dlist(d, a, b):
    rows = [d + sum(a[j] for j in range(i, d)) for i in range(d)]
    legs = []
    for j in range(d-1, -1, -1): legs += [j+1]*b[j]
    return tuple(rows + legs)
def point(x, t):
    d, rs, cs = dec(x)
    t = list(t) + [0]*(d - len(t))
    return dlist(d, [7*t[j] + cs[j] for j in range(d)], [rs[j] - cs[j] for j in range(d)])
def size(x, t):
    d, rs, cs = dec(x); t = list(t) + [0]*(d - len(t))
    return d*d + sum((j+1)*(rs[j] + 7*t[j]) for j in range(d))
def rank7(x):
    d, rs, cs = dec(x); return sum(2*c - r for r, c in zip(rs, cs)) % m

KEYS5 = {x for c in json.load(open(R + '/same7/cycles7_d5.json')) for x in c}
FAMS = [  # keys, np, A, phiA, phiB
  ([10203, 2000003, 60302, 90402, 70302, 90502, 1000003], 1, [0,1,6], lambda p: [0,p[0],0], lambda p: [0,p[0]]),
  ([10203, 2000003, 9000103, 6000103, 9000203, 7000103, 1000003], 2, [0,1,6], lambda p: [0,p[0],p[1]+1], lambda p: [0,p[0]+1,p[1]]),
  ([20104, 2000004, 9000103, 6000103, 9000203, 7000103, 1000004], 1, [0,1,6], lambda p: [0,0,p[0],0], lambda p: [0,0,p[0]]),
  ([102020104, 205, 102020204, 205000004, 201000604, 202000904, 105], 2, [1,6], lambda p: [0,0,p[0],p[1],0], lambda p: [0,0,p[0],p[1]]),
  ([20000000705, 20000010205, 902000304, 901020004, 901000504, 902020004, 10000020105], 2, [0,1,6], lambda p: [0,0,p[0],p[1],0], lambda p: [0,0,p[0],p[1]]),
  ([20001000005, 20000020105, 20002000005, 902010004, 902000404, 20000000605, 20000010105], 2, [0,1,2,5,6], lambda p: [0,0,p[0],p[1],0], lambda p: [0,0,p[0],p[1]]),
]
def fam_points(F, NMAX, extra=()):
    keys, np_, A, phA, phB = F
    pts = set(); cyc = []
    for p in itertools.product(range(NMAX // 7 + 2), repeat=np_):
        ts = [(phA if i in A else phB)(list(p)) for i in range(7)]
        n = size(keys[0], ts[0])
        if n > NMAX: continue
        assert all(size(keys[i], ts[i]) == n for i in range(7)), (keys, p)
        cyc.append([point(keys[i], ts[i]) for i in range(7)])
        for i in range(7): pts.add(point(keys[i], ts[i]))
    return pts, cyc
def top7(n):
    k = (n - 5) // 7
    hooks = [tuple([n - j] + [1] * j) for j in range(5)]
    if k % 2 == 0:
        a = (n - 1) // 2; extra = [(a + 1, a), (a, a, 1)]
    else:
        b = n // 2 - 1; extra = [(b, b, 1, 1), (b - 1, b - 1, 2, 1, 1)]
    return hooks + extra

def residual_points(NMAX, DMAX):
    """All residual points (d, x, t, partition) with n = 7k+5 <= NMAX."""
    out = []
    for d in range(1, DMAX + 1):
        if d*d > NMAX: break
        low = low_set(d); free = [j for j in range(d) if j not in low]
        for rs, cs, C, rho in corners(d, NMAX):
            x = code(d, rs, cs)
            def rect(i, t, s):
                if i == len(free):
                    n = C + 7*s
                    if n % 7 == 5: out.append((d, x, tuple(t), n))
                    return
                j = free[i]; v = 0
                while C + 7*(s + (j+1)*v) <= NMAX:
                    tt = list(t); tt[j] = v
                    rect(i+1, tt, s + (j+1)*v); v += 1
            rect(0, [0]*d, 0)
    return out
