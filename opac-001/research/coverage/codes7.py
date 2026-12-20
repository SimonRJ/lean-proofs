import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys, json
sys.path.insert(0, os.path.join(HERE, '..', 'boundary_splitting'))
from star import star_fixed, partitions, durfee_data
keys = set(x for c in json.load(open(os.path.join(HERE, '..', 'same7', 'cycles7_d5.json'))) for x in c)
def idx(r, c): return r*(r+1)//2 + c
def code(l):
    d, a, b = durfee_data(l)
    v = 0
    for j in reversed(range(d)):
        s = a[j] + b[j]
        v = idx(s % 7, a[j] - 7*(s//7)) + 100*v
    return d + 100*v
inkeys = set(); notin = {}
for n in (5, 12, 19, 26, 33):
    for l in partitions(n):
        if star_fixed(7, l):
            c = code(l)
            if c in keys: inkeys.add(c)
            else: notin.setdefault(n, []).append((l, c))
print(len(inkeys), sorted(inkeys))
for n, v in notin.items(): print(n, len(v), v[:12])
