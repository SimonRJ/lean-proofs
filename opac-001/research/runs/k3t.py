import sys
exec(open('k3.py').read().split("for k in (1, 2, 3, 4):")[0])
k = 3
P = unit()
for e in range(1, N + 1):
    P = times_factor(P, k, e); P = times_factor(P, -k, e); P = times_factor(P, 0, e)
F = pmul(P, R)
pre = defaultdict(int); [pre.__setitem__(i, 1) for i in range(k)]
F = pmul(F, [pre] + [defaultdict(int) for _ in range(N)])
import json
byt = defaultdict(list)
for e in range(N + 1):
    for t in range(0, 3 * N):
        v = F[e].get(1 + t, 0)
        if v: byt[t].append((e, v))
json.dump({str(t): v for t, v in byt.items()}, open('/tmp/hr/k3_%d.json' % N, 'w'))
for t in range(0, 24):
    print('t=%2d (t mod 3=%d):' % (t, t % 3), byt[t][:12])
