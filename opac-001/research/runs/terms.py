import sys
from collections import defaultdict
N = int(sys.argv[1])
def zpow(k): v = [0]*5; v[k%5] = 1; return v
def zadd(a,b): return [x+y for x,y in zip(a,b)]
def zmul(a,b):
    c=[0]*5
    for i in range(5):
        for j in range(5): c[(i+j)%5]+=a[i]*b[j]
    return c
def znorm(a): return tuple(x-a[4] for x in a)
terms = defaultdict(list)
for n in range(0, 60):
    for j in range(0, n//2+1):
        e = (n*n-3*j*j+n-j)//2
        if e <= N: terms[e].append(('A', n, j, (-1)**(n+j), (n-3*j)%5, (3*j-n)%5))   # 2H18 first part: sign*(z^{n-3j}+z^{3j-n})
    for j in range(1, n//2+1):
        e = (n*n-3*j*j+n+j)//2
        if e <= N: terms[e].append(('B', n, j, (-1)**(n+j), (n-3*j+1)%5, (3*j-n-1)%5))
    for j in range(-(n//2), n//2+1):
        e = (n*n-3*j*j+n-j)//2
        if e <= N: terms[e].append(('C', n, j, (-1)**(n+j), (n+1)%5, (-n)%5))
for e in range(0, N+1, 5):
    if terms[e]:
        tot = [0]*5
        for t in terms[e]:
            c = zadd(zpow(t[4]), zpow(t[5])); c = [t[3]*x for x in c]
            if t[0] in 'AB': c = zmul(zadd(zpow(0), zpow(1)), c)
            else: c = [-2*x for x in c]
            tot = zadd(tot, c)
        print('e=%d total=%s' % (e, znorm(tot)), ' terms:', [(t[0], t[1], t[2], t[3]) for t in terms[e]])
