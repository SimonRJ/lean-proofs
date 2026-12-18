import sys; sys.path.insert(0,'/home/claude/work')
from star import *
from fastreg import regions_fast, free_sizes
from collections import defaultdict
m=int(sys.argv[1]); N=int(sys.argv[2])
bf=defaultdict(lambda:[0]*m)
for n in range(N+1):
    for l in partitions(n):
        d,a,b=durfee_data(l)
        if star_fixed_data(m,d,a,b): bf[(n,d)][rank(l)%m]+=1
rg=defaultdict(lambda:[0]*m)
d=1
while d*d<=N:
    fs=[m*i for i in free_sizes(d)]
    # number of ways to write k as nonneg comb of fs
    ways=[0]*(N+1); ways[0]=1
    for w in fs:
        for k in range(w,N+1): ways[k]+=ways[k-w]
    for rs,cs,C,rho in regions_fast(m,d,N):
        for k in range(N-C+1):
            if ways[k]: rg[(C+k,d)][rho]+=ways[k]
    d+=1
keys=set(bf)|set(rg)
bad=[k for k in sorted(keys) if bf[k]!=rg[k]]
print("mismatches:",bad[:10], "total checked", len(keys), "residual total", sum(sum(v) for v in bf.values()))
