import sys; sys.path.insert(0,'/home/claude/work')
from fastreg import regions_fast, free_sizes
from collections import defaultdict
m=int(sys.argv[1]); D=int(sys.argv[2]); tgt=int(sys.argv[3])
for d in range(1,D+1):
    R=regions_fast(m,d)
    byC=defaultdict(lambda:[0]*m)
    for rs,cs,C,rho in R: byC[C][rho]+=1
    unb={C:v for C,v in byC.items() if C%m==tgt and len(set(v))>1}
    tot=defaultdict(lambda:[0]*m)
    for C,v in byC.items():
        if C%m==tgt:
            for i in range(m): tot[0][i]+=v[i]
    print(d, free_sizes(d), "regions",len(R),"unbalanced C (n≡%d):"%tgt, len(unb), dict(sorted(unb.items())[:8]), "tot", tot[0])
