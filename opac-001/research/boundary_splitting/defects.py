import sys, pickle, time; sys.path.insert(0,'/home/claude/work')
from fastreg import regions_fast, free_sizes
from collections import defaultdict
m=int(sys.argv[1]); D=int(sys.argv[2])
out={}
for d in range(1,D+1):
    t=time.time()
    R=regions_fast(m,d)
    byC=defaultdict(lambda:[0]*m)
    for rs,cs,C,rho in R: byC[C][rho]+=1
    dfc={C:[x-min(v) for x in v] for C,v in byC.items() if len(set(v))>1}
    out[d]=(free_sizes(d),dict(byC),dfc)
    print(d,free_sizes(d),len(R),"%.0fs"%(time.time()-t))
    for C in sorted(dfc): print("   C=%d (C mod %d=%d)"%(C,m,C%m), dfc[C])
pickle.dump(out,open('defects_%d.pkl'%m,'wb'))
