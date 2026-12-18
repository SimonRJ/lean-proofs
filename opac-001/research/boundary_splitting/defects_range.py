import sys, pickle, time; sys.path.insert(0,'/home/claude/work')
from fastreg import regions_fast, free_sizes
from collections import defaultdict
m=int(sys.argv[1]); d=int(sys.argv[2])
t=time.time()
byC=defaultdict(lambda:[0]*m)
for rs,cs,C,rho in regions_fast(m,d): byC[C][rho]+=1
dfc={C:[x-min(v) for x in v] for C,v in byC.items() if len(set(v))>1}
pickle.dump((free_sizes(d),dict(byC),dfc),open('def_%d_%d.pkl'%(m,d),'wb'))
print(d,"%.0fs"%(time.time()-t), sum(sum(v) for v in byC.values()))
