import sys, itertools; sys.path.insert(0,'/home/claude/work')
from star import durfee_data, rank, star_fixed_data
from fastreg import regions_fast, free_sizes, low_info
from collections import defaultdict
m=5
def to_part(d,a,b):
    lam=[0]*d
    lam[d-1]=d+a[d-1]
    for i in range(d-2,-1,-1): lam[i]=lam[i+1]+a[i]
    for j in range(d): lam+= [j+1]*b[j]
    return lam
def point(d,reg,t):  # t: dict size->quotient for free sizes
    rs,cs=reg
    a=[5*t.get(j+1,0)+cs[j] for j in range(d)]; b=[rs[j]-cs[j] for j in range(d)]
    return to_part(d,a,b)
D=6
leftover={}   # (d,C) -> {rho: [regions]}
same=[]       # list of 5-tuples of regions (rank order) at same (d,C)
for d in range(1,D+1):
    R=regions_fast(m,d)
    by=defaultdict(lambda:defaultdict(list))
    for rs,cs,C,rho in R: by[C][rho].append((rs,cs))
    for C in by:
        L=[sorted(by[C][r]) for r in range(m)]
        k=min(len(x) for x in L)
        for i in range(k): same.append((d,C,tuple(L[r][i] for r in range(m))))
        lo={r:L[r][k:] for r in range(m) if len(L[r])>k}
        if lo: leftover[(d,C)]=lo
def show(d,C): print(d,C,{r:len(v) for r,v in leftover[(d,C)].items()})
for k in sorted(leftover):
    if k[1]%5==4 and k[0]<=5: show(*k)

N=int(sys.argv[1]) if len(sys.argv)>1 else 74
cmax=(N-4)//5
def pts(F,cbase,extra=None):
    """all t dicts over free sizes F with cbase + sum(size*t) <= cmax (c units: x-degree)"""
    out=[]
    def rec(i,t,c):
        if i==len(F): out.append(dict(t)); return
        s=F[i]; k=0
        while c+s*k<=cmax:
            t[s]=k; rec(i+1,t,c+s*k); k+=1
        t.pop(s,None)
    rec(0,{},cbase); return out
cycles=[]
for d,C,tup in same:
    if C%5!=4 or d>5: continue
    F=free_sizes(d)
    for t in pts(F,(C-4)//5):
        cycles.append(('S%d'%d,[point(d,reg,t) for reg in tup]))
LO=lambda d,C,r: leftover[(d,C)][r][0]
Q1=[LO(1,4,r) for r in range(1,5)]; R2=LO(2,4,0); R3=LO(3,9,0)
Q4=[LO(4,24,r) for r in range(1,5)]; Q5=[LO(5,34,r) for r in range(1,5)]; R5=LO(5,44,0)
for u in range(cmax+1):
    if 2*u<=cmax: cycles.append(('i',[point(2,R2,{2:u})]+[point(1,q,{1:2*u}) for q in Q1]))
    if 2*u+1<=cmax: cycles.append(('ii',[point(3,R3,{2:u,3:0})]+[point(1,q,{1:2*u+1}) for q in Q1]))
for u2 in range(cmax+1):
    for u3 in range(1,cmax+1):
        if 1+2*u2+3*u3>cmax: continue
        w=u2//2
        if u2%2==0:
            cycles.append(('iii',[point(3,R3,{2:u2,3:u3})]+[point(4,q,{3:u3-1,4:w}) for q in Q4]))
        else:
            cycles.append(('v',[point(3,R3,{2:u2,3:u3})]+[point(5,q,{3:u3-1,4:w,5:0}) for q in Q5]))
for t in pts([3,4,5],6):
    if t[5]>=1:
        cycles.append(('vi',[point(5,R5,{3:t[3]+1,4:t[4],5:t[5]-1})]+[point(5,q,t) for q in Q5]))
# checks
seen={}; bad=0
from collections import Counter
for name,cyc in cycles:
    ns={sum(l) for l in cyc}
    rk=[rank(l)%5 for l in cyc]
    ok = len(ns)==1 and rk==[0,1,2,3,4] and all(star_fixed_data(5,*durfee_data(l)) for l in cyc)
    if not ok: bad+=1; print("BAD",name,ns,rk); 
    for l in cyc:
        key=tuple(sorted(l,reverse=True))
        if key in seen: print("DUP",name,seen[key]); bad+=1
        seen[key]=name
# coverage: all residual partitions d<=5, n≡4 mod 5, n<=N
resid=[]
for d in range(1,6):
    F=free_sizes(d)
    for rs,cs,C,rho in regions_fast(m,d):
        if C%5!=4 or C>N: continue
        for t in pts(F,(C-4)//5): resid.append((d,C,(rs,cs),point(d,(rs,cs),t),t))
unc=Counter()
for d,C,reg,l,t in resid:
    if tuple(sorted(l,reverse=True)) not in seen:
        tag=(d,C,rank(l)%5)
        if (d,C)==(5,44): tag=tag+('z3=%d'%t[3],)
        unc[tag]+=1
print("cycles",len(cycles),"bad",bad,"covered",len(seen),"residual(d<=5)",len(resid))
print("uncovered by (d,C,rank):",dict(sorted(unc.items())))
print("by type:",Counter(n for n,_ in cycles))
