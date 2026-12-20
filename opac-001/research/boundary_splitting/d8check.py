import sys, pickle
sys.path.insert(0,'/home/claude/work')
from star import durfee_data, rank, star_fixed_data
from collections import Counter
N=int(sys.argv[1]) if len(sys.argv)>1 else 134
cmax=(N-4)//5
H,K,F3,REM,items=pickle.load(open('d8design.pkl','rb'))
def to_part(d,a,b):
    lam=[0]*d
    lam[d-1]=d+a[d-1]
    for i in range(d-2,-1,-1): lam[i]=lam[i+1]+a[i]
    for j in range(d): lam+= [j+1]*b[j]
    return lam
def point(d,reg,t):
    rs,cs=reg
    a=[5*t.get(j+1,0)+cs[j] for j in range(d)]; b=[rs[j]-cs[j] for j in range(d)]
    return to_part(d,a,b)
def c0(d,reg): rs,cs=reg; return (d*d+sum((j+1)*rs[j] for j in range(d))-4)//5
def boxes(F,budget):
    out=[]
    def rec(i,t,c):
        if i==len(F): out.append(dict(t)); return
        s=F[i]; k=0
        while c+s*k<=budget: t[s]=k; rec(i+1,t,c+s*k); k+=1
        t.pop(s,None)
    rec(0,{},0); return out
cycles=[]
def mk(name,pts): cycles.append((name,pts))
# H: t1 = s+off, t2, t5..t8
for fi,f in enumerate(H):
    base=max(c0(8,reg)+off for reg,off in f.values())
    for t in boxes([1,2,5,6,7,8],cmax-base):
        mk('H%d'%fi,[point(8,f[r][0],{1:t.get(1,0)+f[r][1],2:t.get(2,0),5:t.get(5,0),6:t.get(6,0),7:t.get(7,0),8:t.get(8,0)}) for r in range(5)])
for fi,f in enumerate(K):
    base=max(c0(8,reg)+t1+2*off for reg,t1,off in f.values())
    for t in boxes([2,5,6,7,8],cmax-base):
        mk('K%d'%fi,[point(8,f[r][0],{1:f[r][1],2:t.get(2,0)+f[r][2],5:t.get(5,0),6:t.get(6,0),7:t.get(7,0),8:t.get(8,0)}) for r in range(5)])
def itpoint(it,t5,t6,t7,t8):
    if it[0]=='d8':
        _,reg,t1,t2=it[:4]
        return point(8,reg,{1:t1,2:t2,5:t5,6:t6,7:t7,8:t8})
    _,reg,t1,e=it
    return point(7,reg,{1:t1,4:2*t8+e,5:t5,6:t6,7:t7})
for fib in ('zero','pos'):
    for fi,(c,f) in enumerate(F3[fib]):
        for t in boxes([5,6,7,8] if fib=='pos' else [5,6,8], cmax-c-(7 if fib=='pos' else 0)):
            t7=t.get(7,0)+1 if fib=='pos' else 0
            mk('F%s%d'%(fib,fi),[itpoint(f[r],t.get(5,0),t.get(6,0),t7,t.get(8,0)) for r in range(5)])
bad=0; seen={}
for name,cyc in cycles:
    ns={sum(l) for l in cyc}; rk=[rank(l)%5 for l in cyc]
    ok=len(ns)==1 and rk==[0,1,2,3,4] and all(star_fixed_data(5,*durfee_data(l)) for l in cyc)
    if not ok: bad+=1; print("BAD",name,ns,rk) if bad<5 else None
    for l in cyc:
        k=tuple(sorted(l,reverse=True))
        if k in seen: bad+=1; print("DUP",name,seen[k]) if bad<5 else None
        seen[k]=name
print("new cycles",len(cycles),"bad",bad)
pickle.dump(seen,open('d8seen.pkl','wb'))
