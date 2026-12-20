import pickle, sympy as sp
from collections import defaultdict
x=sp.symbols('x')
leftover,same=pickle.load(open('lo8.pkl','rb'))
def code(d,reg):
    rs,cs=reg
    return d+10*sum(10**j*(rs[j]*(rs[j]+1)//2+cs[j]) for j in range(d))
# Durfee 8 leftover regions per rank: (c0, reg)
items={r:[] for r in range(5)}
for (d,C),lo in sorted(leftover.items()):
    if d==8 and C%5==4:
        for r,v in lo.items():
            for reg in v: items[r].append(((C-4)//5,reg))
for r in range(5): items[r].sort()
# stage 1: t1-greedy, same for every t2 and fibre
H=[]   # families: list of {r:(reg, t1off)}  t1 = s + off, t2 shared
L1={r:[] for r in range(5)}  # (cstart, reg, t1) rays in t2
for slot in zip(*[items[r] for r in range(5)]):
    M=max(c for c,_ in slot)
    H.append({r:(reg,M-c) for r,(c,reg) in enumerate(slot)})
    for r,(c,reg) in enumerate(slot):
        for t1 in range(M-c): L1[r].append((c+t1,reg,t1))
# stage 2: t2-greedy within parity classes
K=[]   # families {r:(reg,t1,t2off)} t2 = s + off
L2={r:[] for r in range(5)}  # finite (c, reg, t1, t2) per fibre
for par in (0,1):
    cls={r:sorted(it for it in L1[r] if it[0]%2==par) for r in range(5)}
    assert len({len(v) for v in cls.values()})==1, {r:len(v) for r,v in cls.items()}
    for slot in zip(*[cls[r] for r in range(5)]):
        M=max(it[0] for it in slot)
        K.append({r:(reg,t1,(M-c)//2) for r,(c,reg,t1) in enumerate(slot)})
        for r,(c,reg,t1) in enumerate(slot):
            for k in range((M-c)//2): L2[r].append((c+2*k,('d8',reg,t1,k)))
# Durfee 7 pieces: (c local, ranks, region-id, t1, fibre)
lo7=pickle.load(open('lo8.pkl','rb'))[0]
def L7(C,r,i=0): return leftover[(7,C)][r][i]
P=[]  # (fibre, rank, c0+t1, ('d7',reg,t1))
def add(fib, C, ranks, i, t1s):
    for r in ranks:
        idx=i if not isinstance(i,dict) else i[r]
        for t1 in t1s: P.append((fib,r,(C-4)//5+t1,('d7',L7(C,r,idx),t1)))
# t7 >= 1 fibres
add('pos',49,[0],0,[0,1]); add('pos',64,[0,2,3],0,[0]); add('pos',69,[1,4],1,[0]); add('pos',74,[0],1,[0])
add('pos',79,[1,4],1,[0,1]); add('pos',84,[2,3],0,[0]); add('pos',89,[2,3],0,[0,1]); add('pos',94,[1,4],0,[0])
# t7 = 0 fibres
add('zero',59,[1,2,3,4],0,[1,2]); add('zero',64,[0,2,3],0,[1]); add('zero',69,[1,4],1,[0,1]); add('zero',74,[0],1,[0])
add('zero',74,[2,3],0,[0]); add('zero',79,[1,4],1,[0,1]); add('zero',84,[2,3],0,[0]); add('zero',89,[2,3],0,[0,1]); add('zero',94,[1,4],0,[0])
# step 3: per fibre type, per local c greedy
F3={}; REM={}
for fib in ('zero','pos'):
    byc=defaultdict(lambda:{r:[] for r in range(5)})
    for r in range(5):
        for c,it in L2[r]: byc[c][r].append(it)
    for f,r,c,it in P:
        if f==fib:
            for e in (0,1): byc[c+4*e][r].append(it+(e,))
    fams=[]; rem={r:[] for r in range(5)}
    for c in sorted(byc):
        L={r:sorted(byc[c][r],key=str) for r in range(5)}
        k=min(len(v) for v in L.values())
        for i in range(k): fams.append((c,{r:L[r][i] for r in range(5)}))
        for r in range(5):
            for it in L[r][k:]: rem[r].append((c,it))
    F3[fib]=fams; REM[fib]=rem
def poly(lst): return sum(x**c for c,_ in lst)
num={}
for fib in REM:
    R=REM[fib]
    num[fib]=(sp.expand(poly(R[0])-poly(R[2])), sp.expand(poly(R[1])-poly(R[2])), [len(R[r]) for r in range(5)])
alpha=sp.expand((1-x**7)*num['zero'][0]+x**7*num['pos'][0]); beta=sp.expand((1-x**7)*num['zero'][1]+x**7*num['pos'][1])
print("H",len(H),"K",len(K),"F3",{f:len(v) for f,v in F3.items()})
print("rem counts",{f:num[f][2] for f in num})
print("alpha8 =",alpha); print("beta8 =",beta)
print("predicted alpha", sp.expand(x**18+x**19+x**20-x**22+x**23+x**24+x**25), "beta", sp.expand(x**19-x**21-x**23+x**24))
pickle.dump((H,K,F3,REM,items),open('d8design.pkl','wb'))
