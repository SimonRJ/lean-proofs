# Check fe1, fe2 for Fk exactly as defined in DysonFive.lean (python floor div/mod = Lean Int ediv/emod for positive divisors)
from functools import lru_cache
def parts(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for p in range(min(n,maxp),0,-1):
        for rest in parts(n-p,p): yield (p,)+rest
NMAX=40
rk={}
for n in range(NMAX+1):
    rk[n]=[ (max(p) if p else 0)-len(p) for p in parts(n)]
def Gr(c,e):
    if e<0: return 0
    return sum(1 for r in rk[e] if r<=c)
def sgn(k): return 1 if k%2==0 else -1
def T(m): return m*(m-1)//2
def Fk(k,i,e):
    A=abs(e)+1
    return sum(sgn(m)*Gr(i-k*m,e-T(m)) for m in range(-A,A+1))
def inh1(i,E):
    return -sgn(i)*((1 if 2*E==i*i+i else 0)-(1 if 2*E==i*i-3*i+4 else 0))
def inh2(i,E):
    if i%2: return 0
    h=i//2
    return sgn(h)*((1 if h*h+h==2*E else 0)+(1 if h*h+3*h==2*E else 0))
bad1=bad2=0; cnt=0
for E in range(-5,30):
    for i in range(-45,46):
        if E-i>NMAX or E-1>NMAX or E>NMAX: continue
        cnt+=1
        if Fk(1,i,E-i)!=Fk(1,i-2,E-1)-inh1(i,E): bad1+=1
        if Fk(2,i,E-i)!=-Fk(2,i+1,E)+inh2(i,E): bad2+=1
print("checked",cnt,"fe1 failures",bad1,"fe2 failures",bad2)
