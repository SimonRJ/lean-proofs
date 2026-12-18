import sys, pickle, glob; sys.path.insert(0,'/home/claude/work')
from star import cand2, cand3, pq
from fastreg import exc
import sympy as sp
z,e1=sp.symbols('z e1')   # basis e0=1, e1=zeta+zeta^4, e2=-1-e1
m=5
def zw(k):  # zeta^k as combination in basis (1, e1): zeta^k + zeta^-k symmetric only; use full symmetric sums
    pass
# local weight of (r,c): zeta^(2c-r). Since all our sums are conjugation-symmetric we sum pairs.
import cmath
def zsum_vec(ws):
    v=[0]*5
    for w in ws: v[w%5]+=1
    return v
def vec_to_basis(v):
    assert v[1]==v[4] and v[2]==v[3], v
    return (v[0]-v[2]) + (v[1]-v[2])*e1
def Lfac(q):
    return sum(q**r*vec_to_basis(zsum_vec([2*c-r for c in range(r+1)])) for r in range(4))
def Pfac(c,y):
    E=exc(m,c); tot=0
    byM={}
    for (rp,rq,cp,cq) in E:
        byM.setdefault(rp+c*rq,[]).append(2*cp-rp+2*cq-rq)
    return sum(y**M*vec_to_basis(zsum_vec(ws)) for M,ws in byM.items())
P2=sp.expand(Pfac(2,sp.Symbol('y'))); P3=sp.expand(Pfac(3,sp.Symbol('y')))
print("L(q) =",sp.factor(sp.expand(Lfac(sp.Symbol('q')))))
print("P2(y)=",P2); print("P3(y)=",P3)
def Gd(d):
    low={p for p in range(d) if cand2(d,p)}|{p for p in range(d) if cand3(d,p)}
    pairs=[(2,p) for p in range(d) if cand2(d,p)]+[(3,p) for p in range(d) if cand3(d,p)]
    up={pq(c,p) for c,p in pairs}
    num=z**(d*d); den=1
    for c,p in pairs: num*=(P2 if c==2 else P3).subs(sp.Symbol('y'),z**(p+1))
    for j in range(d):
        if j in low: continue
        den*=(1-z**(5*(j+1)))
        if j not in up: num*=Lfac(z**(j+1))
    return num,den
out=pickle.load(open('defects_5.pkl','rb'))
for f in sorted(glob.glob('def_5_*.pkl')):
    d=int(f.split('_')[2].split('.')[0]); out[d]=pickle.load(open(f,'rb'))
for d in sorted(out):
    F,byC,dfc=out[d]
    num,den=Gd(d)
    # expand num, reduce e1^2 = ? : e1^2 = (z+z^4)^2 = z^2+2+z^3 = 2 + e2 = 1 - e1
    numE=sp.expand(num)
    numE=sp.Poly(numE,e1)
    # reduce powers of e1 using e1^2 = 1 - e1
    red=[0,0]
    pw=[(1,0),(0,1)]
    for k in range(2,numE.degree()+1):
        a,b=pw[-1]; pw.append((b, a-b))   # e1*(a+b e1)= a e1 + b(1-e1)
    for (k,),coef in zip(numE.monoms(),numE.coeffs()):
        a,b=pw[k]; red[0]+=coef*a; red[1]+=coef*b
    # compare with defect data: sum_C z^C (A + B e1) over all C, times den
    A=sum((v[0]-v[2])*z**C for C,v in dfc.items()); B=sum((v[1]-v[2])*z**C for C,v in dfc.items())
    okA=sp.expand(red[0]-A); okB=sp.expand(red[1]-B)
    print(d, "product formula matches:", okA==0 and okB==0)
