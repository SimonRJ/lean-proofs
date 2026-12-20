import sys,pickle
exec(open('d8check.py').read().split("cycles=[]")[0])
seen=pickle.load(open('d8seen.pkl','rb'))
leftover,same=pickle.load(open('lo8.pkl','rb'))
U={}
for (d,C),lo in leftover.items():
    if d==8 and C%5==4:
        for r,v in lo.items():
            for reg in v:
                for t in boxes([1,2,5,6,7,8],cmax-c0(8,reg)):
                    l=point(8,reg,t); U[tuple(sorted(l,reverse=True))]=('d8',C,r,t.get(7,0)>0)
def L7(C,r,i): return leftover[(7,C)][r][i]
pieces=[('pos',49,[0],0,[0,1]),('pos',64,[0,2,3],0,[0]),('pos',69,[1,4],1,[0]),('pos',74,[0],1,[0]),('pos',79,[1,4],1,[0,1]),('pos',84,[2,3],0,[0]),('pos',89,[2,3],0,[0,1]),('pos',94,[1,4],0,[0]),
 ('zero',59,[1,2,3,4],0,[1,2]),('zero',64,[0,2,3],0,[1]),('zero',69,[1,4],1,[0,1]),('zero',74,[0],1,[0]),('zero',74,[2,3],0,[0]),('zero',79,[1,4],1,[0,1]),('zero',84,[2,3],0,[0]),('zero',89,[2,3],0,[0,1]),('zero',94,[1,4],0,[0])]
for fib,C,ranks,i,t1s in pieces:
    for r in ranks:
        reg=L7(C,r,i)
        for t1 in t1s:
            F=[4,5,6,7] if fib=='pos' else [4,5,6]
            base=(C-4)//5+t1+(7 if fib=='pos' else 0)
            for t in boxes(F,cmax-base):
                tt=dict(t); tt[1]=t1
                if fib=='pos': tt[7]=t.get(7,0)+1
                l=point(7,reg,tt); U[tuple(sorted(l,reverse=True))]=('d7',C,r,fib)
extra=[k for k in seen if k not in U]
left=[k for k in U if k not in seen]
print("U",len(U),"covered",len(seen),"covered outside U",len(extra),"left",len(left))
from collections import Counter
print(sorted(Counter((U[k][0],U[k][2],(sum(k)-4)//5) for k in left).items()))
import sympy as sp
x=sp.symbols('x')
cnt=Counter((U[k][2],(sum(k)-4)//5) for k in left)
L=lambda r: sum(v*x**c for (rr,c),v in cnt.items() if rr==r)
a=sp.expand(L(0)-L(2)); b=sp.expand(L(1)-L(2))
den=(1-x**5)*(1-x**6)*(1-x**7)*(1-x**8)
pa=sp.series((x**18+x**19+x**20-x**22+x**23+x**24+x**25)/den,x,0,cmax+1).removeO()
pb=sp.series((x**19-x**21-x**23+x**24)/den,x,0,cmax+1).removeO()
print("alpha matches:",sp.expand(a-pa)==0,"beta matches:",sp.expand(b-pb)==0, "rank 1 = rank 4:",sp.expand(L(1)-L(4))==0,"rank2=rank3:",sp.expand(L(2)-L(3))==0)
