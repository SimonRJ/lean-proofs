import sys, pickle; sys.path.insert(0,'/home/claude/work')
import sympy as sp
m=7; tgt=5; x=sp.symbols('x')
out=pickle.load(open('defects_7.pkl','rb'))
S=[0,0,0]
for d in sorted(out):
    F,byC,dfc=out[d]
    den=sp.Mul(*[1-x**i for i in F]); A=[0,0,0]
    for C,v in dfc.items():
        if C%m!=tgt: continue
        c=(C-tgt)//m
        assert v[1]==v[6] and v[2]==v[5] and v[3]==v[4], v
        for k in range(3): A[k]+=(v[k]-v[3])*x**c
    for k in range(3): S[k]=sp.factor(sp.together(S[k]+A[k]/den))
    print("d=%d F=%s defects(e0,e1,e2)=%s"%(d,F,[sp.factor(a) for a in A]))
    for k in range(3): print("     S_e%d ="%k,S[k])
