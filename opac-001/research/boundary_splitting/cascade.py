import sys, pickle; sys.path.insert(0,'/home/claude/work')
import sympy as sp
m=int(sys.argv[1]); tgt=m-1
x=sp.symbols('x')
out=pickle.load(open('defects_%d.pkl'%m,'rb'))
SA=0; SB=0
for d in sorted(out):
    F,byC,dfc=out[d]
    den=sp.Mul(*[1-x**i for i in F])
    A=0;B=0
    for C,v in dfc.items():
        if C%m!=tgt: continue
        c=(C-tgt)//m
        # m=5 basis: [a,b,c,c,b] -> (a-c) e0 + (b-c) e1
        a,b,cc=v[0],v[1],v[2]
        assert v[3]==cc and v[4]==b
        A+=(a-cc)*x**c; B+=(b-cc)*x**c
    SA=sp.factor(sp.together(SA+A/den)); SB=sp.factor(sp.together(SB+B/den))
    print("d=%d F=%s  A_d=%s  B_d=%s"%(d,F,sp.factor(A),sp.factor(B)))
    print("     S_A=",SA); print("     S_B=",SB)
