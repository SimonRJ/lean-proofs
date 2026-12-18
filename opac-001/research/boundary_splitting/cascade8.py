import sys, pickle, glob; sys.path.insert(0,'/home/claude/work')
import sympy as sp
x=sp.symbols('x'); m=5
out=pickle.load(open('defects_5.pkl','rb'))
for f in sorted(glob.glob('def_5_*.pkl')):
    d=int(f.split('_')[2].split('.')[0]); out[d]=pickle.load(open(f,'rb'))
SA=0;SB=0
for d in sorted(out):
    F,byC,dfc=out[d]; den=sp.Mul(*[1-x**i for i in F]); A=0;B=0
    for C,v in dfc.items():
        if C%5!=4: continue
        c=(C-4)//5; A+=(v[0]-v[2])*x**c; B+=(v[1]-v[2])*x**c
    SA=sp.together(SA+A/den); SB=sp.together(SB+B/den)
    h=d//2; D=sp.Mul(*[1-x**i for i in range(h+1,d+1)])
    nA=sp.expand(sp.cancel(SA*D)); nB=sp.expand(sp.cancel(SB*D))
    print("d=%d free=%s  S_d * (x^%d;x)_%d : A-num=%s | B-num=%s"%(d,F,h+1,d-h,nA,nB))
