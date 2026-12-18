import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 104
sys.argv=['cyc.py',str(N)]
src=open('/home/claude/work/cyc6.py').read()
src=src.replace("\"    if C%5!=4 or d>5: continue\",\"    if C%5!=4 or d>6: continue\"",
                "\"    if C%5!=4 or d>5: continue\",\"    if C%5!=4 or d>7: continue\"")
src=src.replace("exec(src)","src=src.replace('D=6','D=7'); exec(src)")
pre,post=src.split("exec('# checks'")
exec(pre)
lo7=lambda C: leftover[(7,C)]
R7=lo7(49)[0][0]; R7c=lo7(74)[0][0]; N7={r:lo7(64)[r][0] for r in (0,2,3)}; P7a={r:lo7(69)[r][0] for r in (1,4)}
Q6a_l=Q6a; Q6e_l=Q6e
def T7(t1,t4,t5,t6,t7): return {1:t1,4:t4,5:t5,6:t6,7:t7}
newc=[]
for t in pts([4,5,6],9):
    for t1 in (0,1):   # A
        parts={0:(7,R7,T7(t1,t[4],t[5],t[6],0))}
        for i,q in enumerate(Q6a): parts[i+1]=(6,q,T6(t1+1,t[4],t[5],t[6]))
        mk('A',parts)
    for t1 in (0,1):   # C
        parts={0:(7,R7,T7(t1+3,t[4],t[5],t[6],0))}
        for i,q in enumerate(Q6e): parts[i+1]=(6,q,T6(t1,t[4],t[5],t[6]))
        mk('C',parts)
    # B
    parts={0:(7,R7c,T7(0,t[4],t[5],t[6],0))}
    for i,q in enumerate(Q6a): parts[i+1]=(6,q,T6(0,t[4],t[5],t[6]+1))
    mk('B',parts)
for t in pts([4,5,6],12):  # D: P5(2k+1) + N7
    k=t[6]
    parts={r:(5,P5[r],T5(2*k+1,t[4],t[5])) for r in (1,4)}; parts.update({r:(7,N7[r],T7(0,t[4],t[5],k,0)) for r in (0,2,3)}); mk('D',parts)
for t in pts([4,5,6],13):  # E: N5(2k+1) + P7a
    k=t[6]
    parts={r:(5,N5[r],T5(2*k+1,t[4],t[5])) for r in (0,2,3)}; parts.update({r:(7,P7a[r],T7(0,t[4],t[5],k,0)) for r in (1,4)}); mk('E',parts)

P7b={r:lo7(69)[r][1] for r in (1,4)}; R7c2=lo7(74)[0][1]; E74={r:lo7(74)[r][0] for r in (2,3)}
Q7=[lo7(59)[r][0] for r in range(1,5)]
Q79={1:lo7(79)[1][0],2:lo7(79)[2][0],3:lo7(79)[3][0],4:lo7(79)[4][0]}; P79={r:lo7(79)[r][1] for r in (1,4)}
E84={r:lo7(84)[r][0] for r in (2,3)}; N89={r:lo7(89)[r][0] for r in (0,2,3)}; P94={r:lo7(94)[r][0] for r in (1,4)}; R99=lo7(99)[0][0]
def fam7(name, spec, t7mode, base):
    base=base-max(o for _,o in spec.values())
    # spec: rank -> (region, t1 offset); points t1 = s + off; t7mode 'pos' (t7>=1), 'zero', 'any'
    F=[1,4,5,6,7] if t7mode!='zero' else [1,4,5,6]
    for t in pts(F,base):
        if t7mode=='pos':
            if t.get(7,0)==0: continue
        tt=dict(t); tt.setdefault(7,0)
        s=tt[1]
        parts={r:(7,reg,T7(s+off,tt[4],tt[5],tt[6],tt[7])) for r,(reg,off) in spec.items()}
        mk(name,parts)
Qs=lambda off:{r:(Q7[r-1],off) for r in range(1,5)}
G1={0:(R7,2),**Qs(0)}
G1p={0:(R7,5),**Qs(3)}
G2={0:(N7[0],1),1:(P7a[1],0),2:(N7[2],1),3:(N7[3],1),4:(P7a[4],0)}
G2p={0:(N7[0],2),1:(P7a[1],1),2:(N7[2],2),3:(N7[3],2),4:(P7a[4],1)}
G3={0:(R7c,0),1:(P7b[1],1),2:(E74[2],0),3:(E74[3],0),4:(P7b[4],1)}
G3p={0:(R7c,1),1:(P7b[1],2),2:(E74[2],1),3:(E74[3],1),4:(P7b[4],2)}
G4={0:(R7c2,1),**{r:(Q79[r],0) for r in range(1,5)}}
G5={0:(N89[0],0),1:(P79[1],2),2:(E84[2],1),3:(E84[3],1),4:(P79[4],2)}
G6={0:(R99,0),1:(P94[1],1),2:(N89[2],2),3:(N89[3],2),4:(P94[4],1)}
fam7('G1',G1,'pos',11); fam7('G1p',G1p,'zero',14); fam7('G2',G2,'pos',13); fam7('G2p',G2p,'zero',14)
fam7('G3',G3,'pos',14); fam7('G3p',G3p,'zero',15); fam7('G4',G4,'any',15); fam7('G5',G5,'any',17); fam7('G6',G6,'any',19)
for t in pts([4,5,6],11):   # G1'': R7(t1=2) + Q7(t1=0), t7 = 0
    parts={0:(7,R7,T7(2,t[4],t[5],t[6],0))}; parts.update({r:(7,Q7[r-1],T7(0,t[4],t[5],t[6],0)) for r in range(1,5)}); mk('G1pp',parts)
chk=open('/home/claude/work/cyc.py').read().split('# checks')[1].replace("range(1,6)","range(1,8)")
chk=chk.replace("if (d,C)==(5,44): tag=tag+('z3=%d'%t[3],)","tag=tag+(reg,tuple(sorted(t.items())),)")
exec(chk)

summ=Counter()
for d,C,reg,l,t in resid:
    if tuple(sorted(l,reverse=True)) not in seen:
        summ[(d,C,rank(l)%5,reg[1],'t7>0' if t.get(7,0) else 't7=0','t1=%d'%t.get(1,0))]+=1
for k,v in sorted(summ.items()): print("U",k,v)
