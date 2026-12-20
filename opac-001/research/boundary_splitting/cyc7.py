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
chk=open('/home/claude/work/cyc.py').read().split('# checks')[1].replace("range(1,6)","range(1,8)")
chk=chk.replace("if (d,C)==(5,44): tag=tag+('z3=%d'%t[3],)","tag=tag+(tuple(sorted(t.items())),) if d<=6 else tag")
exec(chk)
