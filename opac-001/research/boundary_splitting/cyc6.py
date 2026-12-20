import sys; sys.argv=[sys.argv[0]]+sys.argv[1:]
src=open('/home/claude/work/cyc.py').read()
src=src.replace("    if C%5!=4 or d>5: continue","    if C%5!=4 or d>6: continue")
src=src.split('# checks')[0]
exec(src)
lo6=lambda C: leftover[(6,C)]
Q6a=[lo6(44)[r][0] for r in range(1,5)]
N6a={r:lo6(49)[r][0] for r in (0,2,3)}
P6a={r:lo6(54)[r][0] for r in (1,4)}; P6b={r:lo6(54)[r][1] for r in (1,4)}
R6c=lo6(59)[0][0]; N6c={0:lo6(59)[0][1],2:lo6(59)[2][0],3:lo6(59)[3][0]}
Q6e=[lo6(64)[r][0] for r in range(1,5)]; R6f=lo6(74)[0][0]
P5={r:leftover[(5,49)][r][0] for r in (1,4)}; N5={r:leftover[(5,54)][r][0] for r in (0,2,3)}
def mk(name, parts):  # parts: dict rank -> (d, region, t)
    cycles.append((name,[point(*parts[r]) for r in range(5)]))
F6=[1,4,5,6]
def T6(w1,w4,w5,w6): return {1:w1,4:w4,5:w5,6:w6}
def T5(y3,y4,y5): return {3:y3,4:y4,5:y5}
for t in pts([4,5],8):   # (vii)
    z4,z5=t[4],t[5]; parts={0:(5,R5,T5(0,z4,z5))}
    for i,q in enumerate(Q6a): parts[i+1]=(6,q,T6(0,z4,z5,0))
    mk('vii',parts)
for t in pts([3,4,5],9):  # (viii),(ix) and leftover bookkeeping
    if t[3]%2==0:
        k=t[3]//2
        parts={r:(5,P5[r],t) for r in (1,4)}; parts.update({r:(6,N6a[r],T6(0,t[4],t[5],k)) for r in (0,2,3)}); mk('viii',parts)
for t in pts([3,4,5],10):
    if t[3]%2==0:
        k=t[3]//2
        parts={r:(5,N5[r],t) for r in (0,2,3)}; parts.update({r:(6,P6a[r],T6(0,t[4],t[5],k)) for r in (1,4)}); mk('ix',parts)
for t in pts(F6,10):  # (x) P6b(w) + N6a(w1+1)
    w=T6(t[1]+1,t[4],t[5],t[6])
    parts={r:(6,P6b[r],t) for r in (1,4)}; parts.update({r:(6,N6a[r],w) for r in (0,2,3)}); mk('x',parts)
for t in pts(F6,11):  # (xi) N6c(w) + P6a(w1+1)
    w=T6(t[1]+1,t[4],t[5],t[6])
    parts={r:(6,N6c[r],t) for r in (0,2,3)}; parts.update({r:(6,P6a[r],w) for r in (1,4)}); mk('xi',parts)
for t in pts(F6,11):  # (xii) R6c(w) + Q6a(w1+3)
    w=T6(t[1]+3,t[4],t[5],t[6]); parts={0:(6,R6c,t)}
    for i,q in enumerate(Q6a): parts[i+1]=(6,q,w)
    mk('xii',parts)
for t in pts(F6,14):  # (xiii) R6f(w) + Q6e(w1+2)
    w=T6(t[1]+2,t[4],t[5],t[6]); parts={0:(6,R6f,t)}
    for i,q in enumerate(Q6e): parts[i+1]=(6,q,w)
    mk('xiii',parts)
exec('# checks'+open('/home/claude/work/cyc.py').read().split('# checks')[1].replace("range(1,6)","range(1,7)").replace("if (d,C)==(5,44): tag=tag+('z3=%d'%t[3],)","tag=tag+(tuple(sorted(t.items())) if (d,C) in ((6,44),(6,64)) else ('y3odd' if d==5 and t.get(3,0)%2 else ''),)"))
