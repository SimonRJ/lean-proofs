import pickle, json
H,K,F3,REM,items=pickle.load(open('d8design.pkl','rb'))
def code(d,reg):
    rs,cs=reg
    return d+10*sum(10**j*(rs[j]*(rs[j]+1)//2+cs[j]) for j in range(d))
def plus(v,o): return v if o==0 else f"{v} + {o}"
def minus(v,o): return v if o==0 else f"{v} - {o}"
fams=[]
for k,f in enumerate(H):
    keys=[code(8,f[r][0]) for r in range(5)]
    phis=[f"fl [{plus('p 0',f[r][1])}, p 1, 0, 0, p 2, p 3, p 4, p 5]" for r in range(5)]
    psis=[f"fl [{minus('t 0',f[r][1])}, t 1, t 4, t 5, t 6, t 7]" for r in range(5)]
    fams.append((f"famH{k}",f"(H{k}, Durfee 8, size-1 shift)",keys,6,phis,psis))
for k,f in enumerate(K):
    keys=[code(8,f[r][0]) for r in range(5)]
    phis=[f"fl [{f[r][1]}, {plus('p 0',f[r][2])}, 0, 0, p 1, p 2, p 3, p 4]" for r in range(5)]
    psis=[f"fl [{minus('t 1',f[r][2])}, t 4, t 5, t 6, t 7]" for r in range(5)]
    fams.append((f"famK{k}",f"(K{k}, Durfee 8, size-2 shift)",keys,5,phis,psis))
for fib in ('zero','pos'):
    for k,(c,f) in enumerate(F3[fib]):
        keys=[];phis=[];psis=[]
        for r in range(5):
            it=f[r]
            if it[0]=='d8':
                _,reg,t1,t2=it[:4]; keys.append(code(8,reg))
                if fib=='zero':
                    phis.append(f"fl [{t1}, {t2}, 0, 0, p 0, p 1, 0, p 2]"); psis.append("fl [t 4, t 5, t 7]")
                else:
                    phis.append(f"fl [{t1}, {t2}, 0, 0, p 0, p 1, p 2 + 1, p 3]"); psis.append("fl [t 4, t 5, t 6 - 1, t 7]")
            else:
                _,reg,t1,e=it; keys.append(code(7,reg))
                if fib=='zero':
                    phis.append(f"fl [{t1}, 0, 0, {plus('2 * p 2',e)}, p 0, p 1, 0]"); psis.append("fl [t 4, t 5, t 3 / 2]")
                else:
                    phis.append(f"fl [{t1}, 0, 0, {plus('2 * p 3',e)}, p 0, p 1, p 2 + 1]"); psis.append("fl [t 4, t 5, t 6 - 1, t 3 / 2]")
        nm=f"famF{'z' if fib=='zero' else 'p'}{k}"
        fams.append((nm,f"(F, {'t7 = 0' if fib=='zero' else 't7 ≥ 1'} fibres, local size {c}: Durfee 7 pieces and Durfee 8 points)",keys,3 if fib=='zero' else 4,phis,psis))
json.dump(fams,open('d8fams.json','w'))
print(len(fams)); print(fams[0]); print(fams[-1])
