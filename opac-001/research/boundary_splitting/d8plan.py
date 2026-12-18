import pickle
leftover,same=pickle.load(open('lo8.pkl','rb'))
def code(d,reg):
    rs,cs=reg
    return d+10*sum(10**j*(rs[j]*(rs[j]+1)//2+cs[j]) for j in range(d))
items={r:[] for r in range(5)}
for (d,C),lo in sorted(leftover.items()):
    if d==8 and C%5==4:
        for r,v in lo.items():
            for i,reg in enumerate(v): items[r].append(((C-4)//5,code(8,reg),i))
for r in range(5): items[r].sort()
for r in range(5): print(r,[(c,k) for c,k,i in items[r]])
# stage 1 greedy in t1
slots=list(zip(*[items[r] for r in range(5)]))
L1={r:[] for r in range(5)}
for s in slots:
    M=max(x[0] for x in s)
    for r,x in enumerate(s):
        for c in range(x[0],M): L1[r].append((c,x[1],c-x[0]))
    print("slot max",M,[x[0] for x in s])
for r in range(5): print("L1",r,sorted(L1[r]))
