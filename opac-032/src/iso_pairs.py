import json, sys, zalg, time
sys.path.insert(0,'.')
from isosearch import search
p=int(sys.argv[1]); zalg.P=p
pairs=json.loads(sys.argv[2])
for E1,E2 in pairs:
    algs=[]
    for E in (E1,E2):
        nv=max(max(e) for e in E)+1
        G=zalg.Graph(nv,E); n,g=zalg.graph_gens(G,-1); algs.append(zalg.Algebra(n,g))
    A,B=algs
    print('h',A.h[:-1], 'n', A.n, B.n, flush=True)
    if A.n!=B.n or A.h[1]!=A.n: print('skip (linear forms)'); continue
    res=search(A,B,p,limit=1)
    print('ISO FOUND' if res else 'NO ISO', res[0].tolist() if res else '', flush=True)
